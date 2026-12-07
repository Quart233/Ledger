/-
BeanEmitter：把被证明过的内核产出的 Entry 渲染成 Beancount 文本。

分工边界（延续全链路总图）：
- 分类（文本→Event）、日期、narration 属于经验层，由调用方注入；
- 构造（Event→Entry）归 Lean 内核 mkEntry，已证 balanced；
- 本文件只做「Entry → .bean 文本」的序列化，不碰业务判断。
因此这里没有任何 IF 准入分支，只有金额格式化、账户映射
（已挪至 Account.lean，账户声明层），以及把 merchant name 追加成
Expenses:Retail 叶子科目（纯展示层细化，不影响内核任何不变量）。
叶子科目另写一条 open：Beancount 不把父账户的 open 继承给子账户，
缺了它 bean-check 会报 unknown account。open 日期一律取该账户
在事件清单里的首次出现日期（内核大科目与零售叶子同法，见 emitOpensFromLegs）。
-/
import MealLedger
import MealLedger.Account
import MealLedger.Balance
import Std.Data.HashMap

namespace MealLedger.BeanEmitter

open MealLedger

/-- 分 → "35.00" 形式的金额串。金额用整数分，避免浮点误差。 -/
def centsToStr (c : Nat) : String :=
  let yuan := c / 100
  let cent := c % 100
  let centStr := if cent < 10 then "0" ++ toString cent else toString cent
  toString yuan ++ "." ++ centStr

/-- 零售叶子科目。展示层把商户名挂到 Expenses:Retail 下，例如 Expenses:Retail:美宜佳。 -/
def retailLeaf (merchantName : String) : String :=
  "Expenses:Retail:" ++ merchantName

/--
渲染一条 posting。
merchantName 仅在「Expenses:Retail 大科目」时追加成叶子科目，内核无感。
-/
def postingAccount (merchantName : String) (p : Posting) : String :=
  if p.account == Account.expensesRetail then retailLeaf merchantName
  else accountName p.account

def renderPosting (merchantName : String) (sign : String) (p : Posting) : String :=
  s!"  {postingAccount merchantName p}  {sign}{centsToStr p.amount} CNY"

/--
渲染一张分录为一个 Beancount transaction。
日期 / 商户名 / 备注是经验层信息，由 emitter 入参传入，不进 Entry 类型。
借贷平衡由 Entry.balanced 保证，这里只是把两条腿写出来（debit 正、credit 负）。
-/
def renderEntry (date narration : String) (e : Entry) : String :=
  String.intercalate "\n"
    [ s!"{date} * \"{narration}\""
      , renderPosting narration "" e.debit
      , renderPosting narration "-" e.credit
      , "" ]

/-- 取 Event 携带的商户（三个构造子都带 Merchant 作为第一参数）。 -/
def eventMerchant : ∀ {s}, Event s → Merchant
  | _, Event.expense m _ _     => m
  | _, Event.salary m _ _      => m
  | _, Event.creditRepay m _ _ => m

/-- 从 Event 取商户名做 narration，配合 mkEntry 一步出文本。 -/
def renderEvent (date : String) : ∀ {s}, Event s → String
  | _, e => renderEntry date (eventMerchant e).name (mkEntry e)

/-- 一条待渲染的事件。日期是经验层信息，不进 Entry。 -/
structure DatedEvent (s : MerchantSector) where
  date  : String
  event : Event s

/--
经验层的账本事实：已过检事件，或非零期初公理（对账单给的存量，
数值不进内核）。两者都带日期；内核侧余额归约剥掉日期（LedgerFact），
这里保留它渲染 open / 期初分录用。
-/
inductive DatedFact where
  | ev (de : Σ s, DatedEvent s) : DatedFact
  | opening (a : Account) (date : String) (amt : Nat) : DatedFact

/-- 经验层事实 → 内核事实（剥日期）。余额归约 / CanClose 都在内核侧。 -/
def toLedgerFact : DatedFact → LedgerFact
  | .ev ⟨_, d⟩ => .ev d.event
  | .opening a _ amt => .opening a amt

/-- 经验层事实清单 → 内核事实清单。 -/
def toKernelFacts : List DatedFact → List LedgerFact :=
  fun facts => facts.map toLedgerFact

/-- 消费事件的商户名。只有这些名字会被拼进 Expenses:Retail 叶子。 -/
def expenseMerchantName : (Σ s, DatedEvent s) → Option String
  | ⟨_, d⟩ => match d.event with
    | Event.expense _ _ _ => some (eventMerchant d.event).name
    | _ => none

/-- 一条经验层事实 → 零售叶子账户的带日期单腿：(date, Expenses:Retail:商户名)。 -/
def datedLeafLegs : DatedFact → List (String × String)
  | .ev ⟨_, d⟩ => match d.event with
    | Event.expense _ _ _ => [(d.date, retailLeaf (eventMerchant d.event).name)]
    | _ => []
  | .opening _ _ _ => []

/-- Beancount 的 option 配置段（记账本标题 + 本位币）。 -/
def beanFileConfig : String := String.intercalate "\n"
  [ "option \"title\" \"MealLedger (Lean 内核生成)\""
  , "option \"operating_currency\" \"CNY\""
  ]

/-- 一条已过检事件 → 带日期的借贷两腿：(date, accountName)。 -/
def datedLegs : (Σ s, DatedEvent s) → List (String × String)
  | ⟨_, d⟩ => let e := mkEntry d.event
    [ (d.date, accountName e.debit.account)
    , (d.date, accountName e.credit.account)
    ]

/--
open 声明渲染的纯核心：吃 (date, account) 双腿，按账户取最早日期后
排序输出成标准 Beancount open 语句。假设日期是 ISO YYYY-MM-DD，
字典序即时间序，可直接比大小。同一账户写两条 open 会被这里的
按账户聚合去重，bean-check 不会报 duplicate open。
-/
def emitOpensFromLegs (legPairs : List (String × String)) : String :=
  let earliestMap : Std.HashMap String String :=
    legPairs.foldl (init := {}) fun acc (date, account) =>
      match acc[account]? with
      | none => acc.insert account date
      | some oldDate => if date < oldDate then acc.insert account date else acc
  let lines := earliestMap.toList
    |>.mergeSort (fun a b => a.1 < b.1)
    |>.map fun (account, firstDate) => s!"{firstDate} open {account} CNY"
  String.intercalate "\n" lines

/-- 一条经验层事实 → 带日期的内核账户双腿。期初两条腿（含权益配平腿）
都算触达，open 日期自动取首次出现（通常是期初日）。 -/
def datedFactLegs : DatedFact → List (String × String)
  | .ev de => datedLegs de
  | .opening a date amt =>
      let e := mkOpeningEntry a amt
      [ (date, accountName e.debit.account)
      , (date, accountName e.credit.account)
      ]

/--
从经验层事实清单中，自动提取每个账户的最早出现日期并生成 open 声明。
注意日期取自经验层（DatedFact）：日期不进 Entry 类型（分工边界不变），
所以这里吃事实清单而不是裸 List Entry。非零期初日早于首笔交易时，
账户 open 自动落在期初日。
-/
def emitOpenDirectives (facts : List DatedFact) : String :=
  emitOpensFromLegs (facts.flatMap datedFactLegs)

/--
非零期初 → Beancount 期初初始化分录。借贷两腿由内核 mkOpeningEntry
配平（权益腿固定 Equity:Opening-Balances）；不带商户叶子。
-/
def renderOpeningFact (date : String) (a : Account) (amt : Nat) : String :=
  let e := mkOpeningEntry a amt
  String.intercalate "\n"
    [ s!"{date} * \"期初余额\""
      , s!"  {accountName e.debit.account}  {centsToStr e.debit.amount} CNY"
      , s!"  {accountName e.credit.account}  -{centsToStr e.credit.amount} CNY"
      , "" ]

/--
渲染注销标注：AccountClosed（Account.lean，编译期经验公理）→ close 指令。
内核只管余额归零证明（h_zero）；close 日期不早于末笔过账由 bean-check 兑现。
-/
def renderCloses (facts : List DatedFact)
    (closes : List (Σ a : Account, AccountClosed (toKernelFacts facts) a)) : String :=
  String.intercalate "\n" <| closes.map fun ⟨a, c⟩ => s!"{c.date} close {accountName a}"

/--
对任意经验层事实清单渲染整份 .bean；closes 是人工编译期标注的注销清单
（样例见 examples/SampleEvents.lean）。运行时 CSV 路径没有注销准入通道
（运行时数据给不出 CanClose 证明项），只能传空清单——这是设计意图。
-/
def renderEvents (facts : List DatedFact)
    (closes : List (Σ a : Account, AccountClosed (toKernelFacts facts) a)) : String :=
  let kernelOpens := emitOpenDirectives facts
  let leafOpens := emitOpensFromLegs (facts.flatMap datedLeafLegs)
  let closeDirs := renderCloses facts closes
  let openingTxns := facts.filterMap fun
    | .opening a date amt => some (renderOpeningFact date a amt)
    | .ev _ => none
  let txns := facts.filterMap fun
    | .ev ⟨_, d⟩ => some (renderEvent d.date d.event)
    | .opening _ _ _ => none
  String.intercalate "\n" ([beanFileConfig, "", kernelOpens, leafOpens, "", closeDirs, ""]
    ++ openingTxns ++ txns)

/-! ## CSV 输入：经验层注入的文件形态 -/

/--
CSV → Event 的适配器。边界与旧分工一致：
- 分类、日期、金额是经验层原始数据（全部是 String/Nat，不带证明）；
- 证明在运行时构造：merchant 必须在 match 分支内以字面 sector 构造，
  `rfl` / `by simp` 才能归约（.retail ≠ .employer 是构造子不相交，不依赖外部值）；
- 准入失败返回 Except 错误，该行根本造不出 Event，不进入 renderEvents 的定义域。
-/
structure RawRow where
  kind   : String          -- "expense" / "salary" / "creditRepay" / "opening"
  name   : String          -- 事件行=商户名；opening 行=内核账户全名
  sector : String          -- 事件行=商户 sector（sectorFromString 转）；opening 行须留空
  date   : String
  amt    : Nat             -- 单位分
  deriving Repr

/-- sector 字符串 → 枚举；不认识的值在 parseRow 里被拒，不带证明往下走。 -/
def sectorFromString : String → Option MerchantSector
  | "retail"     => some .retail
  | "financial"  => some .financial
  | "government" => some .government
  | "employer"   => some .employer
  | "person"     => some .person
  | _            => none

/--
原始字段 → DatedFact。准入规则表在 match 里逐条兑现：
- opening：非零期初是经验公理（对账单给数），内核不猜；账户必须解析成
  合法内核科目，sector 列必须留空；分录由 mkOpeningEntry 配平；
- expense/salary/creditRepay：与旧规则一致——证明在分支内以字面
  sector 构造，rfl / by simp 才能归约；不匹配即拒。
-/
def parseRow (r : RawRow) : Except String DatedFact :=
  match r.kind with
  | "opening" =>
      if r.sector != "" then
        .error s!"row rejected: opening 行 sector 列须留空 ({r.kind},{r.name},{r.sector},{r.date},{r.amt})"
      else
        match accountFromString r.name with
        | some a => .ok (.opening a r.date r.amt)
        | none   => .error s!"row rejected: opening 行账户不合法 \"{r.name}\" ({r.kind},{r.name},{r.sector},{r.date},{r.amt})"
  | _ =>
      match r.kind, sectorFromString r.sector with
      | "expense", some .retail =>
          if r.name.contains ' ' then
            .error s!"row rejected: expense 商户名含空格无法作叶子科目 ({r.name})"
          else
            let m : Merchant := { name := r.name, sector := .retail }
            .ok (.ev ⟨_, { date := r.date, event := Event.expense m r.amt (by simp) }⟩)
      | "salary", some .employer =>
          let m : Merchant := { name := r.name, sector := .employer }
          .ok (.ev ⟨_, { date := r.date, event := Event.salary m r.amt rfl }⟩)
      | "creditRepay", some .financial =>
          let m : Merchant := { name := r.name, sector := .financial }
          .ok (.ev ⟨_, { date := r.date, event := Event.creditRepay m r.amt rfl }⟩)
      | _, _ => .error s!
          "row rejected: kind={r.kind} name={r.name} sector={r.sector} (准入规则不匹配)"

/-- 一行 CSV → RawRow；列数或金额格式不对即拒；
    name 含双引号会打穿 beancount 引号语法，在这里拒收。 -/
def parseLine (line : String) : Except String RawRow :=
  let fs := line.splitOn "," |>.map String.trim
  match fs, fs[4]?.bind String.toNat? with
  | [kind, name, sector, date, _], some amt =>
      if name.contains '"' then
        .error s!"row rejected: name 含双引号会打穿 beancount 引号语法 ({line})"
      else .ok { kind, name, sector, date, amt }
  | _, _ => .error s!"row rejected: need 5 columns kind,name,sector,date,amt ({line})"

/-- CSV 全文 → 经验层事实清单。首行表头自动跳过；任一行被拒则整体失败（all-or-nothing）。 -/
def parseCsv (csv : String) : Except String (List DatedFact) :=
  let lines := csv.splitOn "\n" |>.map String.trim |>.filter (fun l => l != "")
  let body := lines.drop 1  -- 首行固定为表头
  body.mapM parseLine >>= fun rows => rows.mapM parseRow

end MealLedger.BeanEmitter
