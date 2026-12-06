/-
BeanEmitter：把被证明过的内核产出的 Entry 渲染成 Beancount 文本。

分工边界（延续全链路总图）：
- 分类（文本→Event）、日期、narration 属于经验层，由调用方注入；
- 构造（Event→Entry）归 Lean 内核 mkEntry，已证 balanced；
- 本文件只做「Entry → .bean 文本」的序列化，不碰业务判断。
因此这里没有任何 IF 准入分支，只有 Account→字符串 的机械映射、
金额格式化，以及把 merchant name 追加成 Expenses:Retail 叶子科目
（纯展示层细化，不影响内核任何不变量）。
叶子科目另写一条 open：Beancount 不把父账户的 open 继承给子账户，
缺了它 bean-check 会报 unknown account。
-/
import MealLedger

namespace MealLedger.BeanEmitter

open MealLedger

/-- Account → Beancount 账户全名（内核大科目，纯机械映射）。 -/
def accountName : Account → String
  | Account.expensesRetail   => "Expenses:Retail"
  | Account.expensesShopping => "Expenses:Shopping"
  | Account.incomeSalary     => "Income:Salary"
  | Account.assetBank        => "Assets:Bank"
  | Account.liabilityCredit  => "Liabilities:CreditCard"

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

/-! ## 示例：三个事件走完整内核，产出一段真实 .bean -/

def acmeCorp : Merchant := { name := "Acme Corp", sector := .employer }
def cmbBank  : Merchant := { name := "招行代扣",  sector := .financial }

/-- 一条待渲染的事件。日期是经验层信息，不进 Entry。 -/
structure DatedEvent (s : MerchantSector) where
  date  : String
  event : Event s

/-- 示例事件清单（经验层标注好的结果）。 -/
def sampleEvents : List (Σ s, DatedEvent s) :=
  [ ⟨_, { date := "2026-12-01", event := Event.expense meiyijia 3500 meiyijia_not_employer }⟩  -- 美宜佳 35.00
  , ⟨_, { date := "2026-12-05", event := Event.salary acmeCorp 800000 rfl }⟩                  -- 工资 8000.00
  , ⟨_, { date := "2026-12-06", event := Event.creditRepay cmbBank 3500 rfl }⟩                -- 信用卡还款 35.00
  ]

/-- 消费事件的商户名。只有这些名字会被拼进 Expenses:Retail 叶子。 -/
def expenseMerchantName : (Σ s, DatedEvent s) → Option String
  | ⟨_, d⟩ => match d.event with
    | Event.expense _ _ _ => some (eventMerchant d.event).name
    | Event.salary _ _ _ => none
    | Event.creditRepay _ _ _ => none

/--
给实际出现的零售叶子补 open，并按首次出现去重。
同一账户写两条 open，bean-check 会报 duplicate open。
-/
def retailLeafOpens (evs : List (Σ s, DatedEvent s)) : List String :=
  let names := (evs.filterMap expenseMerchantName).eraseDups
  names.map fun n => s!"1970-01-01 open {retailLeaf n} CNY"

def beanHeader : String := String.intercalate "\n"
  [ "option \"title\" \"MealLedger (Lean 内核生成)\""
  , "option \"operating_currency\" \"CNY\""
  , ""
  , "1970-01-01 open Expenses:Retail         CNY"
  , "1970-01-01 open Expenses:Shopping       CNY"
  , "1970-01-01 open Income:Salary           CNY"
  , "1970-01-01 open Assets:Bank             CNY"
  , "1970-01-01 open Liabilities:CreditCard  CNY"
  ]

def renderAll : String :=
  let opens := retailLeafOpens sampleEvents
  let txns := sampleEvents.map fun ⟨_, d⟩ => renderEvent d.date d.event
  String.intercalate "\n" ([beanHeader] ++ opens ++ [""] ++ txns)

end MealLedger.BeanEmitter

/-- 入口：把生成结果写出到 ledger.bean。`lean --run` 只认根命名空间的 `main`。 -/
def main : IO Unit := do
  IO.FS.writeFile "ledger.bean" MealLedger.BeanEmitter.renderAll
  IO.println "written: ledger.bean"
