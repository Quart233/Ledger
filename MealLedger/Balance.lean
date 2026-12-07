/-
Balance.lean：账本状态层——把「期初 + 发生 = 期末」从会计口诀升级为可证明的归约不变量。

分工边界（延续全链路总图）：
- 事件准入（Event 索引族）归 MealLedger 内核，已证 balanced；
- State := Account → Option Int 建模「未开户 / 已开户且余额 b」；
- 首触即开户（隐式期初 0）是迁移函数 applyFact 的**推导**，不是新公理：
  定理 balanceOf_foldState 证明它与「隐式期初全 0 的平凡归约」给出同一余额；
- CanClose 是证明携带的谓词：余额非零就构造不出它。归零时刻是事实流的
  函数而非账本事实，所以「是否真的关户」（卡已销户、离职）仍是经验事件，
  内核只暴露这个必要条件；
- 非零期初是经验公理（对账单存量），内核唯一职责是把它配平成 Entry
  （mkOpeningEntry），不猜数值。
-/

import MealLedger

namespace MealLedger

/-! ## 发生额：一条分录对一个账户的影响 -/

/-- 借方 +、贷方 −；金额在 Posting 里是 Nat，符号在这里引入，余额方程全部在 Int 上进行。 -/
def deltaOf (e : Entry) (a : Account) : Int :=
  (if e.debit.account == a then (e.debit.amount : Int) else 0)
    - (if e.credit.account == a then (e.credit.amount : Int) else 0)

/-! ## 非零期初：经验公理，内核只配平 -/

/--
非零期初分录：存量数值来自对账单（经验公理），内核不猜数；
唯一职责是把它做成借贷平衡的 Entry（等额对腿，balanced := rfl）。
方向约定：资产/费用类账户的存量记借方（余额方向为正）；
负债类账户的存量是欠款，记贷方（余额为负，符合 Beancount
负债负数惯例）；配平腿固定为 Equity:Opening-Balances。
-/
def mkOpeningEntry : Account → Nat → Entry
  | Account.liabilityCredit, opening =>
      { debit  := { account := Account.openingBalances, amount := opening }
        credit := { account := Account.liabilityCredit,  amount := opening }
        balanced := rfl }
  | a, opening =>
      { debit  := { account := a, amount := opening }
        credit := { account := Account.openingBalances, amount := opening }
        balanced := rfl }

/--
账本事实流：已过检的事件（内核侧）与非零期初（经验公理）统一为 Entry
参与余额归约。事实流本身不携带日期——日期是经验层信息，余额方程不需要它；
开户日期由 emitter 层从首触日期推导（见 BeanEmitter.emitOpenDirectives）。
-/
inductive LedgerFact where
  | ev : ∀ {s}, Event s → LedgerFact
  | opening (a : Account) (amt : Nat) : LedgerFact

/-- 事实 → 分录。 -/
def factEntry : LedgerFact → Entry
  | .ev e => mkEntry e
  | .opening a amt => mkOpeningEntry a amt

/-! ## 余额归约与定理 -/

/--
余额：对事实流做「期初 0 + 逐条累加发生额」的归约。
符号约定统一为借方为正（费用、资产增为正；收入、负债增为负），
于是每条分录对所有账户的发生额之和恒为 0（由 balanced 保证）。
-/
def balanceAfter : List LedgerFact → Account → Int
  | [], _ => 0
  | f :: fs, a => deltaOf (factEntry f) a + balanceAfter fs a

/-- 展开引理：cons 一步即递归定义本身。 -/
theorem balanceAfter_cons (f : LedgerFact) (fs : List LedgerFact) (a : Account) :
    balanceAfter (f :: fs) a = deltaOf (factEntry f) a + balanceAfter fs a := rfl

/--
定理（期初 + 发生 = 期末，单步形式）：在既有事实流后追加一条事实，
期末余额 = 原期末 + 该事实对这个账户的发生额。
一般情形对 facts 归纳即由本式拼出。
-/
theorem balance_eq_append (facts : List LedgerFact) (f : LedgerFact) (a : Account) :
    balanceAfter (facts ++ [f]) a = balanceAfter facts a + deltaOf (factEntry f) a := by
  induction facts with
  | nil => simp [balanceAfter]
  | cons g gs ih => simp [balanceAfter, ih]; omega

/-- 非零期初分录天然平衡：balanced 字段由构造直接给出，无需事后校验。 -/
theorem mkOpeningEntry_balanced (a : Account) (amt : Nat) :
    (mkOpeningEntry a amt).debit.amount = (mkOpeningEntry a amt).credit.amount := by
  cases a <;> rfl

/--
期初公理对账户余额的贡献就是它声称的存量：资产/费用侧为正，
负债侧为负（欠款）；权益配平腿自身镜像为 0。
-/
theorem balanceAfter_opening (a : Account) (amt : Nat) (h : a ≠ Account.openingBalances) :
    balanceAfter [LedgerFact.opening a amt] a
      = if a = Account.liabilityCredit then -(amt : Int) else (amt : Int) := by
  cases a <;> simp_all [balanceAfter, factEntry, mkOpeningEntry, deltaOf]

/-! ## 账本状态：Option 建模开户，首触即开户 -/

/-- 账本状态：none = 未开户；some b = 已开户且余额 b。 -/
def State := Account → Option Int

/--
单步迁移：状态为 none 且发生额 ≠ 0 时视为「首次触达」，自动开户——
隐式期初 0，转入 some 后累加。开户动作在首触发生；具体日期属经验层。
-/
def applyFact (st : State) (f : LedgerFact) : State := fun a =>
  match st a with
  | none    => if deltaOf (factEntry f) a = 0 then none else some (deltaOf (factEntry f) a)
  | some b  => some (b + deltaOf (factEntry f) a)

/-- 状态归约：从「全部未开户」逐条迁移。 -/
def foldState (facts : List LedgerFact) : State :=
  facts.foldl (init := fun _ => none) applyFact

/-- 从状态提取余额：未开户记 0（与「隐式期初 0」的推导语义一致）。 -/
def balanceOf (st : State) (a : Account) : Int := (st a).getD 0

/-- 单步引理：迁移一步后，提取出的余额 = 原余额 + 发生额。 -/
theorem balanceOf_applyFact (st : State) (f : LedgerFact) (a : Account) :
    balanceOf (applyFact st f) a = balanceOf st a + deltaOf (factEntry f) a := by
  show (match st a with
        | none => if deltaOf (factEntry f) a = 0 then none else some (deltaOf (factEntry f) a)
        | some b => some (b + deltaOf (factEntry f) a)).getD 0
      = (st a).getD 0 + deltaOf (factEntry f) a
  split <;> rename_i h <;> rw [h]
  · by_cases hd : deltaOf (factEntry f) a = 0
    · rw [if_pos hd]; simp only [Option.getD_none]; omega
    · rw [if_neg hd]; simp only [Option.getD_none, Option.getD_some]; omega
  · simp only [Option.getD_none, Option.getD_some]

/-- 定理（期初 + 发生 = 期末，一般形式）：对任意初始状态，
    期末余额 = 期初余额 + 该段事实流的发生额之和。 -/
theorem balanceOf_foldl (st : State) (facts : List LedgerFact) (a : Account) :
    balanceOf (facts.foldl applyFact st) a = balanceOf st a + balanceAfter facts a := by
  induction facts generalizing st with
  | nil => simp only [List.foldl_nil, balanceAfter]; omega
  | cons f fs ih =>
      simp only [List.foldl_cons]
      rw [ih (applyFact st f)]
      rw [balanceOf_applyFact, balanceAfter_cons]
      omega

/--
定理：自动开户的状态归约与「隐式期初全 0 的平凡归约」给出同一余额。
也就是说，「首触即开户、期初 0」不是新公理，而是定义的推导结果。
-/
theorem balanceOf_foldState (facts : List LedgerFact) (a : Account) :
    balanceOf (foldState facts) a = balanceAfter facts a := by
  unfold foldState
  have h := balanceOf_foldl (fun _ => none : State) facts a
  have h0 : balanceOf (fun _ => none : State) a = 0 := rfl
  rw [h0] at h
  rw [h]
  omega

/-! ## 可关户谓词：余额归零是必要条件 -/

/--
「可关户」谓词：期末余额为零。构造一个 CanClose 项必须交出
`balanceAfter facts a = 0` 的证明项——余额非零的账户构造不出它，
和「美宜佳发不出工资」是同一堵墙。
注意：归零时刻是事实流的函数、不是账本事实（追加一笔后续交易它就会消失）；
「现实注销」（卡已销户、离职）必须由人工作为经验事件注入，内核只暴露本谓词。
-/
def CanClose (facts : List LedgerFact) (a : Account) : Prop :=
  balanceAfter facts a = 0

/--
正例：消费 35 + 工资 35，Assets:Bank 期末归零 → CanClose 可构造。
（余额归零 ≠ 注销：这里只是演示谓词可满足，是否关户仍由经验层决定。）
-/
theorem closable_example (m w : Merchant) (hm : m.sector ≠ .employer)
    (hw : w.sector = .employer) (amt : Nat) :
    CanClose [LedgerFact.ev (Event.expense m amt hm),
              LedgerFact.ev (Event.salary w amt hw)] Account.assetBank := by
  simp [CanClose, balanceAfter, factEntry, mkEntry, deltaOf]
  omega

/-! ## 带注销的依赖账本：现实注销的唯一准入通道

规则表（禁令）：**余额非零的账户不得关户。**

兑现方式：普通 `List LedgerFact` 的构造子引用不了前缀，所以把账本
升级为以事实清单为索引的依赖类型——「现实注销」不是分录（不改任何
账户余额），它携带关于索引（即前缀事实）的余额归零证明焊在流里。
余额非零时证明项给不出来，类型检查器直接拒绝，与 mkEntry 的
balanced 字段同一模式。

注意：证明项只能在编译期已知的事实清单上兑现（decide / simp / omega）。
运行时 CSV 数据没有注销准入通道——这正是设计意图：「卡已销户、离职」
是外部现实事实，只能由人工作为编译期标注注入（或将来接入对账单
核验流程），不能靠「某时刻余额恰好归零」自动猜出。
-/

/-- 依赖账本：索引就是它的事实清单；close 不产事实，索引保持不变。 -/
inductive Ledger : List LedgerFact → Type where
  | nil : Ledger []
  | fact (f : LedgerFact) : {tl : List LedgerFact} → Ledger tl → Ledger (f :: tl)
  | close (a : Account) : {tl : List LedgerFact} → Ledger tl → balanceAfter tl a = 0 → Ledger tl

/-- 依赖账本的余额 = 其事实索引上的内核归约（注销不改索引，故不改余额）。 -/
def Ledger.balance {fs : List LedgerFact} (_ : Ledger fs) (a : Account) : Int :=
  balanceAfter fs a

/-- 定理：注销不动余额——close 与其前缀账本共享事实索引，余额定义在索引上。 -/
theorem Ledger.close_balance_eq (a : Account) {fs : List LedgerFact} (tl : Ledger fs)
    (h : balanceAfter fs a = 0) :
    (Ledger.close a tl h).balance a = tl.balance a := rfl

/--
例：非零期初公理 + 消费 + 等额工资后，Assets:Bank 归零，「现实注销」
可焊进依赖账本。证明项由编译期计算兑现（对编译期已知的清单，
CanClose 可 decide）。
-/
def closedLedgerExample (m w : Merchant) (hm : m.sector ≠ .employer)
    (hw : w.sector = .employer) (amt : Nat) :
    Ledger [LedgerFact.ev (Event.expense m amt hm), LedgerFact.ev (Event.salary w amt hw)] :=
  Ledger.close Account.assetBank
    (Ledger.fact (LedgerFact.ev (Event.expense m amt hm))
      (Ledger.fact (LedgerFact.ev (Event.salary w amt hw)) Ledger.nil))
    (by simp [balanceAfter, factEntry, mkEntry, deltaOf]; omega)

end MealLedger
