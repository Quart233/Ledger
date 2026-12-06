/-!
MealLedger：用依赖类型把「美宜佳不该出现在 Income」从规则表注释升级为编译期约束。

核心思路：
1. MerchantKind 把商户的会计语义编码进类型。
2. Event 是索引族（indexed family），构造子把「商户类别 → 允许的科目方向」绑死。
3. mkEntry 是唯一分录生成器；给定 Event 只能产出结构正确的分录。
4. 一条测试定理示范：convenience 商户的 income 事件不可构造（反例见 BadExample.lean）。
-/
namespace MealLedger

/-- 商户的会计语义类别（这是唯一需要人工/AI 注入的经验判断层）。 -/
inductive MerchantKind where
  | convenience  -- 便利店 / 超市 / 餐饮等消费场所
  | employer     -- 发薪主体
  | bank         -- 银行 / 支付机构（转账、还款、利息）
  deriving DecidableEq, Repr

/-- 商户实体：名字 + 类别。类别是类型层信息，参与后续约束。 -/
structure Merchant where
  name : String
  kind : MerchantKind
  deriving Repr

/-- 账户侧：分录的一条腿落在哪。 -/
inductive Account where
  | expensesFood      -- Expenses:Food
  | expensesShopping  -- Expenses:Shopping
  | incomeSalary      -- Income:Salary
  | assetBank         -- Assets:Bank
  | liabilityCredit   -- Liabilities:CreditCard
  deriving DecidableEq, Repr

/-- 一条 posting：账户 + 金额（正数，单位分）。 -/
structure Posting where
  account : Account
  amount  : Nat          -- 正数，单位：分
  deriving Repr

/-- 一张分录：恰好两条 posting，借贷平衡由构造保证。 -/
structure Entry where
  debit  : Posting
  credit : Posting
  balanced : debit.amount = credit.amount   -- 结构里就内嵌平衡证明
  deriving Repr

/--
Event 是 indexed family：索引是「这个事件允许/要求的商户语义」。
- 消费事件索引为 convenience
- 工资收入索引为 employer
- 银行事件（转账/还款）索引为 bank
这样「便利店商户发放收入」在类型层面无法表达。
-/
inductive Event : MerchantKind → Type where
  | expense
      (m : Merchant) (amt : Nat) :
      m.kind = MerchantKind.convenience →
      Event MerchantKind.convenience
  | salary
      (m : Merchant) (amt : Nat) :
      m.kind = MerchantKind.employer →
      Event MerchantKind.employer
  | creditRepay
      (m : Merchant) (amt : Nat) :
      m.kind = MerchantKind.bank →
      Event MerchantKind.bank

/-- 分录生成器：唯一入口。给定 Event 产出结构正确的 Entry。 -/
def mkEntry : ∀ {k}, Event k → Entry
  | _, Event.expense _ amt _ =>
      { debit  := { account := Account.expensesFood, amount := amt }
        credit := { account := Account.assetBank,    amount := amt }
        balanced := rfl }
  | _, Event.salary _ amt _ =>
      { debit  := { account := Account.assetBank,    amount := amt }
        credit := { account := Account.incomeSalary, amount := amt }
        balanced := rfl }
  | _, Event.creditRepay _ amt _ =>
      { debit  := { account := Account.liabilityCredit, amount := amt }
        credit := { account := Account.assetBank,       amount := amt }
        balanced := rfl }

/-- 定理：消费事件产出的分录，借方一定是 Expenses 侧。 -/
theorem expense_debit_is_expense (m : Merchant) (amt : Nat) (h : m.kind = .convenience) :
    (mkEntry (Event.expense m amt h)).debit.account = Account.expensesFood := by
  rfl

/-- 定理：工资事件产出的分录，贷方一定是 Income:Salary。 -/
theorem salary_credit_is_income (m : Merchant) (amt : Nat) (h : m.kind = .employer) :
    (mkEntry (Event.salary m amt h)).credit.account = Account.incomeSalary := by
  rfl

/-- 定理：任何 Event 生成的分录都借贷平衡（由 balanced 字段直接兑现）。 -/
theorem mkEntry_balanced : ∀ {k} (e : Event k),
    (mkEntry e).debit.amount = (mkEntry e).credit.amount := by
  intro k e
  cases e <;> rfl

/--
关键性质：消费事件产出的分录，借方绝不会落在 Income:Salary。
这一条正是「美宜佳不该出现在收入」的结构化表达。
-/
theorem expense_never_income (m : Merchant) (amt : Nat) (h : m.kind = .convenience) :
    (mkEntry (Event.expense m amt h)).debit.account ≠ Account.incomeSalary
    ∧ (mkEntry (Event.expense m amt h)).credit.account ≠ Account.incomeSalary := by
  constructor <;> simp [mkEntry]

/-- 示例商户：美宜佳被标注为 convenience（这是经验公理层）。 -/
def meiyijia : Merchant := { name := "美宜佳", kind := .convenience }

/-- 示例：美宜佳消费 3500 分，可以正常生成费用分录。 -/
example : Entry := mkEntry (Event.expense meiyijia 3500 rfl)

end MealLedger
