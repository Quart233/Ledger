/-!
MealLedger：用依赖类型把「零售商户不该出现在 Income」从规则表注释升级为编译期约束。

核心思路：
1. MerchantSector 只编码内核准入所需的最小分类（retail / financial / government / employer / person）
2. Event 是索引族（indexed family）。salary 只落在 `.employer`，
   构造它必须证明 `m.sector = .employer`；retail 给不出这份证明，编译期直接拒绝。
3. mkEntry 是唯一分录生成器；给定 Event 只能产出借贷平衡、方向正确的 Entry，balanced 字段由类型保证，无需事后校验。
-/
namespace MealLedger

/-- 商户的会计语义类别（这是唯一需要人工/AI 注入的经验判断层）。 -/
inductive MerchantSector where
  | retail       -- 零售消费场所（便利店 / 超市 / 咖啡馆 / 电商 / …）
  | financial    -- 银行 / 支付机构（转账、还款、利息）
  | government   -- 税务 / 社保
  | employer     -- 发薪主体
  | person       -- 个人之间的转账
  deriving DecidableEq, Repr

/-- 商户实体：名字 + sector。sector 参与内核约束，name 只做展示主键。 -/
structure Merchant where
  name   : String
  sector : MerchantSector
  deriving Repr

/-- 账户侧：分录的一条腿落在哪 -/
inductive Account where
  | expensesRetail    -- Expenses:Retail
  | expensesShopping  -- Expenses:Shopping
  | incomeSalary      -- Income:Salary
  | assetBank         -- Assets:Bank
  | liabilityCredit   -- Liabilities:CreditCard
  | openingBalances   -- Equity:Opening-Balances（期初权益：非零期初经验公理的配平腿，见 Balance.mkOpeningEntry）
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
Event 是 indexed family。索引是「这条事件被允许落在哪个 sector」，
证明负责把商户焊到这个索引上，而不是先按 `m.sector` 成形再去对注解。
- `expense`：落在商户自己的 sector 上，且该 sector ≠ employer
- `salary`：只落在 `.employer`。没有 `m.sector = .employer` 就没有这项
- `creditRepay`：只落在 `.financial`，同样由证明把商户焊上去
因此零售商户给不出 salary：缺的是 `retail = employer`，不是「事件造出来了但索引写错」。
-/
inductive Event : MerchantSector → Type where
  | expense
      (m : Merchant) (amt : Nat) :
      m.sector ≠ MerchantSector.employer →
      Event m.sector
  | salary
      (m : Merchant) (amt : Nat) :
      m.sector = MerchantSector.employer →
      Event MerchantSector.employer
  | creditRepay
      (m : Merchant) (amt : Nat) :
      m.sector = MerchantSector.financial →
      Event MerchantSector.financial

/-- 分录生成器：唯一入口。给定 Event 产出结构正确的 Entry。 -/
def mkEntry : ∀ {s}, Event s → Entry
  | _, Event.expense _ amt _ =>
      { debit  := { account := Account.expensesRetail, amount := amt }
        credit := { account := Account.assetBank,      amount := amt }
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
theorem expense_debit_is_expense (m : Merchant) (amt : Nat)
    (h : m.sector ≠ .employer) :
    (mkEntry (Event.expense m amt h)).debit.account = Account.expensesRetail := by
  rfl

/-- 定理：工资事件产出的分录，贷方一定是 Income:Salary。 -/
theorem salary_credit_is_income (m : Merchant) (amt : Nat)
    (h : m.sector = .employer) :
    (mkEntry (Event.salary m amt h)).credit.account = Account.incomeSalary := by
  rfl

/-- 定理：任何 Event 生成的分录都借贷平衡（由 balanced 字段直接兑现）。 -/
theorem mkEntry_balanced : ∀ {s} (e : Event s),
    (mkEntry e).debit.amount = (mkEntry e).credit.amount := by
  intro s e
  cases e <;> rfl

/--
关键性质：消费事件产出的分录，借方绝不会落在 Income:Salary。
这一条正是「美宜佳不该出现在收入」的结构化表达。
-/
theorem expense_never_income (m : Merchant) (amt : Nat)
    (h : m.sector ≠ .employer) :
    (mkEntry (Event.expense m amt h)).debit.account ≠ Account.incomeSalary
    ∧ (mkEntry (Event.expense m amt h)).credit.account ≠ Account.incomeSalary := by
  constructor <;> simp [mkEntry]

/-- 示例商户：美宜佳被标注为 retail（sector 层）。retail_sub 等细分在外部维表。 -/
def meiyijia : Merchant := { name := "美宜佳", sector := .retail }

/-- 美宜佳是 retail，不是 employer —— 这条经验公理由 `by decide` 兑现。 -/
theorem meiyijia_not_employer : meiyijia.sector ≠ .employer := by
  decide

/-- 示例：美宜佳消费 3500 分，可以正常生成费用分录。 -/
example : Entry := mkEntry (Event.expense meiyijia 3500 meiyijia_not_employer)

end MealLedger
