/-
Account.lean：账户声明层。

账户 ↔ Beancount 全名的唯一映射表（此前散在 BeanEmitter 的
accountName / accountFromString 两处，此处收敛为单一事实来源），
以及账户生命周期的编译期标注。

分工边界：
- open 声明不在此标注——它从事实清单派生
  （BeanEmitter.emitOpenDirectives ← datedFactLegs，日期取首触/期初）；
- close（现实注销）无法从事实清单派生（余额归零 ≠ 注销），
  必须人工编译期标注，见 AccountClosed。
-/
import MealLedger
import MealLedger.Balance

namespace MealLedger

/-- Account → Beancount 账户全名（内核大科目，纯机械映射）。 -/
def accountName : Account → String
  | Account.expensesRetail    => "Expenses:Retail"
  | Account.expensesShopping  => "Expenses:Shopping"
  | Account.incomeSalary      => "Income:Salary"
  | Account.assetBank         => "Assets:Bank"
  | Account.liabilityCredit   => "Liabilities:CreditCard"
  | Account.openingBalances   => "Equity:Opening-Balances"

/-- 内核账户全名 → 枚举（opening 行用）；与 accountName 同一张映射表。 -/
def accountFromString : String → Option Account
  | "Expenses:Retail"        => some .expensesRetail
  | "Expenses:Shopping"      => some .expensesShopping
  | "Income:Salary"          => some .incomeSalary
  | "Assets:Bank"            => some .assetBank
  | "Liabilities:CreditCard" => some .liabilityCredit
  | "Equity:Opening-Balances" => some .openingBalances
  | _                        => none

/-! ## 账户生命周期的编译期标注

open 与 close 是账户生命周期的两半，分工不对称：
- open 是**派生**的：首次触达即开户，日期从事实清单取首触/期初
  （emitOpenDirectives ← datedFactLegs），不需要也不应人工标注；
- close 是**标注**的：余额归零 ≠ 注销（本月花光 ≠ 银行销户，下月
  工资还会打进来），且运行时 CSV 数据给不出 CanClose 证明项，
  所以「卡已销户、离职」这类现实注销只能由人工作为编译期标注注入，
  本结构体是唯一入口。
-/

/--
账户注销标注（编译期经验公理）：「该账户在现实里已注销」的人工声明。
- date：注销日，经验层信息；close 日期不早于末笔过账的约束由
  bean-check 兑现，内核不管日期；
- h_zero：构造必须交出 CanClose 证明——余额非零的关户标注
  构造不出来，与 mkEntry 的 balanced 同一模式；
  Ledger.close（Balance.lean）可直接消费 h_zero 焊进依赖账本。
-/
structure AccountClosed (facts : List LedgerFact) (a : Account) where
  date   : String
  h_zero : CanClose facts a

/--
标注示例：消费 + 等额工资后 Assets:Bank 归零，注销标注可构造
（演示准入通道可兑现；真实注销是否发生由人工决定）。
-/
def assetBankClosedExample (m w : Merchant) (hm : m.sector ≠ .employer)
    (hw : w.sector = .employer) (amt : Nat) (date : String) :
    AccountClosed [LedgerFact.ev (Event.expense m amt hm),
                   LedgerFact.ev (Event.salary w amt hw)] Account.assetBank :=
  ⟨date, by simp [CanClose, balanceAfter, factEntry, mkEntry, deltaOf]; omega⟩

end MealLedger
