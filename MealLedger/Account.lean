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

end MealLedger
