/-
反例：试图用「美宜佳（retail）」构造一个 salary 收入事件。
预期：Lean 类型检查器直接拒绝，编译不过。

跑法：lake env lean BadExample.lean
期望结果：
  error: don't know how to synthesize placeholder
  context: ⊢ meiyijia.sector = MerchantSector.employer
美宜佳的 sector 是 retail，给不出这份证明。salary 的结果类型是
Event .employer，不是先造出 Event meiyijia.sector 再对注解。
-/
import MealLedger

namespace MealLedger.BadExample

open MealLedger

/-- 美宜佳：sector = retail -/
def meiyijia : Merchant := { name := "美宜佳", sector := .retail }

/--
下面这一行是「常识违规」在类型层的等价物：
salary 的结果类型就是 Event .employer，构造它还要一份
m.sector = employer。美宜佳的 sector 是 retail，这份证明综合不出来。
-/
def illegal : Event MerchantSector.employer :=
  Event.salary meiyijia 100000 ?_

end MealLedger.BadExample
