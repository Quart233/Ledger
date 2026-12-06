/-
反例：试图用「美宜佳（convenience）」构造一个 salary 收入事件。
预期：Lean 类型检查器直接拒绝，编译不过。

跑法：lake env lean BadExample.lean
期望结果：报错，提示 Event.salary 需要 m.kind = employer，
但 meiyijia.kind 是 convenience，无法统一。
-/
import MealLedger

namespace MealLedger.BadExample

open MealLedger

/-- 美宜佳：kind = convenience -/
def meiyijia : Merchant := { name := "美宜佳", kind := .convenience }

/--
下面这一行是「常识违规」在类型层的等价物：
想让便利店出现在收入侧，就必须能构造一个 Event.employer，
但 Event.salary 的证明参数要求 m.kind = employer，
而 meiyijia.kind 实际是 convenience —— 类型检查器拒绝。
-/
def illegal : Event MerchantKind.employer :=
  Event.salary meiyijia 100000 ?_

end MealLedger.BadExample
