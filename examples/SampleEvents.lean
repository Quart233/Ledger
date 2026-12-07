/-
示例 case：三个事件走完整内核（mkEntry 已证 balanced），产出一段真实 .bean。
从 BeanEmitter 抽出，只含经验层的样例数据；渲染逻辑本体在 MealLedger/BeanEmitter.lean。

运行：`lake build sample-events && lake exe sample-events`
-/
import MealLedger.BeanEmitter

open MealLedger.BeanEmitter

namespace MealLedger.Examples

def acmeCorp : Merchant := { name := "Acme Corp", sector := .employer }
def cmbBank  : Merchant := { name := "招行代扣",  sector := .financial }

/--
示例事实清单（经验层标注好的结果）：两笔非零期初公理 + 三个事件。
期初 1234.56（银行存款）与 35.00（信用卡欠款）来自对账单，是经验公理；
内核只负责 mkOpeningEntry 配平（负债欠款记贷方）。
-/
def sampleFacts : List DatedFact :=
  [ .opening .assetBank "2025-12-31" 123456                                                   -- 期初：银行 1234.56
  , .opening .liabilityCredit "2025-12-31" 3500                                               -- 期初：信用卡欠款 35.00
  , .ev ⟨_, { date := "2026-12-01", event := Event.expense meiyijia 3500 meiyijia_not_employer }⟩  -- 美宜佳 35.00
  , .ev ⟨_, { date := "2026-12-05", event := Event.salary acmeCorp 800000 rfl }⟩                  -- 工资 8000.00
  , .ev ⟨_, { date := "2026-12-06", event := Event.creditRepay cmbBank 3500 rfl }⟩                -- 还清信用卡欠款
  ]

/--
示例注销标注：信用卡欠款期初 35.00，2026-12-06 还清后整段事实流上
余额归零（h_zero 由编译期计算兑现），人工标注 2026-12-31 销户。
注意余额归零只是必要条件：是否销户由人决定，故这是标注而非派生。
-/
def sampleCloses : List (Σ a : Account, MealLedger.AccountClosed (toKernelFacts sampleFacts) a) :=
  let h_zero : CanClose (toKernelFacts sampleFacts) Account.liabilityCredit := by
    simp [CanClose, balanceAfter, toKernelFacts, toLedgerFact, factEntry,
      mkEntry, mkOpeningEntry, deltaOf]
  [ ⟨.liabilityCredit, { date := "2026-12-31", h_zero := h_zero }⟩ ]

/-- 内置样例事实清单的渲染结果。 -/
def renderAll : String := renderEvents sampleFacts sampleCloses

end MealLedger.Examples

/-- 打印样例渲染结果（对照 bean-check / 人工对账用）。 -/
def main : IO Unit := IO.println MealLedger.Examples.renderAll
