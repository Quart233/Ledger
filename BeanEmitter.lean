import MealLedger.BeanEmitter

/-
入口（meal-entries 的 exe root）：从 events.csv 读入经验层数据，
经内核构造 Event，再写出 ledger.bean。
发射器本体在 `MealLedger/BeanEmitter.lean`；样例 case 在 `examples/SampleEvents.lean`。
`lean --run` 只认根命名空间的 `main`；被拒行以非零码退出，账本不落盘。
-/
def main : IO Unit := do
  match MealLedger.BeanEmitter.parseCsv (← IO.FS.readFile "events.csv") with
  | .ok evs => do
      IO.FS.writeFile "ledger.bean" (MealLedger.BeanEmitter.renderEvents evs [])
      IO.println "written: ledger.bean"
  | .error e => do
      IO.eprintln s!"csv rejected: {e}"
      IO.Process.exit 1
