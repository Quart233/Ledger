# MealLedger · 依赖类型把「美宜佳不该出现在 Income」变成编译错误

一个最小可运行的 Lean 4 骨架，展示如何把规则表里的「禁令 + 一句给人的旁白」
升级为「构造子层面的类型约束」——违反它不是被事后解释，而是**编译不过**。

## 文件

| 文件 | 作用 |
|---|---|
| `MealLedger.lean` | 主代码：`MerchantKind` / `Event` / `Entry` / `mkEntry` + 4 条定理 |
| `BadExample.lean` | 反例：试图用便利店构造工资收入事件，预期类型检查失败 |
| `lakefile.toml` | Lake 项目描述：根库 `MealLedger`（仅用 Lean 核心，无外部依赖） |
| `lean-toolchain` | Lean 工具链版本锁定（lean4:v4.15.0） |

## 设计要点

1. `MerchantKind` 是**唯一需要人工/AI 注入的经验判断层**——「美宜佳是 convenience」这行是公理，不证明。
2. `Event : MerchantKind → Type` 是索引族，构造子把「商户类别 → 允许的科目方向」绑死：
   - `expense` 只产出 `Event convenience`
   - `salary` 只产出 `Event employer`
   - `creditRepay` 只产出 `Event bank`
3. `mkEntry` 是**唯一**的分录生成器；`Entry` 类型里内嵌 `balanced` 字段，
   不平衡的分录在 Lean 里构造不出来。
4. 4 条定理把业务语义钉在类型层：
   - `expense_debit_is_expense` / `salary_credit_is_income`：方向固定
   - `mkEntry_balanced`：任何事件都借贷相等
   - `expense_never_income`：**消费事件永远不会落到 Income:Salary**（这就是「美宜佳不该出现在收入」的结构化表达）

## 跑法

```bash
# 1. 装 elan（Lean 版本管理器，见 https://leanprover.github.io/elan/）
#    进入项目目录后，工具链会按 lean-toolchain 自动下载 lean4:v4.15.0
lake build                    # 主模块应编译通过

# 2. 验证反例被拒绝
lake env lean BadExample.lean
# 期望：非零退出，报错大意是
#   don't know how to synthesize placeholder
#   ⊢ meiyijia.kind = MerchantKind.employer
# `?_` 是 Event.salary 的证明参数（m.kind = employer）。
# meiyijia.kind 实际是 convenience，这个证明填不上。
```

## 边界（必须诚实标注）

DTT 保证的是「一旦承认美宜佳 ∈ convenience，那么它绝不会出现在 Income 里」这条
**一致性**全程成立。它**不**保证「美宜佳到底是不是 convenience」——这一步仍是不可
证明的经验判断，靠人工标注 + 黄金样例锚定。公理层没有消失，只是被压缩到最小且清晰可数。
