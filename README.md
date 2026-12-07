# MealLedger · 传统账本只记「记了什么」，不记「凭什么这么记」

这个项目用 Lean 把那句「凭什么这么记」的常识写成机器能检查的规则：
美宜佳是便利店，便利店不发工资，所以它的账永远进不了收入。
规则一旦写进去，违反它的分录不是被检查出来，而是根本造不出来。
产出仍是标准 Beancount 账本，`bean-check` 校验、`fava` 查看、
Pandas 消费期 join 外部维表做聚合，一样不落。

## 痛点（对比传统记账流程，这套骨架到底解决什么）

一句话：它不解决「账对不对」，它解决「人的判断在哪里进入账本、以什么形式进入、由谁背书」。
传统会计里经验判断直接混在每一笔记账动作中，没有形式化的入口；这里把入口做成了可数的、被类型检查器站岗的（协作闭环见 `AGENT.md`）。

| 痛点 | 传统流程 | 这个骨架 |
|---|---|---|
| 经验判断摊薄在每笔动作里 | 每录一笔账都要重新行使一次商户归类和方向判断，每次都可能出错、走样、被 AI 幻觉污染 | 人工标注收敛为一次动作：标一次「美宜佳 ∈ retail」，`by decide` 兑现成公理，之后所有下游分录、定理、报表自动继承这个判断。经验支出一次，担保无限复用 |
| 业务规则只活在文档里 | 规则写在 wiki、规则表、代码注释里，代码不强制，半年后规则和实现脱节 | 规则就是类型 `Event : MerchantSector → Type`，规则与分录生成同源（`mkEntry` 只匹配这些构造子），不存在「文档说一套、代码做一套」的缝隙 |
| 规则违反应事后发现 | 美宜佳出现在 `Income:Salary` 是一条合法分录，靠月末审阅报表、异常检查、审计才被捞出，发现时错误已传染下游聚合 | 这条分录根本构造不出来：缺的是 `retail = employer` 这份证明。坏数据不存在，而不是坏数据被检测 |
| 模型自述自带信用 | LLM 生成账本时同时扮演立法者和执法者，错了还振振有词 | 裁判外置给类型检查器：「模型口述『证完了』不算数」（`AGENT.md` 第 4 步）。`retail = employer` 这份证明模型造不出来，`BadExample.lean` 会被拒绝 |
| 审计面 = 全部账目 | 抽查分录，查出错账还要回溯整条业务链找原因 | 审计面缩小到两样：标过的公理对不对（经验层），公理到分录的推导是否成立（机器已兜底）。打回路径按层级定位：Lean 拒绝改规则表，`bean-check` 失败改分录，对账不符回公理层 |

不变的仍然是账证相符、账实相符——见「边界」。

## 文件

| 文件 | 作用 |
|---|---|
| `MealLedger.lean` | 主代码：`MerchantSector` / `Event` / `Entry` / `mkEntry` + 定理 |
| `MealLedger/Account.lean` | 账户声明层：账户↔Beancount 全名单一映射 + 账户生命周期编译期标注（`AccountClosed`，唯一注销入口） |
| `MealLedger/Balance.lean` | 状态层：余额归约 `balanceAfter` 与「期初+发生=期末」定理、非零期初配平 `mkOpeningEntry`、依赖账本 `Ledger`（close 构造强制余额归零） |
| `BadExample.lean` | 反例：试图让零售商户（美宜佳）发工资，预期类型检查失败 |
| `BeanEmitter.lean` | `meal-entries` 入口：读 events.csv 写出 `ledger.bean` |
| `MealLedger/BeanEmitter.lean` | 发射器本体：CSV → 事实清单适配器（事件行 + opening 期初行，证明运行时构造）+ 渲染 `.bean`（open 派生、close 吃编译期标注） |
| `examples/SampleEvents.lean` | 示例 case：完整生命周期（期初 → 交易 → 还清 → 销户）`sampleFacts` + 注销标注 `sampleCloses`（`lake exe sample-events`） |
| `events.csv` | 经验层事实清单（5 列：kind,name,sector,date,amt）：事件行 + `opening` 行（非零期初公理，name=账户全名、sector 留空），账本的唯一外部输入 |
| `lakefile.toml` | Lake 项目描述（仅用 Lean 核心，无外部依赖；含 `meal-entries` / `sample-events` 可执行） |
| `lean-toolchain` | Lean 工具链版本锁定（lean4:v4.15.0） |

## 设计要点

1. **`MerchantSector` 是内核唯一需要的人工/AI 经验判断层**，只编码准入
   所需的最小分类：`retail / financial / government / employer / person`。
   「美宜佳 ∈ retail」这行是公理，不证明； retail 下面的便利店 / 咖啡馆 /
   超市等细分（RetailSub）**不进类型**，外移到 `merchant_remarks.csv`。

2. **`Event : MerchantSector → Type` 是索引族（indexed family）**，构造子把
   「商户 sector → 允许的事件方向」焊死：
   - `expense` 落在商户自己的 sector 上，且 `m.sector ≠ .employer` —— 零售、银行、政府、个人都能消费
   - `salary` 只落在 `Event .employer`，前提是证明 `m.sector = .employer`
   - `creditRepay` 只落在 `Event .financial`，前提是证明 `m.sector = .financial`

   证明把商户焊到结果索引上。证不出来，这项就不存在，而不是先得到一条
   `Event m.sector` 再和注解对不上。禁令挂在 sector 层，覆盖整个 retail 家族；
   美宜佳只是被顺带覆盖的一个实例。

3. **`mkEntry` 是唯一的分录生成器**；`Entry` 类型里内嵌 `balanced` 字段，
   不平衡的分录在 Lean 里构造不出来。

4. **定理把业务语义钉在类型层**：
   - `expense_debit_is_expense` / `salary_credit_is_income`：方向固定
   - `mkEntry_balanced`：任何事件都借贷相等（结构层勾稽）
   - `expense_never_income`：**消费事件产出的分录，借贷两腿都不可能落在
     `Income:Salary`** —— 这就是「美宜佳不该出现在收入」的结构化表达

5. **展示细分外移到维表 join**。`.bean` 只保留 merchant 名作展示主键；
   `retail_sub` / `note` / `budget_hint` 等字段躺在 `merchant_remarks.csv`，
   消费期用 Pandas 以 merchant name 为外键 left join。加列不动内核。

6. **外部输入用霍尔三元组收口：$\{P\}\; T(D)\; \{Q\}$，规格住在内核，不在校验层**。
   P 是内核命题：`Event` 构造子内嵌的证明义务（`m.sector ≠ .employer` 等），
   以及由它们一次证出、对任意事件成立的定理（`balanced`、`expense_never_income`）。
   CSV 只是外部世界递进来的未类型化数据 D；`parseRow` / `parseCsv` 就是 T(D)
   算子——把 D 变成带证明的输入：逐分支 discharge P（merchant 在 match 分支内
   以字面 sector 构造，`rfl` / `by simp` 运行时归约出证明），discharge 不了就
   返回 `.error` 且不落盘。五列齐全、sector 字符串可识别这些检查只是算子的
   卫语句，决定走哪个分支；准入与否最终由「造不造得出 P 的证明」裁决。
   于是三元组编译期一次证完、对所有 D 生效：内核定理就是 `{P} T {Q}` 的验证
   本身，运行期不做推理，只做证明的生产。副作用关在 `main : IO Unit` 薄壳里，
   T 的推理域全在纯函数空间，IO 只贡献 D。Haskell 给了形状，Lean 给了内容。

7. **账本状态层：期初 + 发生 = 期末 已形式化为归约不变量**
   （`MealLedger/Balance.lean`），账户生命周期两侧不对称地收口：
   - `balanceAfter` + `balanceOf_foldl`：期末 = 期初 + Σ发生，对事实流归纳
     一次证出；「首触即开户（隐式期初 0）」是推导不是公理——`balanceOf_foldState`
     证明自动开户的状态归约与平凡归约同余额，所以 Beancount 的 open 声明
     （含日期）由 emitter 从事实清单派生，无需人工标注；
   - 非零期初是经验公理：数值来自对账单（CSV `opening` 行），内核不猜数，
     只负责 `mkOpeningEntry` 把它配平成 Entry（权益腿固定 Equity:Opening-Balances，
     负债欠款记贷方），平衡证明 `rfl` 即得；
   - 注销不对称于开户：余额归零 ≠ 注销（本月花光 ≠ 银行销户，下月工资
     还会打进来），`CanClose` 只是必要条件。依赖账本 `Ledger`（以事实清单
     为索引）的 `close` 构造子与声明层 `AccountClosed` 标注都必须携带
     余额归零证明——余额非零的关户构造不出来，与「美宜佳发不出工资」
     同一堵墙；是否真的关户由人工编译期标注（`Account.lean`，唯一入口），
     运行时 CSV 无注销准入通道，这是设计意图而非待办。

## 跑法

```bash
# 1. 装 elan（Lean 版本管理器，见 https://leanprover.github.io/elan/）
#    进入项目目录后，工具链按 lean-toolchain 自动下载 lean4:v4.15.0
lake build MealLedger          # 主模块应编译通过

# 2. 验证反例被拒绝
lake env lean BadExample.lean
# 期望：
#   error: don't know how to synthesize placeholder
#   context:
#   ⊢ meiyijia.sector = MerchantSector.employer
# （美宜佳的 sector 是 .retail。salary 的结果类型就是 Event .employer，
#   失败点是给不出 retail = employer 这份证明。）

# 3. 生成 Beancount 账本（从 events.csv 读入事实清单，任一行被拒则不落盘）
lake build meal-entries
./.lake/build/bin/meal-entries # 或 lake exe meal-entries
                               # 或 lake env lean --run BeanEmitter.lean

# 3b. 运行示例 case（内置样例，不依赖 events.csv）
lake exe sample-events
# 完整生命周期：信用卡欠款期初 → 交易 → 2026-12-06 还清 →
# 余额归零证明编译期兑现 → 人工标注 2026-12-31 销户 → close 指令

# 4. 校验 + 查看
bean-check ledger.bean         # 无输出 = 通过
fava ledger.bean               # 浏览器打开 http://localhost:5000

# 5. 消费期 join 维表做聚合（位置 B）
python reports/join_remarks.py # 读 ledger.bean + merchant_remarks.csv
                               # 出 by_merchant / by_sub / budget 视图
```

## 分层边界（这套架构的含价值所在）

两条切面。第一条回答改动落在哪一层，第二条回答谁在担保什么。

**改动隔离**

| 层 | 关心维度 | 粒度 | 工具 | 谁在用 |
|---|---|---|---|---|
| 内核公理 | `sector` | 粗（retail / employer / …） | Lean 类型检查器 | 编译期 |
| 记账与平衡 | 账户 / 金额 | 分录级 | Beancount + `bean-check` | 运行期 |
| 展示细分 | `merchant.name` + 维表字段 | 细（美宜佳 / 便利店 / …） | Pandas join + fava | 消费期 |

```plain
[Lean 内核]   Merchant { name, sector }         ← 只有 sector 参与公理
                     ↓ emitter
[Beancount]   Expenses:Retail:Meiyijia 35 CNY   ← 按 merchant name 落叶子
                     ↑ join on merchant name
[外部维表]    merchant_remarks.csv
              merchant,     retail_sub,  note,        ...
              美宜佳,       convenience, 日用品/零食
              星巴克,       cafe,        工作日咖啡
              山姆,         supermarket, 大采购
```

**改任一层不惊动另外两层**：加新商户细分 → 改 CSV；加新 sector → 改 Lean；
换报表工具 → 改消费脚本。

**证明责任**

```plain
[经验公理]   流水完整、商户归类正确           ← 不可证，黄金样例 + 人工
             期初存量数值（对账单）           ← 不可证，经验公理，内核只配平
             账户是否注销                     ← 不可证，人工编译期标注
     ↓
[Lean 内核]  单笔平衡 + 方向约束              ← 已证，编译期
             期初 + 发生 = 期末               ← 已证，balanceOf_foldl 归纳
             首触即开户 = 隐式期初 0          ← 已证，balanceOf_foldState
             关户的可关性（CanClose）        ← 已证；余额非零则构造不出
     ↓
[bean-check] balance 断言 = 过账加总          ← 运行期兜底
             断言金额来自银行 / 库存           ← 数字仍是经验输入
             close 日期不早于末笔过账        ← 日期合法性，内核不管日期
     ↓
[fava / join] 报表与细分                      ← 不参与证明
```

单笔平衡和方向约束由 `mkEntry` 在编译期给出；「期初 + 发生 = 期末」已在
`Balance.lean` 形式化为归约不变量（含非零期初：内核只负责把对账单给的数
配平，不猜数）。注销两侧分工不对称：**open 是派生的**（首次触达即开户，
日期从事实清单取首触/期初日），**close 是标注的**（`CanClose` 证明携带的
必要条件 + 人工标注唯一入口 `AccountClosed`）；余额归零 ≠ 注销，归零时刻
是事实流的函数而非账本事实。`bean-check` 复查过账，并用 `balance` 断言
对着银行或库存给出的数字，另兕底 close 日期不早于末笔过账。

**两层各自的三元组**（上图按层组合的精确化；每条标注验证状态）

```plain
内核层（编译期已证，对任意事件成立）
{P} e : Event s                        {P} ∃ m amt h, e = Event.expense m amt h
{T} mkEntry e                              （h : m.sector ≠ .employer 已兑现）
{Q} debit.amount = credit.amount       {T} mkEntry e
    —— mkEntry_balanced               {Q} debit.account  ≠ Income:Salary
                                       ∧   credit.account ≠ Income:Salary
                                           —— expense_never_income

bean-check 层（外部信任，文件级兜底）
{P} ledger.bean 合法 ∧ balance 断言数字来自银行/库存
{T} bean-check
{Q} balance 断言 = 过账加总
```

中间的 emitter **没有自己的三元组，也不该有**：它对 bean-check 只是隐式担保
（纯函数、无副作用、只搬运已平衡的 Entry），文件层的显式复查归 bean-check。
这正是 AGENT.md「各层对外只能说这些」的要求——emitter 层只声称序列化，
不声称它没检查过的性质。曾经试过把 emitter 层的金额守恒也升成定理，
但那条定理只能对自制的镜像读取器陈述，对 bean-check 的真正判据
（beancount 语法 + 过账加总）证不了任何东西，担保仍是隐式的，
而已在 AGENT 循环里必跑的 bean-check 面前边际价值为零——已撤。

唯一留在源头的防守是 CSV 适配层（parse，非 emitter）的两道卫生闸门，
它们拒的是坏数据进门而非已成形的坏文件：商户名含双引号会打穿
beancount 引号语法（parseLine 拒），expense 商户名含空格无法作
叶子科目（parseRow 拒），被拒行不落盘、报错精确到行。

## 边界（必须诚实标注）

DTT 保证的是「一旦承认美宜佳 ∈ retail，那么它绝不会出现在 Income 里」这条
**一致性**全程成立。它**不**保证「美宜佳到底是不是 retail」——这一步仍是不可
证明的经验判断，靠人工标注 + 黄金样例锚定。公理层没有消失，只是被压缩到最小
且清晰可数。

同样保证不了：**账证相符**（账面 = 银行流水）、**账实相符**（账面 = 保险柜）
这类依赖外部现实的勾稽，只能靠 `balance` 断言 + 人工对账兜底。形式化验证
替代的是结构层的手工核对，不是现实层的判断。
