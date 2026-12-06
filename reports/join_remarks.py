#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
join_remarks.py —— 位置 B（消费期）join：账本保持最小，展示细分在报表端临时拼。

输入：
  ledger.bean          由 Lean emitter 产出，只带 merchant name 作展示主键
  merchant_remarks.csv 外部维表，人工/AI 维护，以 merchant 为唯一外键

用法：
  pip install beancount pandas
  python reports/join_remarks.py            # 默认读同目录上级的 ledger.bean
  python reports/join_remarks.py path/to/ledger.bean

边界（务必守住）：
  - join 出来的字段（retail_sub / note / budget_hint）只用于展示与聚合，
    绝不反向决定「这笔能不能记 expense」。准入判据留在 Lean 的 sector 层。
  - 维表 merchant 列必须唯一；重复会让 left join 行数膨胀。脚本会检测。
"""
import sys
import os
import pandas as pd

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_LEDGER = os.path.join(HERE, os.pardir, "ledger.bean")
REMARKS = os.path.join(HERE, os.pardir, "merchant_remarks.csv")


def load_ledger(path):
    """把 .bean 里 Expenses:* 的 posting 摊平成 DataFrame。"""
    from beancount import loader
    entries, errors, _ = loader.load_file(path)
    if errors:
        print("⚠️  bean-check 有错，先修：")
        for e in errors:
            print("   ", e)
    rows = []
    for e in entries:
        if e.__class__.__name__ != "Transaction":
            continue
        for p in e.postings:
            if p.account.startswith("Expenses:"):
                rows.append({
                    "date": e.date,
                    "merchant": e.narration or "",
                    "account": p.account,
                    "amount": float(p.units.number),
                })
    return pd.DataFrame(rows)


def main(ledger_path=DEFAULT_LEDGER):
    df = load_ledger(ledger_path)
    if df.empty:
        print("（账本里没有 Expenses posting，先跑 emitter 出 ledger.bean）")
        return

    remarks = pd.read_csv(REMARKS)
    # 维表主键唯一性检查——防 left join 行数膨胀
    dup = remarks[remarks["merchant"].duplicated(keep=False)]["merchant"].unique()
    if len(dup):
        print(f"❌ merchant_remarks.csv 的 merchant 有重复主键：{dup}，先去重再跑")
        return

    enriched = df.merge(remarks, on="merchant", how="left")
    # 行数守恒：join 不得增删账本行
    assert len(enriched) == len(df), "join 后行数变了，检查维表主键"

    # 未命中维表的商户——新商户第一次消费会落这里，必须回填维表
    unmapped = sorted(enriched[enriched["retail_sub"].isna()]["merchant"].unique())
    if unmapped:
        print(f"⚠️  维表缺这些商户，去 merchant_remarks.csv 补：{unmapped}")

    # —— 视图 1：各商户花销（日常主视图）——
    by_merchant = (enriched.groupby("merchant")["amount"].sum()
                   .sort_values(ascending=False))
    print("\n== 各商户花销 ==")
    print(by_merchant.to_string())

    # —— 视图 2：retail 下按 subclass 聚合（想看便利店 vs 咖啡馆时）——
    by_sub = (enriched.dropna(subset=["retail_sub"])
              .groupby("retail_sub")["amount"].sum()
              .sort_values(ascending=False))
    print("\n== retail 子类合计 ==")
    print(by_sub.to_string())

    # —— 视图 3：预算执行 ——
    budget = (enriched.dropna(subset=["budget_hint"])
              .groupby("merchant")
              .agg(spent=("amount", "sum"), budget=("budget_hint", "first"))
              .assign(remaining=lambda x: x["budget"] - x["spent"]))
    if not budget.empty:
        print("\n== 预算执行 ==")
        print(budget.to_string())

    # 落 CSV 供 fava 外围 / Excel / Streamlit 消费
    os.makedirs(os.path.join(HERE, os.pardir, "reports"), exist_ok=True)
    out = os.path.join(HERE, os.pardir, "reports", "by_merchant.csv")
    by_merchant.to_csv(out, encoding="utf-8-sig")
    print(f"\n已写出 {os.path.normpath(out)}")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else DEFAULT_LEDGER)
