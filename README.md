# 用 Lean 联算联邦税和加州税

本项目以 2025 纳税年度为主，包含美国《国内税收法典》（Title 26）与加州《税收法典》（RTC）的条文、计算规则、证明和合成算例。加州普通担保房产税算例采用 2025–26 财年。

## 跑一组个人所得税算例

安装 [Lean 4.35.0 和 Lake](https://github.com/leanprover/lean4/releases/tag/v4.35.0)，在仓库根目录运行以下命令。

```sh
lake build taxlaw
lake exe taxlaw example salt-december
lake exe taxlaw example salt-january
```

两例只改了 3,000 美元加州预估税的付款日。联算结果中的 2025 年净税额如下，单位为美元。[算例定义](TaxLaw/TaxDeduction.lean)

| 付款日 | 联邦 | 加州 | 合计 |
|---|---:|---:|---:|
| 2025-12-31 | 12,520 | 4,191 | 16,711 |
| 2026-01-02 | 13,180 | 4,191 | 17,371 |

`lake exe taxlaw template` 列出算例名称。用 `template NAME` 获取一份完整输入，`calc` 从标准输入读取一行 JSON。[计算入口](LawRun.lean) · [输入类型与算例](TaxLaw/API.lean)

## 复验证明

```sh
lake build +LawAudit taxlaw > build.log 2>&1
lake env leanchecker --fresh LawAudit
```

第一步检查登记的定理及其公理依赖，并将核查结果写入日志。第二步在空环境中用 Lean 内核重新检查。初次编译和复验可能需要数小时。

- [FirstProof.lean](FirstProof.lean)、[AgeExamples.lean](AgeExamples.lean) 和 [TeacherSplit.lean](TeacherSplit.lean) 分别示范赡养费、年龄例外与教师支出怎样影响两地的结果。
- [联邦个税](vendor/TaxCode/Individual)、[加州税](California)、[联算与专题](TaxLaw) 包含个人、公司、销售与使用税、房产税等模型。
- [条号与版本](Required.lean)、[条文与模型](Incorporated.lean)、[定理登记](Registered.lean) 和 [算例证明](ReplayAll.lean) 按版本或算例关联。
- 可以另跑 `lake env lean Election.lean` 和 `lake env lean StockCredit.lean`，分别检查扣除选择和股票利得对抵免的影响。

## 更多联算示例

### 平台代收与买方申报

`TaxLaw.RetailTransactionsLaw.checkout` 将单笔普通网购的代收判断与 2025 年两地个人所得税联算。平台及关联方累计交付额恰为 500,000 美元、仅凭销售额判断征管联系时，检验成交前和成交后的门槛。三种演算均为洛杉矶市 2,000 美元的同一笔州外购买。

```sh
lake exe taxlaw example market-crosses
lake exe taxlaw example market-duty
lake exe taxlaw example market-receipt
```

具有代收义务但尚无付款时，Form 540 第 91 行为 195 美元。取得全额付款的合格凭证后，该行为零。联邦及加州所得税净额合计均为 18,511 美元。[平台和个人联算](TaxLaw/MarketplaceOnBothForms.lean)

### 汽车销售和使用

```sh
lake exe taxlaw example truck-first-sale
lake exe taxlaw example truck-lighter
lake exe taxlaw example heavy-passenger
lake exe taxlaw example transaction-initial-exact
```

独立经销商首次出售重型卡车，现金 90,000 美元，旧车抵价 10,000 美元。另列联邦与加州税款。首次零售的重量为 33,001 磅，年度牵引使用的应税总重为 79,000 磅。六条轮胎已在原价中，按制造商的应税处分记录抵免 75.60 美元。联邦零售净税 11,924.40 美元，加州及地方销售税 9,750 美元。2025 年 7 月开始使用，全年公路税 550 美元。各项义务合计 22,224.40 美元。[车辆联算](TaxLaw/VehicleInBothTaxSystems.lean) · [加州 §6012](https://cdtfa.ca.gov/lawguides/vol1/sutl/6012.html)

`Registered.marketplaceAndVehicles` 关联平台条款、联邦车辆和轮胎条款、加州售价与销售总收入规则。证明确实返回的结果同时满足相应的逐条判断和联算恒等式。

- 轮胎单独计税按十磅整段向下取整，参考 IRS 拟议规则。联算只接受无余数的超额载重。重型车发票的精确单位为万分之一美分，最终金额四舍五入至美分。[IRS Publication 510](https://www.irs.gov/publications/p510) · [IRS 公报 2016-16](https://www.irs.gov/irb/2016-16_IRB)
- 公路税分别计算法条与 2025 年 Form 2290 说明下的暂缓。预计里程恰好等于 5,000 英里或合格农用的 7,500 英里，且最终金额有差异时，联算返回待核实。实际里程的免税及退款另行计算。[IRC §4483](https://uscode.house.gov/us/usc/119-118/t26/s4483/) · [Form 2290 说明](https://www.irs.gov/pub/irs-prior/i2290--2025.pdf)
- 加州居家支持服务税的情景以另经核实的联邦批准为前提。`§6276.1` 的估值仅在独立确定适用依据时计算。其所引用的 `§6276` 已废止。州外车辆推定按日期选择 `§6247` 和 `§6248` 的版本。[CDTFA §6276](https://www.cdtfa.ca.gov/lawguides/vol1/sutl/6276.html) · [CDTFA §6248](https://www.cdtfa.ca.gov/lawguides/vol1/sutl/6248.html)

`Registered.retailCaseCoverage` 为 100 个条文版本验证所选解释与程序对全部输入一致，历批 382 个版本互不重复。另有 3 个历史版本支持查询。2026 年的车辆推定新规则和单独计算的移动房屋估价公式未计入这 100 个版本。

## 核验范围

本版有 9,396 个合成算例。表中统计已匹配全文、可输入事实核验至少一项局部法律效果的条文版本。同号的不同版本分别计数。

| 法典 | 可核验局部效果 | 有正文的版本 | 覆盖率 |
|---|---:|---:|---:|
| 联邦 | 576 | 1,900 | 30.32% |
| 加州 | 1,583 | 7,384 | 21.44% |
| 合计 | 2,159 | 9,284 | 23.26% |

**整条法律审定数为 0。** 各条适用条件、例外和法律效果的完整性仍须逐项核查。[审定条件](TaxLaw/Whole.lean)

Lean 检查的是给定模型和前提下的推导。实际适用的法条版本、外部事实和法律解释仍需逐项核对。

## 来源与许可

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
