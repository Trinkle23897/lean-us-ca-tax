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

### 投资公司和个人股东

单身加州全年居民，工资 120,000 美元，收到普通股息 10,000 美元和资本利得分红 500 美元。投资公司披露其中 7,800 美元具备合格股息资格。保留股东自己在除息窗口内的持有期和风险降低日测试。[IRS Publication 550](https://www.irs.gov/publications/p550) · [FTB Schedule CA](https://www.ftb.ca.gov/forms/2025/2025-540-ca-instructions.html)

| 算例 | 股东合格股息 | 股东联邦税 | 股东加州税 | 股东合计 |
|---|---:|---:|---:|---:|
| `fund-owner-day60` | 0 | 20,342 | 7,891 | 28,233 |
| `fund-owner-day61` | 7,800 | 19,640 | 7,891 | 27,531 |

另行计算投资公司本身的联邦税 10,500 美元和加州税 4,420 美元。此入口限定一笔持仓、两地年度分配相同、给定公司收入调整额及无其他特殊项目。[投资人分配的条件](TaxLaw/CompanyAndShareholder.lean)

### 免税资格、业务亏损和计税年度

`charity-independent` 的盈利业务净赚 20,000 美元，另一项亏损 6,000 美元。按独立业务分别计算，无关业务两地税款合计 5,670 美元。作为同一项业务运行 `charity-together`，合计 3,879 美元。业务归属与费用分配须核实。2025 年加州免税资格使用 §23701 的修订前文本。[IRS §512](https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section512&num=0&edition=prelim) · [FTB 109](https://www.ftb.ca.gov/forms/2025/2025-109-booklet.html)

两处联邦与州的直接效果有差异。

- `office-newsletter` 在联邦适用简报基金例外，加州按政治机构扣除额计算。旧版 `committeeTax` 输入可设置 `newsletter` 为 `true`。省略时按一般政治组织计算。[IRS 1120-POL](https://www.irs.gov/instructions/i1120pol)
- 首次选择逐年确认债券增值时，`entityIncome-bondincreases-issued` 直接计 390 美元，`entityIncome-bondgrowthca-issued` 按州条文计当年 80 美元。加州会计方法变更的调整另行核定。[联邦 §454](https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section454&num=0&edition=prelim) · [加州 §24674](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24674.)

`Registered.entitiesAndInvestor` 将普通无关业务及投资公司的两地联算关联到所用条文和历史版本。`Registered.entityCaseCoverage` 对本批 148 个局部解释证明所有分支，并核对历批 282 个版本键互不重复。加州个人所得税第 10 部分及公司税第 11 部分分别有 445 / 445 和 592 / 592 个版本可以按条查询局部效果。

## 核验范围

本版有 9,207 个合成算例。表中统计已匹配全文、可输入事实核验至少一项局部法律效果的条文版本。同号的不同版本分别计数。

| 法典 | 可核验局部效果 | 有正文的版本 | 覆盖率 |
|---|---:|---:|---:|
| 联邦 | 566 | 1,900 | 29.79% |
| 加州 | 1,490 | 7,384 | 20.18% |
| 合计 | 2,056 | 9,284 | 22.15% |

**整条法律审定数为 0。** 各条适用条件、例外和法律效果的完整性仍须逐项核查。[审定条件](TaxLaw/Whole.lean)

Lean 检查的是给定模型和前提下的推导。实际适用的法条版本、外部事实和法律解释仍需逐项核对。

## 来源与许可

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
