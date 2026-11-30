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

### 公司、业主和雇员

两家符合算例前提的境内 C 公司，扣州税前分别盈利 200,000 美元和亏损 80,000 美元。在联邦和加州，成为同一集团的条件不同。模型按表决权、股票价值、优先股条款及申报选择判断联邦合并申报，另按控制权、业务一体化和销售地计算加州税。州税扣除发生在本年度，联邦应税所得也随之变化。[IRC §1504](https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section1504&num=0&edition=prelim) · [FTB 1061](https://www.ftb.ca.gov/forms/2025/2025-1061-publication.pdf)

| 算例 | 合并计算的范围 | 联邦所得税 | 加州税 | 合计 |
|---|---|---:|---:|---:|
| `both-groups` | 两地均合并 | 23,808 | 6,630 | 30,438 |
| `state-group-only` | 只在加州合并 | 40,886 | 6,630 | 47,516 |
| `us-group-only` | 只在联邦合并 | 21,814 | 16,123 | 37,937 |
| `two-separate` | 两地分别计算每家公司 | 38,782 | 16,123 | 54,905 |
| `group-throwback` | 合并，部分销售额归回发货州 | 23,474 | 8,221 | 31,695 |

`group-month-60` 和 `group-month-61` 检验退出后再次加入原母公司集团的限制。算例假定双方均全年在加州纳税，只有普通经营损益和对外货物销售。股权分类、经营一体化、费用归属及纳税地需逐项确定。

**上市公司回购**　`issuer-threshold` 的年度计入回购额为 1,000,000 美元，回购消费税为零。增加一美元运行 `issuer-extra-dollar`，消费税为 10,000.01 美元。净额扣除本年发行的 20,000 美元股份后，`issuer-new-shares` 的消费税为 9,800.01 美元。所得税分别为联邦 18,485、加州 8,575 美元。消费税使用取整前的美分值，并与所得税分列。[IRS Form 7208](https://www.irs.gov/instructions/i7208)

**个人联算**　`hire-both` 计算独资业主申请两项雇用抵免后的税额，联邦含自雇税合计 14,152 美元，加州 187 美元。州抵免预约晚一天运行 `hire-ca-late`，加州税增至 2,487 美元。`rent-halves` 计算同住配偶分开申报时平分加州租客抵免的结果。[FTB 3831](https://www.ftb.ca.gov/forms/2025/2025-3831.pdf) · [FTB 540](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)

`Registered.companiesOnBothReturns` 将计税入口与逐条规则关联。`Registered.shortCompanySections` 检查新增 59 项规则的普通情形、例外和不适用情形，并核对历批共 134 个版本键互不重复。证明以模型列出的事实及所引用条款的适用性为前提。

## 核验范围

本版有 8,846 个合成算例。表中统计已匹配全文、可输入事实核验至少一项局部法律效果的条文版本。同号的不同版本分别计数。

| 法典 | 可核验局部效果 | 有正文的版本 | 覆盖率 |
|---|---:|---:|---:|
| 联邦 | 501 | 1,900 | 26.37% |
| 加州 | 1,390 | 7,384 | 18.82% |
| 合计 | 1,891 | 9,284 | 20.37% |

**整条法律审定数为 0。** 各条适用条件、例外和法律效果的完整性仍须逐项核查。[审定条件](TaxLaw/Whole.lean)

本次核验发现以下待修正项。

- 加州 §24674(a) 折价债券增值项目直接计入当年增值。旧计算函数还会套用联邦 §454(a) 首次选择时的往年补计额。会计方法变更的过渡调整须另行核实。
- 联邦 §527(g) 简报专用基金的 100 美元扣除应为 0。当前政治机构算例以一般政治组织为前提，将简报基金作为一般组织录入时可能少计联邦所得税。

Lean 检查的是给定模型和前提下的推导。实际适用的法条版本、外部事实和法律解释仍需逐项核对。

## 来源与许可

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
