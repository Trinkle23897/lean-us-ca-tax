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

使用 `lake exe taxlaw example 名称` 运行下面的合成算例。净税按 2025 税年计，单位为美元。

| 名称 | 所问情形 | 两地净税合计 |
|---|---|---:|
| `options-early` | 上年行权的 ISO 在持股一周年当天出售 | 6,941 |
| `options-full` | 晚一天卖出，售价与股数相同 | 9,981 |
| `inherited-regular` | 整笔继承退休金按普通税计算 | 44,390 |
| `inherited-ten` | 相同分配，两地选择十年平均法 | 30,935 |
| `return-qualified` | 经合格替代计划返还雇主，含消费税 | 47,177 |
| `interest-trust-ca` | 信托与全年居民受益人合计 | 41,687 |
| `interest-trust-nr` | 同一利息分配，受益人是全年非居民 | 34,569 |

期权算例分别计算最低税抵免，剩余可结转的联邦抵免为 11,692 和 33,272。信托各方独立申报。单独申报合格残疾信托的非最终分配年度时，在 541 表输入中填写联邦 §67(e) 的 `disabilityAGI`。

同一店主申报联邦与加州个税。下面的净税含本例的自雇税。

| 名称 | 所问情形 | 两地净税合计 |
|---|---|---:|
| `shop-ramp` | 合格设施费用和辅助服务两笔支出 | 14,780 |
| `shop-new-door` | 设施启用日晚一天 | 18,617 |
| `shop-ada-part` | 扣费前利润 31,500，两地只能用掉部分抵免 | 3,709 |
| `sole-research` | 采用调减额研发抵免 | 15,101 |
| `sole-research-full` | 两地都选全额研发抵免，重新计算费用 | 15,660 |

41 个加州条文版本全文只有一句引用联邦条款的指令。在已登记的税目、税年、适用性、优先法和联邦版本范围内，Lean 验证引用的适用条件、例外和采纳或排除效果。被引条款的实体效果需另核。[证明范围](TaxLaw/ReferenceCertificates.lean) · [全文与证书](Registered.lean)

## 核验范围

本版有 7,960 个合成算例。表中统计已匹配全文、可输入事实核验至少一项局部法律效果的条文版本。同号的不同版本分别计数。

| 法典 | 可核验局部效果 | 有正文的版本 | 覆盖率 |
|---|---:|---:|---:|
| 联邦 | 447 | 1,900 | 23.53% |
| 加州 | 1,116 | 7,384 | 15.11% |
| 合计 | 1,563 | 9,284 | 16.84% |

**整条法律审定数为 0。** 各条适用条件、例外和法律效果的完整性仍须逐项核查。[审定条件](TaxLaw/Whole.lean)

本次核验发现以下待修正项。

- 加州 §24674(a) 折价债券增值项目直接计入当年增值。旧计算函数还会套用联邦 §454(a) 首次选择时的往年补计额。会计方法变更的过渡调整须另行核实。
- 联邦 §527(g) 简报专用基金的 100 美元扣除应为 0。当前政治机构算例以一般政治组织为前提，将简报基金作为一般组织录入时可能少计联邦所得税。
- 联邦 §883(b) 的卫星通信收入要核对美国参加国际组织的依据。加州节能补贴还要核对公用事业资助方与节能措施。
- 部分新增条文的段落索引缺少证明链接。对应的按条查询、定理和具体算例可直接核验。
- 独立制片及影棚项目的部分资格、额度和第 2、3 期影视抵免的结转年限仍需按修订条文重算。
- 合并多笔学生贷款时，529 教育储蓄计划用于还本金的免税收益可能少抵减了本年可扣利息。

Lean 检查的是给定模型和前提下的推导。实际适用的法条版本、外部事实和法律解释仍需逐项核对。

## 来源与许可

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
