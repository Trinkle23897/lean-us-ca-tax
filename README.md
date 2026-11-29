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

## 同一笔费用如何传到两张税表？

以下为 2025 年合成算例，单位为美元。保留两地各自的扣除和最低税计算。

| 名称 | 改变的事实 | 联邦净税 | 加州净税 | 合计 |
|---|---|---:|---:|---:|
| `school-no-distribution` | 用于还本的免税收益为零 | 11,574 | 4,256 | 15,830 |
| `school-principal` | 用于还本的免税收益为 800 | 11,662 | 4,293 | 15,955 |
| `utility-unqualified` | 燃气装置不符合特别认证要求 | 20,693 | 6,041 | 26,734 |
| `utility-qualified` | 符合认证的设备和公营事业融资 | 20,693 | 5,781 | 26,474 |
| `dwelling-89` | 空置 89 天 | 19,198 | 8,064 | 27,262 |
| `dwelling-90` | 空置 90 天 | 19,198 | 8,250 | 27,448 |

**学生贷款**　单身，调整前工资 92,500。第一笔贷款支付 2,100 利息，第二笔用 529 账户的分配偿还本金。先从全年的合格利息中减去还款所含的免税收益，再套用递减及上限。两例分别扣 1,050 和 650。Lean 证明逐年汇总的金额进入两地联算，并核对 IRA 扣除先于学生贷款利息扣除。[IRC §221](https://uscode.house.gov/view.xhtml?req=granuleid%3AUSC-prelim-title26-section221&num=0&edition=prelim) · [RTC §17201.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.7.)

**节能利息**　同一套州内自住房有一笔抵押贷款和一笔独立的无抵押公营事业贷款。后者 2,800 利息符合加州 §17208.1 时，计入州分项扣除，州净税降低 260。设备、用途和独立借款事实均须确认。[FTB Schedule CA (540)](https://www.ftb.ca.gov/forms/2025/2025-540-ca-instructions.html)

**租赁费用**　每个月 1,000。产权信息催报限制覆盖四月至六月。在该组事实下，空置满 90 天，违规住房的费用限制又覆盖六月至八月。六月计一次，须加回的费用由 3,000 增为 5,000。在另一组合计亏损的按活动核算示例 `cited-loss-89` 和 `cited-loss-90` 中，两地净税都是 16,319，州内暂停扣除的被动损失分别为 5,500 和 3,500。[RTC §17274](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17274.) · [RTC §17299.9](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17299.9.)

### 验证范围

`Registered.annualAmountsOnTwoForms` 对所有成功返回的上述联算输入成立。输入中的法定用途、资格和主管机关判断仍须另行确认。`Registered.scopedSectionsChecked` 证明 25 个短条文的完整局部规则在所列事实和外部定义下满足适用、例外和效果要求，并核对其版本号与 41 项直接援引规则互不重复。两组共计 66 个附条件的整条模型。

## 核验范围

本版有 8,253 个合成算例。表中统计已匹配全文、可输入事实核验至少一项局部法律效果的条文版本。同号的不同版本分别计数。

| 法典 | 可核验局部效果 | 有正文的版本 | 覆盖率 |
|---|---:|---:|---:|
| 联邦 | 470 | 1,900 | 24.74% |
| 加州 | 1,210 | 7,384 | 16.39% |
| 合计 | 1,680 | 9,284 | 18.10% |

**整条法律审定数为 0。** 各条适用条件、例外和法律效果的完整性仍须逐项核查。[审定条件](TaxLaw/Whole.lean)

本次核验发现以下待修正项。

- 加州 §24674(a) 折价债券增值项目直接计入当年增值。旧计算函数还会套用联邦 §454(a) 首次选择时的往年补计额。会计方法变更的过渡调整须另行核实。
- 联邦 §527(g) 简报专用基金的 100 美元扣除应为 0。当前政治机构算例以一般政治组织为前提，将简报基金作为一般组织录入时可能少计联邦所得税。
- 联邦 §883(b) 的卫星通信收入要核对美国参加国际组织的依据。加州节能补贴还要核对公用事业资助方与节能措施。
- 部分新增条文的段落索引缺少证明链接。对应的按条查询、定理和具体算例可直接核验。
- 独立制片及影棚项目的部分资格、额度和第 2、3 期影视抵免的结转年限仍需按修订条文重算。

Lean 检查的是给定模型和前提下的推导。实际适用的法条版本、外部事实和法律解释仍需逐项核对。

## 来源与许可

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
