# 用 Lean 联算联邦税和加州税

本项目以 2025 纳税年度为主，包含美国《国内税收法典》（Title 26）与加州《税收法典》（RTC）的条文、计算规则、证明和合成算例。加州普通担保房产税算例采用 2025–26 财年。

项目最初受 Alan Yahya 于 2026 年 11 月 10 日在 Lexifina 发表的《Formalizing the US tax code》启发。我们沿用了对照版本化法条、用 Lean 检验规则、用具体算例寻找分歧的思路，并把它用到联邦与加州税额的联算。[原文](https://lexifina.com/blog/formalizing-the-us-tax-code)

## 当前进度（2026 年 12 月 2 日）

**联邦和加州共用一套 Lean 4 模型，目前正在和五个开源项目交叉验证。** 我们固定各项目的代码版本、税年和事实，比较同一事项的结果。遇到差异，就核对当年有效的法条、施行日期、规章、判决和报税说明。

对照项目包括 [CraneQ](https://github.com/craneq-io/engine)、[us-tax-code-lean](https://github.com/kavanaghpatrick/us-tax-code-lean)、[us-tax-model](https://github.com/emmilco/us-tax-model)、[PolicyEngine US](https://github.com/PolicyEngine/policyengine-us) 和 [RuleSpec US](https://github.com/TheAxiomFoundation/rulespec-us)。

**557 份申报中，16 份联邦总税额不同，均已逐行复算。** 上一次对照修正了学贷利息扣除和可退子女抵免的取整。修正后，可退抵免合计全部一致。剩余 16 份按各自的申报精度核对，双方共 512 个行金额都与按 IRS 表格独立计算的结果相符。14 份相差 1 美元，长者扣除和学贷利息各有一份因跨越查表分界相差 5 和 11 美元。另用 IRS 和 FTB 原表核对了 1,529,670 个税额，均与本项目相符。[16 份逐笔明细](CROSS_VALIDATION.md#totals-16) · [五个项目及复跑方法](CROSS_VALIDATION.md)

**55 个条文版本经 AI 逐条复核，44 个已核清所列前提下的直接效果，11 个仍有待核问题。** 对原有 13 个疑点重新查法条、规章和当年税表后，核清了 §221 的 529 还贷收益范围和加州 §17016 有效周税年的计期。另查出 2025 年 Schedule D 说明把合格小企业股票的 AMT 偏好指向了错误行号。应依 Form 6251 第 2h 行处理。[13 项结论及剩余问题](LAW_CONFLICTS.md#review-13) · [逐条复核清单](SECTION_REVIEWS.md)

**整条法律解释经外部人工审定的有 0 / 9,284 个。** 下表按有正文的条文版本计数。同号的不同版本分别计数。

| 范围 | 已逐段建模 | 有条文复算入口 | 已核对所列范围 | 仍有缺项 | 待补复算入口 | 外部人工审定 |
|---|---:|---:|---:|---:|---:|---:|
| 联邦 Title 26 | 1,900 | 290（15.3%） | 123 | 167 | 1,610 | 0 |
| 加州 RTC | 7,384 | 2,100（28.4%） | 1,866 | 234 | 5,284 | 0 |
| 合计 | 9,284 | 2,390（25.7%） | 1,989 | 401 | 6,894 | 0 |

“已核对所列范围”和“仍有缺项”合计为有复算入口的版本数。按正文位置算，复算规则已写出解释的有 14,433 / 87,647（16.5%），包含标题和表格单元。

## 怎么核实一条法律

在同一模型里，`assess` 按条号列出年度依据、适用条件、例外和待补资料。`calc` 接受具体事实。`witness` 返回计算结果及可重验的 Lean 证明。逐段判断中有 9,166 个版本需要外部确认适用性，部分效果是文字指引。[查询示例](#逐条复核-2025-年的法律解释) · [复验证明](#复验证明)

Lean 可以证明，在写下的条件和允许的输入范围内，程序给出的结果符合所列规则。要判断法律解释是否完整，还要核实年度效力、适用条件、例外和交叉引用。AI 审读与开源项目对照有助于找到反例。外部人工审定逐条登记审读者、日期、所审版本和结论。[核验条件](TaxLaw/StatutoryProof.lean) · [整条审定条件](TaxLaw/SectionReviews.lean)

例如，加州 RTC §41007.4 把转移占有列入“购买”。用**转移占有、没有对价**的事实复算，发现代码多加了对价条件。我们查回条文，删掉了多余条件。实际是否征收电话附加费，还要核对零售、地点和豁免。法源对同一事实给出不同结果时，记录各自的依据和对金额的影响。[法条](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-4.html) · [对应证明](TaxLaw/CheckEmergencyServices.lean#L124) · [冲突笔记](LAW_CONFLICTS.md)

下列编译、测试和内核复验命令在 Linux devbox 的源码根目录运行。

## 先验一个个人所得税证明

用 Lean 4.35.0 和 Lake，在仓库根目录编译申报身份模块及其依赖。只验这个算例可以省去整库编译。[安装 Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0)

```sh
lake build +TaxLaw.StatusAndTaxes
lake env lean --stdin <<'LEAN'
import TaxLaw.StatusAndTaxes
open TaxLaw.IncomeDeductionsLaw
#eval statusSummary 365 6001
#eval statusSummary 365 6000
#check year_and_cost_change_both_returns
#print axioms year_and_cost_change_both_returns
LEAN
```

2024 年丧偶的加州全年居民，2025 年工资 85,000 美元，长期资本利得 155,000 美元。第一个输入是与合格女儿同住的天数，已计入合格的临时离家。第二个输入是本人承担的家庭费用，全年共 12,000 美元。其余条件见合成事实 `familyWithGains`。[家庭事实和两地税额](TaxLaw/StatusAndTaxes.lean) · [IRS 申报身份](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf)

| 同住天数 | 本人承担 | 申报身份 | 净投资所得税（已计入联邦） | 联邦 | 加州 | 合计 |
|---:|---:|---|---:|---:|---:|---:|
| 365 | 6,001 | 合格丧偶者 | 0 | 22,516 | 13,355 | 35,871 |
| 365 | 6,000 | 单身 | 1,520 | 34,725 | 17,600 | 52,325 |
| 364 | 6,001 | 户主 | 1,520 | 31,089 | 15,041 | 46,130 |

## 运行完整计算器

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

## 核验范围

Linux devbox 已复算 22,230 个基础算例、696 个补充算例和 2,390 个条文复核算例。55 条法律解释的复核记录另附模板、结果和证明，部分与前述算例重合。本轮在 devbox 上通过了 `LawAudit`，用 `leanchecker` 复验了涉及的 10 个模块，并核对了 43 项新增定理所依赖的公理。55 个原有模板和 9 个补充模板的计算及证明全部通过，36 组错误输入均被拒绝。最近一次 `leanchecker --fresh LawAudit` 整库复验对应上一版 `b2d86d7`。

| 法典 | 有正文的版本 | 已有逐段证明 | 正文位置 | 默认算例含 `review` 的版本 | 补充算例 |
|---|---:|---:|---:|---:|---:|
| 联邦 | 1,900 | 1,900 | 53,676 | 255 | 539 |
| 加州 | 7,384 | 7,384 | 33,971 | 132 | 157 |
| 合计 | 9,284 | 9,284 | 87,647 | 387 | 696 |

统计口径采用联邦 Title 26 的 119-138 发布版和加州 RTC 的 2025–26 会期快照。同号的不同版本分别计数。另有 262 个联邦条号在所用版本中无正文。针对以往年度的 78 个专项版本，在登记表里以 `earlier` 标记，单独核对。[版本及日期](Required.lean) · [按条号查分支](ClauseChecks.lean)

`BookChecks.usAt` 和 `BookChecks.caAt` 逐项核对清单里的版本、摘要和所用程序。`BookChecks.both` 证明清单内每条都有对应程序，且该程序对任意输入都满足整条和逐段的判断规则。适用依据不明时返回 `review`，确定不适用时返回 `outside`。依据成立时可按位置检查条件未满足、例外生效、产生指定效果的充要条件。[定理和程序清单](BookChecks.lean) · [保证的精确含义](TaxLaw/BookVerification.lean)

```sh
lake build +BookChecks
lake env lean --stdin <<'LEAN'
import BookChecks
#check BookChecks.both
#print TaxLaw.BookVerification.Guarantees
#print axioms BookChecks.both
LEAN
```

Lean 核对登记的规范正文和顺序，证明每段至少有一个判断。对指定规则和任意合乎其输入类型的事实，在同一正文位置、同一判断编号上，程序返回所写的效果，当且仅当其条件成立且例外未触发。定义、标题和表格单元也可能占一个位置。各项法律要件是否齐全、年度效力、交叉引用和事实认定仍需逐条核对。法规、判例和地方条例只在所用专题中涉及。**整条法律审定数为 0。** [逐段证明](TaxLaw/ReadingEveryParagraph.lean) · [整条审定条件](TaxLaw/Whole.lean)

每个版本各跑一份默认输入，一共作出 110,138 项判断。49,907 项条件未满足，2,051 项触发例外，58,180 项给出后续结果，其中 25,181 项返回文字指引（`instruction`），696 项明确返回待核事项（`review`）。文字指引也可能要求补充事实或另查法源。以上数字取决于算例输入。

`LawAudit` 从两部法典的正文清单出发，逐一运行各版本的默认输入，核对待核事项与补充规则是否一一对应。每份 `ReviewChecks.Corresponds` 证明把版本摘要、正文原句、原算例的待核判断与补充输入、完整输出关联起来。补充算例各自列明采用的事实。202 处专门核对联邦法中仅供查阅的转引。10 份补充算例仍显示法源或计算口径的分歧（`conflict`）。更换输入可能触发其他分歧或返回缺项（`missing`）。[原文与补充规则](TaxLaw/ReviewCatalogue.lean) · [逐项证明](ReviewChecks.lean) · [转引的法律效力](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap80-subchapA-sec7806.htm)

1,856 个单段版本复用了已有条文函数。新增的具名输入、条件分解和结果对应关系由通用定理核对。[单段函数与新问法的对应关系](TaxLaw/SingleRuleBinding.lean)

## 逐条复核 2025 年的法律解释

用 `assess KEY` 查任意有正文的条文版本。结果包括年度依据、原文引用、机器审读意见、原算例的试算差异和条文复算规则的核验状态。加州同号多版时须指定完整版本号。单用 `assess` 列出已有条文复算规则的版本。

### 从原文到完整计算结果

按整条查法源的记录可用 `section-reviews` 导出。用 `assess KEY` 查一条时，`sectionReview` 同时给出这次复核用的事实模板、输出、原文摘要和结论。9 条记录另有 `sectionReview.followUp`，可据附列前提补充事实，专门复算争点。[以 REMIC 洗售为例](SECTION_REVIEWS.md#复算一个结论)。已保存的原有输入仍可继续用 `calc` 和 `witness` 复算。

例如，券商将卖出期权平仓后的净处置收入列作负数时，Form 8949 的 (d) 栏须照录。本项目可直接录入负数。10 美元的短期损失和 20 美元长期利得相抵后，净资本利得为 10 美元。[§1211 的判断和证明](SECTION_REVIEWS.md#us-1211) · [规章算例与复算](CROSS_VALIDATION.md#craneq)

```sh
lake build taxlaw
taxlaw=.lake/build/bin/taxlaw
"$taxlaw" section-reviews | jq 'map(select(.directEffectsReviewed)) | length'
"$taxlaw" assess US:1211 | jq -c '.sectionReview.template' > capital.json
"$taxlaw" calc < capital.json
"$taxlaw" witness < capital.json | jq -r .source | lake env lean --trust=0 --stdin
```

外部审定按版本、税年和本次复核的摘要登记。审读者需指明所审代码版本及法律解释的范围，给出日期和可查证的结论。以后改了原文、前提、年度依据或审读意见，摘要随之改变，原记录不能直接用于新结论。[逐条复核与登记条件](TaxLaw/SectionReviews.lean)

### 逐段判断与事实输入

有条文复算入口的 2,390 个版本共有 27,890 个正文位置，其中 14,433 个写有解释。其余 6,894 个版本的 59,757 个位置也有逐段判断和机器审读记录。按版本数计算，短条和有几百段的长条权重相同。

条文复算规则从事实计算结果，逐项列明前提、遗漏、法源和年度依据。Lean 核对版本摘要及每段原文的顺序，证明对任意输入，程序返回一个结果当且仅当它满足写明的法律关系。每段都附有解释且未列遗漏，才登记为 `withinStatedScope`。列有遗漏的标为 `partial`，暂缺条文复算规则的标为 `unresolved`。解释是否充分、所依赖的法律和事实是否成立，仍需独立确认。[逐条规则](TaxLaw/StatutoryCases.lean) · [范围内的证明与登记条件](TaxLaw/StatutoryProof.lean) · [条文和算例核验](StatutoryChecks.lean)

逐段判断需先从外部确认适用性的有 9,166 个版本。其中 1,921 个能在列明的范围内复算，397 个有部分规则，6,848 个待补入口。上述 1,921 个版本中，1,808 个另列有事实前提。原算例返回文字指引的 4,759 个版本中，对应数量为 1,273、280 和 3,206。25,181 项文字指引分布在 23,472 个正文位置，其中 18,070 个位置尚缺可复算的解释，涉及 3,346 个版本。

使用条文复算规则时，从 `statutoryReading.template` 取事实，保留年份、版本及摘要。例中 `US:55` 复算一笔股票出售的联邦常规税、净投资所得税和最低税。可以改查加州非居民税额 `CA:17041` 或两地分项扣除 `CA:17077`。

```sh
lake build taxlaw
taxlaw=.lake/build/bin/taxlaw
"$taxlaw" assess US:55 | python3 -c 'import json,sys; print(json.dumps(json.load(sys.stdin)["statutoryReading"]["template"]))' > facts.json
"$taxlaw" calc < facts.json
"$taxlaw" witness < facts.json | jq -r .source | lake env lean --stdin
```

`StatutoryChecks.every_version` 证明复核记录与两地有正文版本的清单一致。`LawAudit` 逐条核验逐段判断是否需外部确认、原算例中文字指引与待核判断的位置。对 33,336 处带条号的引用和 28,277 处按款项等编号的引用，程序复核所在原句及偏移。位置和判断编号从 0 起算。[法源对照记录](TaxLaw/StatutorySources.lean) · [定位与校验](TaxLaw/StatutoryBasis.lean)

136 处带条号的范围引用按法典、法规或颁布法列出中间目标，共 1,142 项。`otherCode` 记录 1,935 个不同目标的查证方法和结果，包括已废止、仅核到法规标题等情况。

对 449 个条文版本中的 1,064 个编号目标单独回查。其中 192 处以 “such Act” 等写法省去法名。这些引用已逐项补上所指法律和出处。2 处已改号，1 处已废止，另有 189 处确定了法源。部分历史条文仍需核实原文和对本次交易的效力。

对先前查无条号、正文或款项等 856 个目标，连同同句中 16 个误归本法典的目标，逐处回查旧法、颁布法和其他法典。涉及 401 个版本、872 处。573 处指向旧法，241 处属于其他法源，26 处发生移位，18 处已找到对应条款。加州 §421 的“150”是土地面积，单位为英亩。另在 589 个联邦版本中附上法典编纂机关的 756 项注记。

余下 13 处疑似错引，分布在 12 个版本。每处都保留印本条号、备选依据和影响判断。涉及联邦 §§857、6724，以及加州 §§422.7、6902.8、6902.10、17307、19141、19192、23704.6、24357.7、24416.22、45652。加州 §45652 有两处。12 个版本均标为部分覆盖。

- **年金换约的申报人罚款。** §6724(g)(2) 指向 §72(q)(3)(C)，修法实际增设的是 (B)，第 (g)(3) 项也指向 (B)(iii)。IRS 允许符合条件的非合格年金换约合并计算后续付款。领款人的等额支付能否延续，与申报人能否免责是两个问题。算例先假定已发生应罚 340 美元的申报违规。按印本且未获免责时保留 340 美元。按 (B) 理解且满足本款条件时，罚额为零。若正确申报，或符合 §6724(a) 关于合理原因且无故意疏忽的免责条件，罚额为零。[联邦 §6724](https://uscode.house.gov/us/usc/t26/s6724/) · [国会税务联合委员会说明](https://www.govinfo.gov/content/pkg/CPRT-117JPRT53965/pdf/CPRT-117JPRT53965.pdf#page=462) · [IRS 年金指引](https://www.irs.gov/pub/irs-prior/p575--2025.pdf#page=31) · [免责法规](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6724-1.pdf#page=3)
- **房地产投资信托的租金特别税。** 法典编者在 §857 脚注 2 推定，§856(d)(8)(F) 应为 (d)(9)(F)。以 §52 判断客户关联关系时，本例若适用可比服务豁免，§857(b)(7) 特别税从 900 美元降到 650 美元。另一项租金豁免成立时，剩余特别税为 100 美元。获豁免部分仍可能按 §482 调整所得。[§857 脚注 2](https://uscode.house.gov/us/usc/t26/s857/) · [IRS 裁定 2002-38](https://www.irs.gov/pub/irs-drop/rr-02-38.pdf#page=4)
- **加州两项亏损规则适用的年份互不重叠。** §24416.22 写的是 §22416.7。即使按 §24416.7 理解，后者的特殊农损只涉及 2001、2002 年开始的税年。前者的 20 年结转期从 2008 年开始的税年才适用。[§24416.22](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.22.) · [§24416.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.7.)

用 `assess KEY` 查 `sourceReview.citations` 中的 `identification` 和 `statutoryReading.paragraphs` 中同一段的解释。`LawAudit` 检查每处疑似错引都附有条文复算解释。要复算上面的年金罚款，运行下列命令。[两种罚款结果](TaxLaw/CheckFederalDisputes.lean) · [农损期间证明](TaxLaw/CheckFederalCaliforniaLoss.lean)

```sh
lake build +TaxLaw.CheckFederalDisputes
lake env lean --stdin <<'LEAN'
import TaxLaw.CheckFederalDisputes
open TaxLaw.CheckFederalDisputes.Information
#eval assess exchanged
#print axioms combined_payments
LEAN
```

28,277 处相对引用中，27,123 处在本库为每个所引编号找到一个候选段落范围。其中 158 处按原文顺序展开了范围内的各项。其余 1,154 处逐项注明去向或待核原因，涉及 626 个条文版本。979 处需要另查被引版本、别部法律或并引的多条，175 处需要结合原句、旧编号或其他上下文。法典里出现同号条款，程序会保留原文，并说明选用哪一处的依据。

其中 629 处指向其他加州法典或州宪法的 157 条。对照州议会 2023–24、2025–26 两个会期的 186 份正文，607 处在所列每个版本都找到各编号的候选范围，5 处只在部分版本中找到，17 处均缺相应编号。Lean 核对被引版号、正文摘要和段落的起止位置。打开该条的 `sourceReview.relativeCitations` 可以查看逐项依据。适用哪版法律，还要看生效日期和事实发生日期。[加州法典和宪法](https://leginfo.legislature.ca.gov/faces/codes.xhtml)

- **加州 §17041 的税档与非居民所得。** (h) 调整税档，(i)(1) 定义非居民和部分年度居民的加州应税所得。原定位把开头的 (i) 读成上款中的罗马数字。已分别检查指向这两款的 57 处引用。[颁布法第 10 页](https://www.leginfo.ca.gov/pub/09-10/bill/sen/sb_0401-0450/sb_401_bill_20100412_chaptered.pdf#page=10)
- **联邦 §1202 的股票收益与资产门槛。** 法典保留两个 (b)(4)。第 25、26、34 段指向第一个，即每发行人的收益限额。该项改法适用于 2025-07-04 后开始的税年。2025 历年夫妻分报，固定额起点为 500 万美元，仍要计入先前用量，并与十倍税基比较。公司总资产门槛上调至 7,500 万美元则以 2025-07-04 后发行股票为界。[2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partI-sec1202.htm) · [修法 §70431](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm)
- **亏损结转和账户税基。** 加州 §§17276.1(c)、24416.1(d) 对特定已选择结转的纳税人援引 1997-01-01 前的资格定义。§17507 对指定历史期间的账户或年金计入未获准扣除的供款。已更正这几处的历史版本和金额口径说明。[加州 §17276.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17276.1.) · [§24416.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.1.) · [§17507](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17507.)

例如加州 §17053.98.1(l)(2)(G) 按数字 (1) 至 (6) 引用同段的六项绩效指标，印本却用字母编号。记录保留这个分歧。其他疑似款项错引也单独说明，与按条号回查的 13 处分别计数。[加州原文](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.1.)

在 1,989 个核验了所列范围的版本中，379 个有被引条文换版提示（`versionCheck`），130 个有相对引用需要结合上下文或被引条文再定位，去重后共 422 个。引用其他法条时仍须核实适用版本。按条号回查的 13 处疑似错引涉及 12 个版本，都已在复算记录中注明缺项。

第 119 届国会立法对照表涉及 185 个联邦版本，加州颁布法对照涉及 481 个版本。对照记录也包括注记、拨款和编排调整。`LawAudit` 逐项核对这 666 个版本都有条文复算规则。其中 332 个已核验所列范围，334 个列明缺项。

- 加州租房抵免。`CA:17053.5` 采用 2025 年 Form 540 表册的合报门槛，FTB 的抵免简介低 1 美元。合报且满足其他条件、剩余税额足够时，调整后总收入 107,988 美元可抵 120 美元，107,989 美元超限。[2025 年 Form 540](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html) · [FTB 抵免简介](https://www.ftb.ca.gov/file/personal/credits/nonrefundable-renters-credit.html)
- S 公司内含收益税。`CA:23809` 算例中，一家非金融 C 公司于 2019 年 1 月 1 日转为 S 公司，2025 年 2 月 1 日出售资产。2 万美元内含收益已过联邦五年认列期，还在加州十年期内。该笔收益的公司层面内含收益税分别为 0 和 1,768 美元。[联邦申报说明](https://www.irs.gov/instructions/i1120ssd) · [加州 2025 年 Form 100S](https://www.ftb.ca.gov/forms/2025/2025-100s-booklet.html)

加州议会列示生效日晚于 2025 年的 193 个版本已与 44 部颁布法逐段比对，并分别记录对 2025 年事项的影响。91 个已核验所列范围，102 个仍有缺项。运行 `assess KEY` 时，先读 `sourceReview.comparison.dateReading` 和 `statutoryReading.yearBasis`。原算例按所给版本的文字与假设演算，可能包含以后年度才适用的规定。

例如，`CA:17138.8` 和 `CA:24308.10` 的条文复算规则按 SB 946 核对收款人、项目和住宅减灾费用。示例款项为 2,500 美元，按 FTB 对 2025 年的解释可排除 0 美元，按 SB 195 扩大后的定义可排除 2,500 美元。`differentYears` 同时列出两项结果。若改为此前已适用的政府法 §8654.2 项目并满足费用条件，两种口径均排除 2,500 美元。[Lean 规则](TaxLaw/CheckWildfire.lean) · [2025 年申报说明](https://www.ftb.ca.gov/forms/2025/2025-4197-instructions.pdf) · [FTB 对修法适用时间的分析，第 2 页](https://www.ftb.ca.gov/tax-pros/law/legislation/2025-2026/SB195-082826.pdf#page=2)

联邦有 1,878 条与 2024 年官方法典逐段按出现顺序对照，22 条为新增条文。对直接改动，`comparison` 列明修法条款及其生效规则，也标出 119-138 发布版之后的变化。加州有 6,903 个版本与上一会期的版本及完整段落序列相同，其余 481 个版本核对通过的法案文本。正文相同仍可能因适用日期、其他条文或外部条件而产生不同结果。[联邦历史正文](https://www.govinfo.gov/app/details/USCODE-2024-title26) · [第 119 届国会第一会期](https://uscode.house.gov/classification/tbl119cd_1st.html) · [第二会期](https://uscode.house.gov/classification/tbl119cd_2nd.html) · [加州议会](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC)

联邦还逐条比对了 119-73 与 119-138 两个发布版的条款层级、编号、状态和文字。119-73 截至 2026-01-23，已收录 2025 年末的修法。主快照的 1,900 个正文版本中，1,879 个一致，11 个有编注、标点等变化，8 个经修法改写，2 个后加。前后都收录的条文中，另有 14 个版本的生效或未来调整注记变化，其中 3 个的正文也变了。[119-73 下载页](https://uscode.house.gov/download/releasepoints/us/pl/119/73/usc-rp@119-73.htm) · [第 119 届国会第二会期对照表](https://uscode.house.gov/classification/tbl119cd_2nd.html)

改写的 8 条是 §§62、63、165、4980D、9503、9504、9508、9831。后加的两条是 §§139M、9826。这 10 条均已有条文复算规则。灾害损失修法追溯适用于 2025 年。§139M 适用于 2025 年后开始的税年，2025 年山火救济款另依 P.L. 118-148 §3 处理。主快照之后，§7803 关于纳税人权益保护办公室权限的修法也有追溯效力。[灾害损失及山火救济修法](https://www.govinfo.gov/content/pkg/PLAW-119publ108/html/PLAW-119publ108.htm) · [山火救济的旧法](https://www.govinfo.gov/content/pkg/PLAW-118publ148/html/PLAW-118publ148.htm) · [§7803 修法](https://www.govinfo.gov/content/pkg/PLAW-119publ139/html/PLAW-119publ139.htm)

例如，`assess US:68` 列出原算例实际计算的年份 2026，以及适用于 2025 年的旧法。`assess CA:17077` 按加州指定日期核对旧版 §68，并处理州法修改。两地使用同一组夫妻合报事实，联邦分项扣除额为 42,000 美元，加州按适用门槛和受保护项目计算后扣减 6,000 美元，余 19,000 美元。[计算和证明](TaxLaw/CheckItemization.lean) · [联邦修法 §70111](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [加州工作表](https://www.ftb.ca.gov/forms/2025/2025-540-ca-instructions.html)

### 普通所得税表和抵免表

**应税所得恰为 100,000 美元时，联邦改用计算工作表，加州仍查税额表。** 重新读取 2025 年官方原表，联邦 2,062 行、加州 1,001 行逐格一致。联邦高收入工作表列出 20 个区间，合报和合格丧偶者共用一栏。将公布的区间、税率和减数直接从 PDF 读入，生成 25 个命题，分别在 macOS 和 Linux 验证 5 种申报身份在各档内任意整美元应税所得的税额。加州 3 组高收入税率表共 27 档也与公开数值相同。查表资格、优惠税率、抵免和附加税按各自条文处理。[IRS 1040 税额表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=68) · [联邦高收入工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=80) · [FTB 540 税额表](https://www.ftb.ca.gov/forms/2025/2025-540-taxtable.pdf) · [加州税率表](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)

另核对联邦劳动所得抵免表的 1,382 个区间、8 列金额及 8 项表注，加州劳动所得抵免表的 658 行，以及 IRS 州和地方销售税可选表的 5,700 个金额。[IRS Pub. 596](https://www.irs.gov/pub/irs-prior/p596--2025.pdf#page=29) · [FTB 3514](https://www.ftb.ca.gov/forms/2025/2025-3514-booklet.html) · [IRS Schedule A](https://www.irs.gov/pub/irs-prior/i1040sca--2025.pdf#page=13)

联邦的 `tcw_eq_schedule` 证明工作表金额等于各档税额之和，精确到美分。`TaxLaw.Printed.paired` 把两地税额表与联算结果联系起来。[联邦工作表与分档公式](vendor/TaxCode/Individual/C/Schedule.lean) · [加州税表](California/FTB.lean) · [联算证明](TaxLaw/TableReading.lean)

### 按 2025 年税表核对金额

19 个条文版本的 `statutoryReading.worksheet` 列出金额核对结果和 Lean 命题。它们涵盖境外劳动收入、州居民身份与所得来源、两地的分项扣除、学生贷款利息、老年人扣除、小费、加班费、租房抵免和 S 公司内含收益税。以下金额来自合成算例。

- **加州居民的 HSA 医疗支出。** 州扣除额可以计入合格的州医疗费增额。计算高收入扣除削减和 AMT 调整时，两张工作表第 2 行都使用联邦 Schedule A 的医疗费。55 岁单身居民的工资为 400,000 美元，已付州和地方税 32,000，其中房产税 2,000，合格 HSA 医疗支出为 55,000。修正前多保护了 25,000 美元的医疗费。修正后州分项扣除从 25,400 降至 18,132，州净税从 31,308 升至 32,056，增加 748 美元。联邦净税为 100,147，两地实际 AMT 均为零。[FTB 分项扣除工作表](https://www.ftb.ca.gov/forms/2025/2025-540-ca-instructions.html) · [Schedule P 第 2 行](https://www.ftb.ca.gov/forms/2025/2025-540-p.pdf#page=1) · [证明](TaxLaw/CheckWorksheetItemizers.lean)
- **S 公司收益结转。** 对适用财政部条例的资产组，只有实际认列额达到应税所得上限，才列出因该上限而结转的超额。净内含收益 20,000 美元、应税所得上限 10,000 美元、未认列余额 5,000 美元时，加州一般公司税为 442 美元，结转由 10,000 修正为零。余额与上限同为 10,000 时，结转为 10,000。次年使用仍须核对剩余额度。分期收款、过渡期选举与多组分摊列为缺项。[财政部条例第 (c) 款](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1374-2.html) · [FTB 征管手册第 5 章](https://www.ftb.ca.gov/tax-pros/procedures/s-corp-handbook/s-corp-chapter-5.pdf#page=27) · [证明](TaxLaw/CheckWorksheetFirm.lean)
- **联邦学生贷款利息。** 一名单身雇员有 86,000 美元工资、2,500 美元合格利息，先扣 2,400 美元传统 IRA 缴款后，利息可全额扣除。取消同一笔 IRA 缴款，利息扣除为 2,333。条文复算规则逐笔核对原贷款用途、日期和重融资，证明在指定取整方式下，递减公式与按剩余比例算出的扣除额一致。[Schedule 1 第 21 行](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=99) · [IRS 学生贷款说明](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=30) · [证明](TaxLaw/CheckWorksheetEducation.lean)
- **境外收入加回。** 2025 年 IRS 申报表取 Form 2555 第 45 行和第 50 行之和。按这一口径，第一对夫妻的老年人扣除为 6,000 美元，另一合报算例的小费扣除 25,000 美元，加班扣除 15,000 美元。单身算例的州和地方税扣除上限为 28,000 美元。程序另按第 43 行毛额作字面推算，以上各项依次为 5,880、24,900、14,900、25,000 美元。第 44 和第 50 行相等时，两种加回额相同。[Form 2555](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3) · [Schedule 1-A](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf) · [Schedule A](https://www.irs.gov/pub/irs-prior/i1040sca--2025.pdf#page=7) · [证明](TaxLaw/CheckWorksheetSchedule1A.lean)
- **加州租房抵免。** 对一位可被他人申报为受扶养人、但实际无人申报的单身租户，按条文与申报表问法分别得 60 美元和零。只在加州居住部分年度的另一位单身租户，按 9 个居住整月或其中 6 个付租整月计算，抵免分别为 45 和 30 美元。[加州 §17053.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.5.) · [FTB 540NR 表册](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html) · [证明](TaxLaw/CheckWorksheetFirm.lean)
- **境外住房费。** 2024 年递延扣除 5,000 美元。2025 年单身受雇者收入 160,000 美元，无当年可扣住房额。按 §911 及条例使用上年余额，普通税为 2,220 美元。若因 Form 2555 第 33 行为零而跳过第 IX 部分，普通税为 3,420 美元。两项结果均采用 IRS 税率叠加工作表。计算合并两地住房限额时，先相加美分，在填第 29b 行时取整。[联邦 §911](https://uscode.house.gov/us/usc/t26/s911/) · [Form 2555](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3) · [住房费、结转和两地联算](TaxLaw/CheckForeignResidence.lean)
- **跨州机组人员。** 全年工资 100,000 美元，全年排班 1,000 小时。合成案例中，在加州排班 501 小时、实际 495 小时，按 FTB 技术手册和 1031 号刊物的两种分子算，分配给加州的收入分别是 50,100 和 49,500 美元。另一种逐字解释会影响非居住州能否征税，程序列出相应的零分配结果。[联邦航空法 §40116(f)](https://uscode.house.gov/us/usc/t49/s40116/) · [FTB 技术手册第 25 页](https://www.ftb.ca.gov/tax-pros/procedures/residency-and-sourcing-technical-manual-disclosure.pdf#page=25) · [加州所得分配及身份](TaxLaw/CheckCaliforniaSource.lean)

```sh
.lake/build/bin/taxlaw assess US:221 | jq '.statutoryReading.worksheet'
.lake/build/bin/taxlaw assess US:1374 | jq '.statutoryReading | {template, result, omissions}'
.lake/build/bin/taxlaw assess US:911 | jq '.statutoryReading | {yearBasis, omissions, result}'
.lake/build/bin/taxlaw assess CA:17951 | jq '.statutoryReading.worksheet'
```

可以单独编译两个模块，复算州税差额并查看结转额在三种余额下的证明。

```sh
lake build +TaxLaw.CheckWorksheetItemizers +TaxLaw.CheckStateEnterprise
lake env lean --stdin <<'LEAN'
import TaxLaw.CheckWorksheetItemizers
import TaxLaw.CheckStateEnterprise
open TaxLaw
#eval CheckWorksheetItemizers.hsaLines.toOption.map (·.2.2.2)
#print axioms CheckWorksheetItemizers.hsa_worksheet
#check CheckStateEnterprise.carry_requires_binding_income_limit
#print axioms CheckStateEnterprise.carry_requires_binding_income_limit
LEAN
```

### 核对申报口径与计算金额

下面 8 项命题在 macOS 和 Linux 单独复验。核验对象是所列事实或证明中指定的全部输入，单列在 `LawAudit` 登记数之外。[Lean 源码](IncomeAmounts.lean)

```sh
lake build +TaxLaw.CheckFederalStockExclusion +TaxLaw.CheckStateIncome \
  +TaxLaw.CheckWorksheetEducation +TaxLaw.CheckWorksheetSchedule1A \
  +TaxLaw.LegacyPlanBasis +TaxLaw.CheckFederalCaliforniaSavings \
  +TaxLaw.CheckLosses +TaxLaw.CheckFederalStandard
lake env lean IncomeAmounts.lean
```

#### 境外收入按 Form 2555 第 45、50 行加回

沿用 IRS 的境外自雇例，收入 150,000 美元，费用 50,000 美元，可扣的一半自雇税为 7,065 美元。补设夫妻合报，双方均符合老年人扣除条件，境外合格天数 365 天，住房费用 25,800 美元，另有境内应税利息 92,065 美元。Form 2555 第 43、44、45、50 行依次为 130,000、49,456、80,544、5,000 美元。[IRS 自雇算例](https://www.irs.gov/individuals/international-taxpayers/figuring-the-foreign-earned-income-exclusion) · [Form 2555](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3)

两人支付合格学贷利息 2,500 美元。按工作表，用于计算学贷扣除递减额的收入（MAGI）为 185,000 美元，可扣 1,250 美元。如果漏加住房扣除，会算出 1,667 美元。改加第 43 行会算出零。固定学贷扣除 1,250 美元后，按申报表两人合计可扣的老年人扣除额为 7,950 美元，按毛额推算则为 2,615.28 美元。复算 §221时，若已在输入所得中撤回这两项境外调整，直接使用该数额。[IRS 学贷工作表](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=35)

#### 夫妻分报与合报的每发行人限额

这批合格小企业股票于 2015-12-01 发行，适用 100% 排除比例。2025-11-01 出售，净对价 1,270 万美元，税基 10 万美元。以前年度合报的用量须在夫妻之间平分。本例按申报身份分别设定，分报人本人以前已用 60 万美元，合报情形下两人以前合计已用 60 万美元。夫妻分报可排除 440 万美元，合报可排除 940 万美元，两者都高于十倍税基。[联邦 §1202(b)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partI-sec1202.htm)

另设一家新公司，发行后的总资产为 50,000,000.01 美元。2025-07-04 发行超限，07-05 发行则低于新门槛 7,500 万美元。发行人向纳税人及其关联方回购，查发行前两年起的四年。大额回购另查发行前一年起的两年。两段期间到 2025 年底都还没结束。[修法 §70431](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [回购规则](https://www.ecfr.gov/current/title-26/section-1.1202-2)

#### 部分年度居民的亏损与有效税率

夫妻合报，假设全年都是居民时，应税所得为 125,000 美元，普通税额 4,768 美元。按 540NR 取四位小数，有效税率为 0.0381。以前年度可结转亏损为 12,000 美元，其中居民期间 2,000 美元、非居民期间加州来源 3,000 美元。计入这 5,000 美元后，加州应税所得为 62,500 美元，抵免前普通税为 2,381 美元。若保持全年所得和扣除总额相同，改为没有可结转亏损，加州应税所得为 66,667 美元，抵免前普通税为 2,540 美元。[540NR 第 32–38 行](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html)

#### 1982 至 1986 年的州 IRA 税基

同一人有多个传统 IRA，要合并各账户填写工作表 I。夫妻或注册伴侣各填一表。§17507(b) 计入 1982 至 1986 年开始的税年依旧 §17272(a)、(e) 或 (g) 未获准扣除的供款。先取联邦应税分配额，州额外税基只计尚未收回的部分。Lean 证明，给定一致的应税分配额和剩余州税基，按历史批次计算与按 §17085(b) 计算都取两者较小值作州减项。[加州 §17507](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17507.) · [FTB 合并账户说明](https://www.ftb.ca.gov/forms/2025/2025-1005-publication.pdf#page=7)

FTB 两个示例的联邦应税分配额都是 800 美元。例一剩余州税基 300 美元，加州计税 500 美元，用尽税基。例二剩余州税基 6,000 美元，加州计税为零，还可结转 5,200 美元。[FTB Pub. 1005 工作表 I](https://www.ftb.ca.gov/forms/2025/2025-1005-publication.pdf#page=8)

#### 追溯修法后的 2025 年灾害损失

2026 年通过的 P.L. 119-108 §2 追溯适用于 2024-12-31 后开始的税年。设总统依 Stafford Act §401 宣告某地发生重大灾害，FEMA 确定灾害发生期从 2025-11-01 开始。合报夫妻在该地的两项资产于 11 月 2 日因这场灾害受损。联邦净损失 73,000 美元，减去一次 500 美元后，采用标准扣除仍可另扣 72,500 美元。[联邦修法 §2](https://www.govinfo.gov/content/pkg/PLAW-119publ108/html/PLAW-119publ108.htm)

按该例不同的州税基，加州净损失为 61,000 美元。采用分项扣除时，减去一次 100 美元及 199,000 美元联邦调整后总收入的 10%，可列 41,000 美元。本例没有个人财产灾损收益，也未选择计入上一年。[加州 Schedule CA](https://www.ftb.ca.gov/forms/2025/2025-540-ca-instructions.html) · [FTB Pub. 1034](https://www.ftb.ca.gov/forms/misc/1034.pdf#page=4)

### 申报、公司亏损、房产税和处罚的专题证明

法条与税表在同一事实下给出不同结果时，可按条号查两项结果和执行依据。[法源冲突记录](LAW_CONFLICTS.md)

完成整库编译后，在 Linux devbox 的项目目录检查全部 8 份工作表。它们的 374 项证明单独计数。以下命令逐篇编译，随后在空环境中重新检查。运行时输出文件只写入 devbox 的临时目录。

```sh
(
  set -e
  proofs=$(mktemp -d)
  trap 'rm -rf "$proofs"' EXIT
  export LEAN_PATH="$proofs:$PWD/.lake/build/lib/lean"
  for module in CaliforniaAmounts IncomeAmounts CaliforniaFiling HistoricalBasis \
                FilingAmounts CorporationAmounts CaliforniaPenalties LawConflictExamples
  do
    lake env lean --trust=0 -DElab.async=false -o "$proofs/$module.olean" "$module.lean"
    printf 'import %s\n' "$module" >> "$proofs/SupplementAudit.lean"
  done
  lake env lean --root="$proofs" --trust=0 -o "$proofs/SupplementAudit.olean" "$proofs/SupplementAudit.lean"
  lake env leanchecker --fresh SupplementAudit
)
```

`CaliforniaPenalties` 对 28 个加州单段罚条逐一核对全文，证明在已认定责任原因、税款归属、期间和适用条件的前提下，两种算法对所有输入给出相同判断。过失或欺诈只涉及部分欠税时，要分清用来触发处罚的部分和计罚基数。销售税部门的并罚和宽免政策须按税种核实。[罚款证明](CaliforniaPenalties.lean)

| 算例 | 定理 |
|---|---|
| 工资恰好达到门槛，全年单身且失明的人要申报吗 | [closed_conflict_range](FilingAmounts.lean) |
| 母亲只有 1,351 美元应税利息时，谁需要申报 | [dependent_interest](FilingAmounts.lean) |
| 先分报再合报，核税期限从哪天算 | [manual_four_and_five](FilingAmounts.lean) |
| 改合报时，税表和退款请求各用哪一天 | [holiday_recovery](FilingAmounts.lean) |
| 两笔转存税额相同，为什么一笔仍要报 Form 8889 | [trustee_or_indirect](FilingAmounts.lean) |
| 同一笔 800 美元 HSA 提款，两地净税差 167 美元 | [medical_expense_state_credit](FilingAmounts.lean) |
| 雇主次年付款，怎样对应本年 W-2 和 Form 8889 | [cross_year_hsa_tax](FilingAmounts.lean) |
| 加州所得多 1 美元，公司的亏损抵扣和两地税额怎样变 | [ordinary_and_disaster](CorporationAmounts.lean) |
| 暂停抵扣时哪一年的亏损余额可延期 | [one_dollar_extends_balance](CorporationAmounts.lean) |
| 公司当年可扣的州税、估税与两地应补退额 | [separate_balances](CorporationAmounts.lean) |
| 转出 50.01% 的表决权，哪些房产重估、由谁申报 | [voting_share_boundary](CorporationAmounts.lean) |
| 七月转让后，全年税额、当年补征和迟报罚金各是多少 | [supplement_for_equity](CorporationAmounts.lean) |
| BOE-100-B 的 90 日期限和两种罚金减免 | [entity_abatement](CorporationAmounts.lean) |
| 年中跌价，但没有重估，按哪天的税册计迟报罚金 | [july_decline](CorporationAmounts.lean) |
| 少报 8,900 美元销售税，过错只涉及一美分时怎样计罚 | [one_cent_on_a_return](CaliforniaPenalties.lean) |
| 漏报、欺诈和无牌经营发生在同一期间时 | [manual_8900](CaliforniaPenalties.lean) |
| 保险税漏报与已申报的缺额，过失罚能否叠加 | [insurance_causal_boundaries](CaliforniaPenalties.lean) |
| 旧亏损已经抵过一年，第二次回抵的 unused 填多少 | [carryback_pool_for_2012](LawConflictExamples.lean) |

### 加州申报义务、退休账户和历史税基

在 Linux 上对照 2025 年 FTB 工作表、法律和旧法档案，单独核验居民身份及 IRA 的 10 个命题，以及历史税基的 31 个命题。计算使用合成事实。各项命题可在完成相应模块编译后直接核验。[居民、非居民和 IRA](CaliforniaFiling.lean) · [历史税基](HistoricalBasis.lean)

```sh
lake build +TaxLaw.ResidentDates +TaxLaw.CaliforniaIncomeThresholds \
  +TaxLaw.LegacyPlanBasis +TaxLaw.PredecessorActs +TaxLaw.StatutoryCheck
lake env lean --trust=0 -DElab.async=false CaliforniaFiling.lean
lake env lean --trust=0 -DElab.async=false HistoricalBasis.lean
```

#### 加州非居民有 1 美元州内工资时是否须申报

2025 年，假设 40 岁单身、无受抚养人、本人也不能被他人申报为受抚养人。只收到普通工资和直接持有普通股的正收益，无特别申报事由。非居民只要有加州来源收入，全球总收入超过 22,941 美元或全球调整后总收入超过 18,353 美元，就触发普通申报义务。这里没有亏损和调整项，两项全球收入相等。[FTB Pub. 1031 第 3 页](https://www.ftb.ca.gov/forms/2025/2025-1031-publication.pdf#page=3) · [540NR 申报门槛](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html) · [加州 §18501](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18501.)

就这些证券而言，如果投资人只通过本州经纪商、交易商或投资顾问与加州发生联系，§17955 可排除这笔非居民利得。投资与本人或其持有权益的州内独立业务有关联，或购买动用了本人持有权益的州内企业的营运资金时，还须判断 §17952 的营业所在地或经常、系统、持续交易构成营业并从中获利的条件。[加州 §17955](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17955.) · [加州 §17952](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17952.)

工资 100,000 美元，长期股票利得 200,000 美元，证券只有经纪商与加州有关。假定符合外派安全港。全部工资均来自州外时，未触发上述申报义务。若其中 1 美元是补发的加州劳务报酬，须报 540NR。两种情形的联邦税都是 47,255 美元，加州税都是零。[加州 §17951](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17951.)

#### 股票利得多 1 美元，外派安全港和两地税额怎样变

假设一名以加州为住所的单身居民，2024-07-04 至 2025-12-31 依同一雇佣合同在州外工作，含首尾 546 天。2025 年回州 45 天，其他时间均在州外。避税并非外派主要目的。2024 和 2025 年本人从无形财产取得的收入均不超过 200,000 美元时，符合本例的安全港。任一年度超额，就需要另按全部事实判断离州是否临时。[加州 §17014](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17014.) · [FTB Pub. 1031 第 4 页](https://www.ftb.ca.gov/forms/2025/2025-1031-publication.pdf#page=4)

2024 年没有无形财产收入。2025 年工资 100,000 美元全部来自州外，另有长期股票利得 200,001 美元，仅通过加州经纪商持有。普通居住事实不明，程序返回待核。若事实足以认定全年为非居民，加州税为零。若属于临时离州、仍为全年居民，加州税为 23,775 美元。两种情形的联邦税均为 47,255 美元。

本例的可列项支出低于标准扣除，未计其他抵免。联邦普通所得税 13,455 美元，长期利得税 30,000 美元，净投资所得税 3,800 美元。州居民应税所得为 294,295 美元，按税率表得 23,808 美元，减去按收入递减后剩余的个人抵免 33 美元。[1040 税额表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=78) · [利得工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=38) · [Form 8960](https://www.irs.gov/pub/irs-prior/f8960--2025.pdf#page=1) · [540 第 32 行和税率表 X](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)

#### 传统 IRA 的税基能否跨账户使用

FTB 工作表 I 按持有人合并传统 IRA。每人填自己的应税分配、早年额外州税基和历年已收回金额。若 1986 年后两地供款处理不同，还须另用 Form 8606 算州的应税额，并核对 Schedule CA 第 4b 行。这里假定两地对这些后期供款的处理相同。[FTB Pub. 1005 第 7 页](https://www.ftb.ca.gov/forms/2025/2025-1005-publication.pdf#page=7) · [工作表 I](https://www.ftb.ca.gov/forms/2025/2025-1005-publication.pdf#page=14) · [IRC §408](https://uscode.house.gov/us/usc/t26/s408/)

账户 A 剩余早年州税基 1,000 美元，今年未分配。账户 B 没有额外州税基，联邦应税分配 800 美元。同一人持有 A 和 B 时，加州可减 800 美元，余额 200 美元。若 B 归配偶持有，配偶的 800 美元仍全额计税，A 的 1,000 美元留待以后使用。

#### 1954 年旧法的 11 个条号和双方税基

加州众议院法令档案补齐了 §18039(b) 的 7 个旧条号、§24962(c) 的 3 个旧条号和 (d) 的认股权规定。主程序最初把前 10 项记作旧条原文待核。此处逐项补上议会原卷。2025 年实际处分还须核对适用的历史年份及取得后的税基调整。[加州 §18039](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18039.) · [加州 §24962](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24962.)

1952 年有两个 §17788。1953 年换房条改号为 §17789，重组分股条保留 §17788。§24962(c) 写作 §25071(d)、(e)、(f)，在旧法原卷中找到的对应文字分别在独立条号 §25071d、§25071e、§25071f 下。程序将按此对应关系得出的公司税基记为有条件的结果。[1953 ch.135 §4](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1953/53Vol1_Chapters.pdf#page=290) · [1957 ch.544 §11](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1957/57Vol1_57Chapters.pdf#page=1062) · [1951 ch.73 §§13–14](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=205)

例中股东 1954-07-01 以税基 10,000 美元的无负债土地换取价值 14,000 美元的新股和 2,000 美元现金，随即拥有公司全部股份。股东确认 2,000 美元收益，新股税基 10,000 美元。按上述旧条号解释，公司取得土地的税基为 12,000 美元。[1945 ch.645 §§54–55](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1945/45Vol1_Chapters.pdf#page=967) · [旧 §17747](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1945/45Vol1_Chapters.pdf#page=970)

<details>
<summary>旧条号、生效年份和议会原卷页码</summary>

个人所得税的旧法指 1943 ch.659 编入及 1955 年 1 月 1 日以前通过的修订。1955 年改制从该日起开始的税年适用。原 §18111(c) 保留七项，1983 年重编为 §18039(b)，2003 年再修。须为 1913 年 2 月 28 日后取得、确由该旧法规定税基的财产。§18039(a) 排除 IRC §1052(c)。[1955 ch.939 §§1–2，印页 1655、1657–1658](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1230)，[§18111(c)，1798](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1371)，[§46，1826](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1399)，[1983 ch.488 §§62–63，1926、1928–1929](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1983/83Vol2.pdf#page=322)，[2003 ch.185 §21，1734](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/2003/2003_Statutes_1668_Vol_2.pdf#page=30)。

公司税的旧法指 1949 ch.557 编入及 1954 年 12 月 31 日以前通过的修订。1955 年改制从 1955 年 1 月 1 日起开始的收入年度适用。1957 年新增 §24962(c)，把原先的认股权规则移到 (d)。(c) 须为 1913 年 2 月 28 日后取得且适用旧法的交易，跨年收入年度要看年度起日。(d) 单独要求认股权在 1913 年 3 月 1 日到 1954 年 12 月 31 日之间取得，含两端。[1955 ch.938 §§1–5，1572–1573](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1145)，[§§19–20，1577](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1150)，[原 §24962，1642–1643](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1215)，[§36，1654](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_55Chapters.pdf#page=1227)，[1957 ch.544 §11，1605](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1957/57Vol1_57Chapters.pdf#page=1062)。

| 2025 年引用 | 旧条 | 计算与边界 | 末次相关颁布法及印页 |
|---|---|---|---|
| §18039(b) | §17747 | §§17673–17676、17678、17682–17684、17686 所列交换。换出资产税基减现金和对方承接的债务，加已确认收益，减已确认损失。夹带其他非现金财产时，先按交换日公允市价给这部分分配税基。 | [1945 ch.645 §67，1277–1278](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1945/45Vol1_Chapters.pdf#page=970) |
| §18039(b) | §17751 | 合伙企业取得财产且第 6 章第 4 节没有其他定基规则时，沿用转让人税基并加减其确认损益。合伙人收到实物分配时，从其合伙权益税基中分出应分摊额。 | [1943 ch.659 §1，2381](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1943/43Vol1_Chapters.pdf#page=2274) |
| §18039(b) | §17755 | 公司向股东分发认股权。取得税年始于 1937 年前，受下条例外制约。税年始于 1937 年起，分发须在美国宪法第十六修正案意义上不构成所得。按 FTB 规章在原股和认股权间分配原股已调整税基。 | [1951 ch.70 §1，245–246](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=126) |
| §18039(b) | §17756 | 1935 年 1 月 1 日前取得且构成上述所得的认股权按取得日市价定基。原股税基不变。 | [1943 ch.659 §1，2382](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1943/43Vol1_Chapters.pdf#page=2275) |
| §18039(b) | §17757 | 取得税年始于 1941 年前，已售权利且全额计入售出年度总收入，1941 年 7 月 19 日前从未以退税、抵免或其他方式主张排除卖价。原股定基忽略前两条，卖价不得排除。 | [1943 ch.659 §1，2382–2383](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1943/43Vol1_Chapters.pdf#page=2275) |
| §18039(b) | §17758 | 有实现收益并有效选择 §17688 的完全清算。财产税基为注销或赎回股税基减现金加确认收益。全部财产转移须在 1951、1952 或 1953 年的同一日历月完成。1954 年修订限于 1952 年末以后结束的税年。 | [1951 ch.662 §2，1874](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=1754)，[1954 ch.4 §§1、3，111–112](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_54Chapters.pdf#page=110) |
| §18039(b) | §17788 | 按重组计划分得另一参与方的非优先股，未交出旧股。§17689 规定持续经营意图及变相分利例外。依 FTB 规章在新旧股间分配原股已调整税基。 | [1952 ch.5 §§1–4，121–122](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1953/53Vol1_52Chapters.pdf#page=120) |
| §24962(c) | §25071d | §§25031a–25034、25041 所列交换。税基、债务及其他财产的分配同上列个人 §17747。排除 §25071l 及公司发行自身股票或证券作为全部或部分对价所取得的财产。 | [1949 ch.557 §1，1009–1010](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_Chapters.pdf#page=1008) |
| §24962(c) | §25071e | 重组受让公司沿用转让人税基并加减转让人确认损益。1936 年前开始的收入年度须在 1917 年后取得且原当事人随即保有至少 50% 权益或控制。接收重组方股票或证券时，受让公司也须以自身股票或证券支付至少部分对价。 | [1951 ch.73 §13，324](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=205) |
| §24962(c) | §25071f | 1920 年后，公司在 §25031e 或 §17676 转让中发行股票或证券，包括额外支付货币或财产，或以缴入盈余、资本投入方式取得财产。税基取转让人税基加减其确认损益。 | [1951 ch.73 §14，324–325](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=205) |
| §24962(d) | §25071m | 独立条号。(1)(A) 和 (B) 分别对应 1937 年前开始的收入年度（受 (2) 约束）和 1937 年起开始的收入年度（分发不构成第十六修正案意义上的所得），依 FTB 规章分配原股税基。(2) 原股税基不变。构成所得的认股权，第 2 章取 1928 年前、第 3 章取 1937 年前的取得日市价。(3) 已售且全额列入总收入的特殊情形须在 1943 年前开始的收入年度取得，并在 1943 年 5 月 7 日前未曾主张排除。此时原股定基忽略 (1)、(2)，卖价不得排除。 | [1951 ch.73 §17，325–326](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=206)，[同年 ch.71 先印作 (a)–(c)，283](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=164) |

- 1943 年将原个人所得税法（1935 ch.329 及修订）§9.3(a)(6)、(10)、(14) 三句分别编为 §§17747、17751、17755–17757。[议会来源表，3564](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1943/43Vol1_AppendStat.pdf#page=156)，[原法去向表，3572](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1943/43Vol1_AppendStat.pdf#page=164)。
- 1949 年将 1929 ch.13 §21(a)(4)–(6)、(15) 和 1937 ch.765 §12(a)(4)–(6)、(14) 对应到 §§25071d、e、f、m。[来源表，3489–3490](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_AppendStat.pdf#page=61)，[去向表，3498](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_AppendStat.pdf#page=70)，[3505–3506](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_AppendStat.pdf#page=77)。
- 逐年核改号、修订、废止及重新订立。[1945 记录，3295](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1945/45Vol1_AppenStat.pdf#page=118)，[1947 记录，4008](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1947/47Vol1_AppenStat.pdf#page=168)，[1948 记录，370](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1948/48Vol1_Stat_Index.pdf#page=4)，[1949–1955 个人，4580–4581](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol2_Appen_Stat.pdf#page=313)，[公司，4593](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol2_Appen_Stat.pdf#page=326)。

| 旧条 | 计算入口 | 要核对的事实与补充法源 |
|---|---|---|
| §17747、§25071d、§25071f(1) | `exchange` | 换出单项资产。按有表决权比例和至多一类无表决权股的股数分别核对 80% 控制线。多人须符合实质比例条件。负债在定基和确认收益时分别处理。涉及外国公司时，核对相关日期和事先认定。[1945 ch.645，1273–1275](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1945/45Vol1_Chapters.pdf#page=966)，[1949 ch.557，1003、1005–1008](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_Chapters.pdf#page=1002)，[1951 ch.70，244](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=125)，[1953 ch.134，888](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1953/53Vol1_Chapters.pdf#page=283) |
| §17747、§25071d 的特别交换 | `utilitySecurities` | 证券交易委员会依 1935 年公用事业控股公司法命令清算。旧 §§17754、25071p 在相应日期起另定同额税基，须核对承接依据。旧 §25071l 排除符合条件的公司清算。[1943 ch.659，2382](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1943/43Vol1_Chapters.pdf#page=2275)，[1949 ch.557，1013](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_Chapters.pdf#page=1012)，[1951 ch.73，325](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=206)，[美国法典历史注释，49 Stat. 803](https://www.govinfo.gov/content/pkg/USCODE-2024-title15/html/USCODE-2024-title15-chap2C-sec79.htm) |
| §25071d、§25071e、§25071f(2) | `inReorganization`、`corporatePlanTransfer`、`capitalContribution` | 依法设立的重组、权益保留比例、取得重组方证券时额外核对对价。公司按计划已分发的现金或其他财产不计入对应的收益确认上限。其他转入须查转让人按当年法确认的损益。[1951 ch.73 §§11–14，323–325](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=204) |
| §17751、§17755–§17757、§17788、§25071m | `partnershipReceipt`、`partnershipInKind`、`stockRights`、`underlyingStock`、`distributedStock`、`distributedOriginal` | 需分摊时输入按当时规则确定的比例。证明每笔可算出的分摊恰好保全全部税基。原股逐笔核对取得日。分配触及持续经营或变相分利例外时，保留涉税问题供核查。 |
| §17758 | `liquidationBasis` | 完全清算，当事人在计划通过时持股，书面选择符合法规且涵盖至少 80% 的非公司表决权。股息先取实现收益与应占利润的较小值，再就现金和 1950 年 8 月 15 日后取得的证券超过应占利润的部分确认余下收益。合计不超过实现收益。[1951 ch.662，1872–1874](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=1752)，[1952 ch.9，127–128](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1953/53Vol1_52Chapters.pdf#page=126)，[1954 ch.4，111–112](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1955/55Vol1_54Chapters.pdf#page=110) |

`both_sides` 对本例这类无负债转让的每种金额证明双方的税基。另一算例中，公司依重组计划转让税基 50,000 美元的资产，取得公允市价 75,000 美元的证券和 10,000 美元现金。若按计划分发现金 8,000 美元，公司确认收益 2,000 美元，受让公司的资产税基为 **52,000 美元**。分发全部 10,000 美元时，该税基为 **50,000 美元**。两种估算均受旧条号解释约束。

实际核定仍要查当年的适用身份、早期法律与旧条的对应关系，以及截至处置日的调整记录。模型取实际的普通税年或收入年度，双方联算时年度起日相同。金额为整数美元。合伙财产和股票的分摊须有历史依据，股票还须核对当时 FTB 规章和第十六修正案意义上的所得性质。缺少适用比例、金额需要取整、书面选择的提交期限依赖修法生效日或额外宽限时，程序保留待核结果。清算给出非现金资产合计税基，多笔资产的逐笔分配另需依据。§24962(d) 的承接对象是认股权，原股在历史分配中的金额只作对照。

</details>

### 用完整条文核对一个具体问题

另有 119 个版本附有 `textComparison`，供核对特定问题的所有输入。在这项检查中，其他 AI 对照公开法源、目录、年度和交叉引用，写出预期结果。联邦 48 个，加州 71 个，共 226 个正文位置。它们与上面的 55 条整条复核记录有重合，按各自回答的问题计数。

这 119 个版本涉及 42 条联邦查阅指引、51 条法定名称、4 项加州销售和使用税定义、1 项议会征管义务、2 个因加州第 15 号提案未获通过而未施行的候选版本、9 项电话附加费规定和 10 项赛马税规定。Lean 核对摘要、正文和顺序，证明对各条所问问题，所有输入的结果都符合独立写下的判断。逐条记录列明需另核的法律和事实。

逐段判断对这 119 个版本均要求先确认适用性。58 个原算例曾返回文字指引。条文复算规则可直接回答其中 43 个名称问题、10 个转引问题，以及加州议会的征管义务、负责征收的部门、两种附加费、赛马住所和州委员会制定规则及表格的义务。

- **条号找得到，所指事项仍可能改过位置。** 联邦 §7103(a)(4) 关于暂缓征收罚款的担保仍指向 §6672(b)。1996 年改号后，(b) 是预先通知，担保在 (c)。依 §7806(a)，原句中的 `see` 只供查阅。将原句和改号依据一同列在 `US:7103`。[§7103](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap73-sec7103.htm) · [§6672 及修法注记](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap68-subchapB-partI-sec6672.htm) · [§7806](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap80-subchapA-sec7806.htm)
- **定义中的否定结果有适用边界。** 加州 §§6005、6013 采用开放列举，`false` 只表示这项事实未满足本条列明的条件。2025 年的 §6016 核对动产是否可由感官感知，租赁固定装置、已安装的公共事业线路等还要分别核对特别规定。[§6002](https://cdtfa.ca.gov/lawguides/vol1/sutl/6002.html) · [§6016.3](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-3.html) · [§6016.5](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-5.html)
- **电话附加费与赛马年税。** §41007.4 的“购买”包括转移所有权或占有、交换、易货。对价属于另一个问题。固定电话只能拨 911 或 988 其中一个时，10 月 1 日起的计费入口返回待核。赛马年税按适用档中的最高额收取一次，豁免新生驹时核对母马的身份。用 `assess CA:41007.4` 或 `assess CA:5720.6` 查看事实模板与逐段解释。[电话服务](TaxLaw/CheckEmergencyServices.lean) · [赛马年税](TaxLaw/CheckRacehorseTaxes.lean) · [分歧与法源](LAW_CONFLICTS.md)

`assess KEY` 在 `textComparison` 中返回独立复核的年度依据、结论边界、官方来源和定理名。`TextReading.Confirms` 要求整段序列与独立整理的文字一致。对这类问法，`branches` 证明何时适用、顶层例外不可达且任何输入均不会返回缺项。`effect_iff` 把每一个法律效果与独立计算的答案联系起来。[证明内容](TaxLaw/TextReading.lean) · [逐条证明和法源](TaxLaw/ReviewedTexts.lean) · [州税定义和议会义务](TaxLaw/ReviewedCalifornia.lean)

```sh
lake build +TaxLaw.ReviewedTexts
lake env lean --stdin <<'LEAN'
import TaxLaw.ReviewedTexts
open TaxLaw
#check TextReading.branches ReviewedTexts.ca6016
#check TextReading.effect_iff ReviewedTexts.us7103
#print axioms ReviewedTexts.us7103
LEAN
```

### 持有期、税基和财产分类

- **继承后迟收财产。** 普通继承适用 §1014 时，取得日追溯至死亡日。本例被继承人于 2024 年 1 月 1 日去世，受益人于 2025 年 4 月 30 日收到财产，次日出售，持有期为 486 天。取得后一年内出售有单独的长期认定规则。[联邦 §1223](https://uscode.house.gov/us/usc/119-138/t26/s1223/) · [26 CFR §1.1014-4(a)(2)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1014-4.html)
- **加州旧股递延。** 本例于 2012 年 12 月 31 日出售合格旧股，2013 年 2 月 28 日购入替代股，恰在含出售当日的 60 日期限内。递延额为 55,000 美元，替代股税基为 45,000 美元，2025 年出售时的利得为 90,000 美元。晚一天购入，递延额为零，2025 年利得为 35,000 美元。[AB 1412](https://www.leginfo.ca.gov/pub/13-14/bill/asm/ab_1401-1450/ab_1412_bill_20131004_chaptered.htm)
- **加州房产分类。** 原模型把仍扎根在地的七龄枣椰树判为动产。现按土地处理。本例的树由人种植，已过免税期，满八龄后列为土地改良物。程序现已对各树龄的分类作逐输入核验。[加州 §105](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=105.) · [BOE 规则 121](https://www.boe.ca.gov/proptaxes/pdf/rules/Rule121.pdf) · [规则 131](https://www.boe.ca.gov/proptaxes/pdf/rules/Rule131.pdf)

各项在 Lean 中都有边界算例，可以分别运行 `assess US:1223`、`assess CA:18036.5`、`assess CA:104` 查适用前提和计算规则。[持有期](TaxLaw/CheckFederalHistoricalTerm.lean) · [替代股税基](TaxLaw/CheckFormerShares.lean) · [不动产分类](TaxLaw/CheckCaliforniaElectionResult.lean)

### 检验原算例对一项事实的反应

两轮机器审读覆盖 87,647 个正文位置，分为 17,461 组。每组只选一处重点。GPT-6-Luna 提出事实改动，预测所选判断是否变化。GPT-6.1-Terra 另读法条和实算结果，在未获知预测的情况下写出解读与疑点。这些文字意见待独立核实。Lean 检查分组连续且不重叠、所选引文确实出自相应位置、改动前的值与原输入一致。[分组和引文](TaxLaw/StatutoryQuestion.lean) · [试算与证明生成](TaxLaw/StatutoryExperiment.lean)

7,725 个版本合计试算 11,879 次。8,556 次与预测一致。另有 1,377 次所选判断未变而其他判断有变，1,837 次预测有变但全部判断保持原值，109 次预测不变但该项发生变化。1,559 个版本没有这样的试算。差异可能来自选错观察项、预测错误、遗漏条件或实现错误。

此前有 110 次与“不变”的预测相反。逐项复查后，删除了加州 §41007.4 原程序对对价的要求。旧输入仍可使用。冲突笔记附有 110 项原始地址、更正或保留结果的理由和法源。[逐项复查](LAW_CONFLICTS.md)

例如，`CA:17077` 原算例中，把户主的联邦 AGI 从 408,310 调为 378,310 美元，门槛仍为 378,310 美元，扣除额削减从 400 降为零。可对照原算例与改动后的完整答案。

```sh
"$taxlaw" assess CA:17077 | jq '{questions: .sourceReview.questions, observations}'
"$taxlaw" example CA:17077
"$taxlaw" experiment CA:17077 0 | "$taxlaw" calc
```

`experiment-witnesses` 按版本和组号导出全部成功试算的 Lean 等式证明。按版本字典序、组号升序拼接各段 UTF-8 源码的 SHA-256 为 `b11f3c0ee5137897c83738d09bb86ec843fc3513c5ee3d8460f709afc30f1da1`。这 11,879 段证明已在 Linux 分批通过内核校验。以下命令可复验单组。

```sh
lake build +TaxLaw.Replay
"$taxlaw" experiment CA:17077 0 | "$taxlaw" witness |
  jq -r '"import TaxLaw.Replay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\n" + .source' |
  lake env lean --stdin
```

## 复验证明

```sh
lake build +LawAudit taxlaw > build.log 2>&1
lake env leanchecker --fresh LawAudit
```

第一步检查登记的定理及其公理依赖，并将核查结果写入日志。第二步在空环境中用 Lean 内核重新检查。初次编译和复验可能需要数小时。为减少线程等待，Lake 对 `ReplayAll` 文件里的算例顺序编译，独立模块仍可并行。

- [FirstProof.lean](FirstProof.lean)、[AgeExamples.lean](AgeExamples.lean) 和 [TeacherSplit.lean](TeacherSplit.lean) 分别示范赡养费、年龄例外与教师支出怎样影响两地的结果。
- [联邦个税](vendor/TaxCode/Individual)、[加州税](California)、[联算与专题](TaxLaw) 包含个人、公司、销售与使用税、房产税等模型。
- [条号与版本](Required.lean)、[条文与模型](Incorporated.lean)、[定理登记](Registered.lean) 和 [算例证明](ReplayAll.lean) 按版本或算例关联。
- 可以另跑 `lake env lean Election.lean` 和 `lake env lean StockCredit.lean`，分别检查扣除选择和股票利得对抵免的影响。

## 更多联算示例

### 持股刚满五年与多持一天

两名 40 岁的加州全年居民夫妻合报，工资共 150,000 美元。2020 年 10 月 30 日以 100,000 美元认购原发股份，出售利得 1,000,000 美元。发行人和经营期间采用 `founderIssue` 的合成事实。夫妻用标准扣除，无其他投资所得或损失，以前未占用同一发行人的排除限额，本次未选 §1045 递延。[发行人事实](TaxLaw/CheckFederalIssuer.lean) · [出售及联邦三项税额](TaxLaw/CheckFederalMinimumInvestor.lean)

| 出售日 | 联邦 AGI | 联邦税额（含 NIIT） | 加州 AGI | 加州个人免税抵免 | 加州税额 | 两地合计 |
|---|---:|---:|---:|---:|---:|---:|
| 2025-10-30 | 1,150,000 | 226,021 | 1,150,000 | 0 | 106,579 | 332,600 |
| 2025-10-31 | 150,000 | 15,898 | 1,150,000 | 306 | 106,273 | 122,171 |

这批股票在 2025 年 7 月修法前取得。第二天达到旧批次持有超过五年的条件，联邦可排除全部利得。加州两天都计入全部利得，常规税额均为 105,193 美元，另有行为健康服务税 1,386 美元。加州按联邦 AGI 减少个人免税抵免，第二天保留每人 153 美元。两例、两地的追加最低税均为零。[联邦 §1202](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partI-sec1202.htm) · [修法 §70431](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [加州 Schedule D](https://www.ftb.ca.gov/forms/2025/2025-540-d-instructions.html) · [Form 540 第 7 行](https://www.ftb.ca.gov/forms/2025/2025-540.pdf) · [第 32、62 行及税率表](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)

<details>
<summary>复验两天的排除额、税额和抵免</summary>

```sh
lake build +TaxLaw.CheckFederalMinimumInvestor +California.Income
lake env lean --stdin <<'LEAN'
import TaxLaw.CheckFederalMinimumInvestor
import California.Income

open TaxLaw

structure Figures where
  excluded : Nat
  federalAGI : Int
  regular : Nat
  tentative : Nat
  amt : Nat
  federalWithNIIT : Nat
  stateAGI : Int
  stateRegular : Int
  stateExemptionCredit : Int
  stateTentative : Int
  stateAMT : Int
  behavioralHealthTax : Int
  stateNet : Int
  deriving Repr, DecidableEq

def couple (salary : Nat) : CheckFederalStandard.Return :=
  let person := {CheckFederalSenior.senior with birthday65 := ⟨2050, 6, 1⟩}
  let pair := {CheckFederalSenior.couple with
    taxpayer := person, spouse := some ⟨person, .hasGross, false⟩}
  {CheckFederalStandard.disaster with
    persons := pair, income := ⟨100 * salary, 0, 0, 0, 0⟩,
    earnedIncludingTaxableScholarshipsCents := 100 * salary,
    spouseSightAtCloseOrDeath := .doesNotQualify, deductions := ⟨0, 0, 0, 0, 0, 0⟩}

def stockSale (date sold : California.Date) (salary gain : Nat) : Option Figures :=
  let x := CheckFederalOwnerSale.investor
  let lot := x.stock.stock
  let issue := {lot.issued with
    corporation := {lot.issued.corporation with date},
    periods := lot.issued.periods.map (fun p => {p with corporateFormation := date})}
  let stock := {x.stock with
    stock := {lot with issued := issue}, sold,
    proceedsCents := x.stock.basis.originalCents + 100 * gain}
  let trade := {x with individual := couple salary, stock, priorUseHalfCents := 0}
  match CheckFederalMinimumInvestor.run ⟨trade, 0, {}⟩ with
  | .ordinary u =>
    let excluded := (u.sale.stock.excluded200thsOfCent + 10000) / 20000
    let agi := (salary : Int) + u.sale.changeToIncomeDollars
    let h : TaxCode.Individual.Household :=
      {filing := .mfj, head := {age := 40}, spouse := some {age := 40},
       wages := salary, longTermGains := u.sale.changeToIncomeDollars}
    let c : California.Facts :=
      {residence := .resident, items := {propertyPaid := 0},
       adjustments := {excluded1202Gain := excluded}}
    let state := California.individual h c agi 0 none
    let t := u.minimum.tax
    some ⟨excluded, agi, t.comparativeRegular, t.tentativeMinimum, t.additional55,
      u.comparativeRegularPlusAMTAndNIIT, state.worldAGI, state.worldRegular,
      state.exemptionCredit, state.source.tmt, state.amt, state.behavioralHealthTax, state.netTax⟩
  | _ => none

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem sale0 : stockSale ⟨2020,10,30⟩ ⟨2025,10,30⟩ 150000 1000000 =
    some ⟨0,1150000,191821,179303,0,226021,1150000,105193,0,80500,0,1386,106579⟩ := by decide +kernel
#print axioms sale0

theorem sale1 : stockSale ⟨2020,10,30⟩ ⟨2025,10,31⟩ 150000 1000000 =
    some ⟨1000000,150000,15898,3380,0,15898,1150000,105193,306,80500,0,1386,106273⟩ := by decide +kernel
#print axioms sale1
LEAN
```

</details>

### 公司最低税、零售计税价和自住房估值

这组证明直接核对公司联算、发票和房产评估程序，单独复验下列事实和金额。[源码](CaliforniaAmounts.lean)

- **C 公司。** 加州非金融 C 公司适用 800 美元最低税时，按整美元申报，抵免前常规税恰为 800 美元的充要条件是州应税所得不超过 9,055 美元。合资格首年按所得计税。州内经营的公司税前利润 700 美元，合规采用现金制、当年缴足州税，首年两地合计税额为 196 美元（州 62，联邦 134），续存年度为 800 美元（州 800，联邦零）。[FTB Form 100](https://www.ftb.ca.gov/forms/2025/2025-100.pdf) · [最低税和首年豁免](https://www.ftb.ca.gov/forms/2025/2025-100-booklet.html)
- **州税在哪个年度抵减联邦所得。** 另一家续存公司两年都当年缴足按所得计征的加州特许经营税，2024 年为 884 美元，2025 年为 1,768 美元。2025 年税前利润 20,000 美元，采用权责发生制，当年联邦扣除 884 美元，两地合计缴税 5,782。合规采用现金制，当年扣除 1,768 美元，两地合计缴税 5,597。例中无其他调整、抵免或亏损结转。须按会计方法、实缴日期和税款性质确定输入。平额最低税、终止年度须另核。[IRS Rev. Rul. 2003-90](https://www.irs.gov/irb/2003-33_IRB#RR-2003-90) · [2025 Form 1120](https://www.irs.gov/pub/irs-prior/i1120--2025.pdf)
- **零售商自己送货。** 普通货物售价 1,000 美元，直送买方，运费 125 美元单列，合理运费为 100 美元。货到才转移所有权，计税价为 1,125 美元。有明确书面协议并已在起运前转移所有权，计税价为 1,025 美元。对任意货价、运费和合理上限，`truck_basis` 同时核对销售税和使用税的计算。[CDTFA 条例 1628(b)](https://cdtfa.ca.gov/lawguides/vol1/sutr/1628.html)
- **免费填埋料的运费有口径分歧。** 零售商从开挖地点自运到买方指定的填埋地点，只收单列运费。运费 125 美元、合理额 100 美元时，程序按法条的独立条件排除 125 美元。条例第 (c)(2) 款在超额时排除这项特别规定的适用。`landfill_gap` 证明在所给前提下，分歧恰好发生在超额时。须再核对交易是否应税及一般运输规则，才能确定计税价。[§6011(c)(8)](https://cdtfa.ca.gov/lawguides/vol1/sutl/6011.html) · [§6012(c)(8)](https://cdtfa.ca.gov/lawguides/vol1/sutl/6012.html) · [条例 1628(c)](https://cdtfa.ca.gov/lawguides/vol1/sutr/1628.html)
- **自住房临时跌价后回升。** 2025–26 年调整系数为 1.02。上年调整后基值 750,000 美元，临时因跌价按 600,000 估值，本年上限为 765,000。按 1 月 1 日市值和上限取低值。假定产权未变，无新建或灾损，继续享有 7,000 美元自住减免，只计 1% 基本税。[BOE 年度系数](https://www.boe.ca.gov/proptaxes/pdf/lta24053.pdf) · [跌价恢复规则](https://www.boe.ca.gov/proptaxes/decline-in-value/faq.htm) · [自住减免](https://www.boe.ca.gov/proptaxes/homeowners_exemption.htm)

| 房产市值（美元） | 减免前估值 | 基本税 | 下一留置权日须因本次跌价继续复核 |
|---:|---:|---:|:---:|
| 690,000 | 690,000 | 6,830 | 是 |
| 765,000 | 765,000 | 7,580 | 是 |
| 810,000 | 765,000 | 7,580 | 否 |

市值须超过调整后基值，才结束这项逐年复核义务。业主无需为此提出申诉。`assessed2025` 核验上述条件下任意整美元基值和市值的评估额与基本税。[RTC §51(e)](https://www.leginfo.ca.gov/pub/99-00/bill/sen/sb_2151-2200/sb_2170_bill_20000926_chaptered.pdf#page=5)

```sh
lake build +TaxLaw.CompanyChecks +TaxLaw.GrossOrPurchase +TaxLaw.BaseYear +California.Sales
lake env lean CaliforniaAmounts.lean
```

### 季度交界的加州零售税

CDTFA 的 2025 年四份季度表按县和计税地区配对，共 483 组、1,932 个税率。逐项比对时有 161 个地区年内改过税率。以 Humboldt 县的 Arcata 为例，已核定在当地纳税的普通零售，税前价 10,000 美元，3 月 31 日税额为 850 美元，4 月 1 日为 1,025 美元。地址归属、计税价、卖方征收义务和豁免条件须先核实。[第一季度](https://cdtfa.ca.gov/taxes-and-fees/archivesrates01-01-2025-03-31-2025.pdf#page=1) · [第二季度](https://cdtfa.ca.gov/taxes-and-fees/archivesrates-04-01-2025-06-30-2025.pdf#page=1) · [第三季度](https://cdtfa.ca.gov/taxes-and-fees/archivesrates-07-01-2025-09-30-2025.pdf) · [第四季度](https://cdtfa.ca.gov/taxes-and-fees/archivesrates-10-01-2025-12-31-2025.pdf)

复验上面的 `CaliforniaAmounts.lean` 时，`TaxLaw.LocalRate.april_first` 一并核对两天的税额。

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

`Registered.retailCaseCoverage` 为 100 个条文版本验证所选解释与程序对全部输入一致，历批 382 个版本互不重复。2026 年的车辆推定新规则和单独计算的移动房屋估价公式未计入这 100 个版本。

## 跨税种联算

用同一套合成事实比较付款日期，也可以用 `template` 导出事实，再用 `calc` 重算。

```sh
lake exe taxlaw example realty-us-164-securedOwner
lake exe taxlaw example realty-property-next-january
lake exe taxlaw example income-us-36b-premiumTax
lake exe taxlaw example credits-us-38-businessCombined
lake exe taxlaw example corporate-us-367-outboundAssetTax
```

- 一笔 11,000 美元房产税分别在 12 月 31 日和次年 1 月 2 日结清。两例都已缴 29,000 美元州所得税和首期 11,000 美元房产税。2025 年联邦净税额均为 8,120 美元，加州净税额分别为 3,540 和 4,563 美元。征收罚款、登记成本和合格税款分别入账。[房产税收款、扣除与联算](TaxLaw/SecuredIncomeYear.lean) · [IRS Schedule A](https://www.irs.gov/pub/irs-prior/i1040sca--2025.pdf) · [FTB Schedule CA](https://www.ftb.ca.gov/forms/2025/2025-540-ca-instructions.html)
- 保费抵免按月认定保障家庭成员。按 IRS Pub. 974 所列后四个月基准保费 400 美元和家庭月负担 358 美元推算，全年抵免 4,504 美元，应退回 2,232 美元。该例正文采用 4,336 美元和 2,400 美元。模型可复算两组数字，差额 168 美元仍待核对。[保费抵免](TaxLaw/ExchangePremiumYear.lean) · [IRS Pub. 974](https://www.irs.gov/pub/irs-prior/p974--2025.pdf#page=24) · [Form 8962](https://www.irs.gov/pub/irs-prior/i8962--2025.pdf)
- 企业抵免按发生年度结转，核对费用扣除和税额上限，分别重算 C 公司或穿透至个人的税额。跨境出资单列联邦与加州确认利得。[企业抵免](TaxLaw/BusinessCreditReturns.lean) · [境外出资](TaxLaw/ForeignTransferAdoption.lean)

用每组 `Code.words` 读取法条，`contract` 给出该版本的输入类型、逐段规则和证明。适用依据待核实时，将 `context` 设为 `null`。登记表的 `everyParagraph` 将结果连回对应法条的正文。历史条款和将来生效的修订仍按各条的日期条件解释。[逐段判断类型](TaxLaw/ParagraphJudgments.lean)


## 按条号试算

```sh
lake exe taxlaw example US:1411
lake exe taxlaw example CA:17043
lake exe taxlaw template US:1411 > facts.json
lake exe taxlaw calc < facts.json
lake exe taxlaw witness < facts.json
```

`versions` 列出主快照中每个有正文的版本及其默认算例。同号有多版时，使用完整标识，例如 `CA:214@RTC214.20267781.5`。用 `template` 生成一行 JSON，修改其中的事实后可以重新计算。模型把 `context` 的 `true`、`false` 和 `null` 分别解释为已确认适用、已确认不适用和仍需核实。[版本和算例目录](TaxLaw/VersionExamples.lean)

逐段问法按正文顺序返回结果。从 0 开始编号，第一层是正文位置，第二层是该段的各项判断。`unmet` 表示条件未满足，`excepted` 表示例外触发，`enacted` 给出应执行的规则、金额、日期或待核事项。各项同时列出，金额可能包括计算中间值。[判定及双向证明](TaxLaw/ParagraphJudgments.lean)

下面按条号核对联邦 §1411 的逐段证明。最后一个定理说明，在该模型的任意事实和金额下，第一项判定返回这笔税额，当且仅当征税条件成立、豁免不适用，且独立的计税函数得出同一金额。`activeInvestment` 要求已经核实收入确认和分摊。

```sh
lake build +Registered
lake env lean --stdin <<'LEAN'
import Registered
example : (Registered.IncomeDeductions.page .taxedInvestments).model.sectionVersion.key = "US:1411" := rfl
#check Registered.IncomeDeductions.everyParagraph .taxedInvestments
#check TaxLaw.IncomeDeductionsLaw.same_investment_charge
#print axioms TaxLaw.IncomeDeductionsLaw.same_investment_charge
LEAN
```

联邦 §1411 的默认算例逐笔分类投资收入，扣除计入本项的费用 2,500 美元后，净投资所得为 55,000 美元，税额为 2,090 美元。把输入里的 `allowedAllocable` 改成 3,500，税额变为 2,052 美元。下文的 `tax_case` 使用该条的总分支模型和另一组事实。两种问法各有自己的输入类型与证明。[逐项核算](TaxLaw/SurtaxLedger.lean) · [申报表与总分支的对应关系](TaxLaw/Imposition.lean)

`ReplayAll.lean` 汇集全部算例，约 55 MiB。只看一例可以用 `lake exe taxlaw witness US:1411` 取得完整答案和证明源码。接着用上面生成的 `facts.json`，把费用改成 3,500 美元，验证 2,052 美元的结果。输入以明文写入 `Trial.lean`，请用合成事实试算。

```sh
lake build +TaxLaw.Replay
jq -c '(.. | objects | select(has("allowedAllocable")) | .allowedAllocable) = 3500' facts.json |
  lake exe taxlaw witness |
  jq -r '"import TaxLaw.Replay", "set_option maxRecDepth 100000", "set_option maxHeartbeats 10000000", .source, "#print axioms checked0"' > Trial.lean
lake env lean Trial.lean
```

下面列出明确标为 `review` 的判断及其正文位置。联邦 §1446 的默认算例在 9 个位置返回了 3 种待核提示。

```sh
lake exe taxlaw example US:1446 |
  jq '.effect.result[].v | to_entries[] | .key as $i | .value[] |
      .enacted?.effect.review? // empty | {position: $i, review: .}'
```

### 按正文位置修改事实并复算

`reviews` 列出全部补充算例。加上条号可查看原文、待核提示、补充事实、官方法源和定理。正文位置和判断编号均从 0 开始。同号有多个版本时，按错误提示选择完整版本号。

```sh
lake exe taxlaw reviews US:1446 | jq '.[] | {address, message, basis, checked}'
lake exe taxlaw example US:668 1 1
lake exe taxlaw reviews | jq '.[] | select(any(.result[]; .enacted?.effect.conflict?)) | .address'
```

`reviews` 输出中的 `checked` 是该项证明的名字，可以直接用于 `#check` 和 `#print axioms`。联邦 §668(a)(1) 的补充算例中，受益人在 2025 年底收到境外信托的一笔累积分配，选择按实际分配日计息。计息税额为 647 美元，731 天的利息为 104.70 美元。`dated_interest` 还证明，在这份算例中把往年资料标为不齐，计息函数会返回 `none`。[算例和证明](TaxLaw/ReviewIncomeTrust.lean) · [2025 年 Form 3520 第 51 行说明](https://www.irs.gov/pub/irs-prior/i3520--2025.pdf#page=13)

```sh
lake build +ReviewChecks
lake env lean --stdin <<'LEAN'
import ReviewChecks
#check TaxLaw.TrustEvidence.dated_interest
#check ReviewChecks.«US:668#1.1»
#print axioms ReviewChecks.«US:668#1.1»
#check TaxLaw.ReviewEvidence.outcome_at
LEAN
```

加州公园基金 2026 年的捐款门槛，FTB 汇总表列 343,190 美元，明细表列 343,194 美元。Lean 证明，只有预测总额为 343,190 至 343,193 美元时，两种门槛对是否达标的判断才有差别。下面把预测改为 343,191 美元，用 `calc` 查看结果，用 `witness` 生成并核验整份答案的证明。[证明](TaxLaw/ReviewIncomeContributions.lean) · [FTB 汇总表](https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/index.html) · [公园基金明细](https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/state-parks-protection-fund-parks-pass-purchase.html)

```sh
lake exe taxlaw template CA:18900.4 4 1 |
  jq -c '.facts.year = 2026 | .facts.ftbReceivedAndForecastDollars = [300000, 43191]' > parks.json
lake exe taxlaw calc < parks.json
lake exe taxlaw witness < parks.json |
  jq -r '.source, "#print axioms FollowUp.checked"' | lake env lean --stdin
```

### 政府减灾收购与公司税

加州 §24949.5(c)、(d) 援引了联邦 §1033(j)、(k)。2014 年修法将减灾收购从 (k) 移至 (j)。补充规则对照两个编号和州法接轨日期，核查政府受让方、减灾计划、替代财产的用途与购置期限。符合联邦灾害特别规定时，模型还会检验用途要求能否放宽。[加州 §24949.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24949.5.) · [联邦 §1033 及修法沿革](https://uscode.house.gov/us/usc/119-138/t26/s1033/)

算例中，一家加州 C 公司在 2025 年把营业土地售给州政府，收到 300,000 美元。原计税基础为 200,000 美元，替代土地成本为 280,000 美元。假设没有另行征收或征收威胁，两地的递延选择有效。按期购入时，两地各确认 20,000 美元收益，递延 80,000 美元。表中是公司 2025 年的税额，单位为美元。

| 购置日 | 获准延期 | 联邦 | 加州 | 合计 |
|---|---|---:|---:|---:|
| 2027-12-31 | 无 | 22,972 | 10,608 | 33,580 |
| 2028-01-10 | 无 | 38,287 | 17,680 | 55,967 |
| 2028-01-10 | 加州至 2028-01-31 | 39,772 | 10,608 | 50,380 |

州税下降时，本例在联邦申报中扣除的州税也随之下降。加州 §24944(a)(2) 回指 §24947，而 §24947(c) 指向 1953 年以前的情形。发生递延时，程序列出 200,000 和 280,000 美元两种州计税基础候选值。本期两张税表均假定没有依赖该税基的项目。[联算与税基差额证明](TaxLaw/ReviewMitigationSale.lean) · [加州 §24944](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24944.) · [加州 §24947](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24947.)

```sh
lake exe taxlaw reviews CA:24949.5
lake exe taxlaw template CA:24949.5 3 1 |
  jq -c '.facts.land.bought = {year:2028, month:1, day:10}' | lake exe taxlaw calc
```

## 输入事实后核验判定依据

每个有正文的版本都有一个 `ClauseChecks.run.«版本标识»` 函数。例如 `run.«US:1411»` 接收净投资所得税申报资料。`branch` 给出不适用、通常适用或例外分支，`effect` 是该分支的效果。`grounds` 证明适用条件，`prescribed` 和 `agrees` 证明返回值与分支和登记模型一致。相同的税额可以有不同的依据。[判定结果与双向证明](TaxLaw/DecideSection.lean)

运行 `lake build +ClauseChecks` 后，在独立的 Lean 文件中试算。

```lean
import ClauseChecks
open TaxLaw

tax_case myCalculation "US:1411" :=
  ⟨.filer .single 205000 0 0, ⟨[{item := .disposition 20000 .investment}],0⟩⟩
#check myCalculation

#eval ClauseChecks.investmentExample (.filer .single 250000 0 0)
#eval ClauseChecks.investmentExample .nonresidentAlien
#eval ClauseChecks.healthTaxExample 1250000 true
#check ClauseChecks.same_amount_different_grounds
#check ClauseChecks.denied_credit_still_owes_surtax
```

保存为 `Trial.lean`，运行 `lake env lean Trial.lean`。上例得到通常分支，税额为 190 美元。把 205000 换成 250000，税额变为 760 美元。`tax_case` 会生成具名定理，把事实、版本、分支成立的条件和计算结果连起来。查其他条文时，在 `ClauseChecks.lean` 中搜索 `ordinaryCase.«US:1411»` 这样的名称，取定理中的事实作为输入。加州版本须带完整标识，例如 `CA:17043@RTC17043.200412`。[输入命令](TaxLaw/CheckStatute.lean) · [可执行的分支与事实](ClauseChecks.lean)

9,284 个条件模型各有三个分支证明，共 27,852 项。通常分支在 9,280 个模型中可达。加州 §§17087、17131.4 的模型只执行排除条款。加州 2020 年拟随第 15 号提案生效的 §§105、106 另有全年不适用证明。[版本模型和法条原文](Incorporated.lean)

顶层例外在 509 个模型中可达，在 8,775 个模型中不可达。Lean 输出的 8,090 个规格将顶层例外直接写成 `false = true`。展开函数后，共有 8,773 个规格可用 `neverSpecial` 排除顶层例外。另两个是加州 §§17201、50117，有各自的证明。具体例外还可能写在普通分支的函数或逐段规则里。[分支可达性和证明](ClauseChecks.lean)

第三个分支区分不适用和待核实。对于 9,166 个先要求核实适用前提的版本，`unconfirmedCase` 证明其他事实取任意值时，输入 `none` 得到 `.review`，输入 `some false` 得到 `.outside`。输入 `some true` 代表调用者已核实外部前提。另 118 个版本通过 `outsideCase` 给出具体不适用事实。证明的对象是每条已写出的模型。法源适用、事实真实性、条内遗漏和跨条关系仍须逐项核查。

### 顶层分支和段内例外怎样对应

有 229 个版本的顶层例外不可达，默认算例仍触发了段内例外，其中联邦 71 个，加州 158 个。以加州 §19035 为例，夫妻合报时，州税务局（FTB）可以合寄一份拟补税通知。如果任何一方已告知 FTB 双方各有住所，FTB 须向两人各寄一份正本。联邦 §6212(b)(2) 有相应规则，两地机关是否收到告知要分别核实。[加州 §19035 修订法第 108 节](https://www.leginfo.ca.gov/pub/15-16/bill/sen/sb_1001-1050/sb_1005_bill_20160701_chaptered.htm) · [联邦 §6212(b)(2)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap63-subchapB-sec6212.pdf#page=2)

`lake exe taxlaw example CA:19035` 的第一项判断返回 `excepted`，第二项要求分别寄送。下面先证明模型的顶层例外始终为假，再对所有需要发出拟补税通知的夫妻合报输入证明，告知双方住所分开是触发段内例外、要求两份通知的充要条件。[夫妻合报与通知份数](TaxLaw/WrittenProtest.lean) · [加州逐段规则](TaxLaw/IncomeDeficiencyNotice.lean)

```sh
lake build +TaxLaw.IncomeDeficiencyNotice
lake env lean --stdin <<'LEAN'
import TaxLaw.IncomeDeficiencyNotice
open TaxLaw TaxLaw.StateProcedureLaw TaxLaw.CodeConstructionLaw

example (x : Disputes.noticeSpouses.rule.spec.Case) :
    ¬Disputes.noticeSpouses.rule.spec.exception x := by
  change ¬(false = true)
  decide

example (q : ProposedIncomeTax) (hn : needsProposal q = true)
    (hj : q.jointSpouses = true) :
    (claimAt (decidePlan (deficiencyNoticeRows "19035" q)) 0 0 = some .excepted ↔
      q.eitherReportedSeparateResidences = true) ∧
    (proposalCopies q = 2 ↔ q.eitherReportedSeparateResidences = true) := by
  cases h : q.eitherReportedSeparateResidences <;>
    simp [deficiencyNoticeRows, proposalCopies, Disputes.mailings, claimAt,
          decidePlan, judge, clause, hn, hj, h]
LEAN
```

### 股票利得与个人预估税

```sh
lake exe taxlaw example income-us-6654-penaltyBoth
lake exe taxlaw example income-deferred-sale
lake exe taxlaw example income-regular-stock-estimate
```

2025 年单身居民全年工资 72,000 美元、长期股票利得 400,000 美元，联邦和加州分别预扣 8,000 和 2,800 美元。次年 1 月 15 日分别缴付 80,000 和 40,000 美元。两地预估税基额分别为 77,631 和 40,957 美元。

| 利得确认日与算法 | 联邦少缴加征额 | 加州少缴加征额 |
|---|---:|---:|
| 8 月 18 日，按期年化 | 1,085.65 | 557.86 |
| 10 月 18 日，按期年化 | 0.00 | 0.00 |
| 10 月 18 日，常规法 | 1,812.39 | 1,124.96 |

金额单位为美元。加征额按日计息，在合计后舍入到美分。自动年化限符合输入条件的单身全年居民、均匀工资、标准扣除及普通长期利得。其他全年居民可分别输入复核过的年化税额。[两地年化与结算](TaxLaw/DatedIndividualReturns.lean) · [IRS Form 2210](https://www.irs.gov/pub/irs-prior/i2210--2025.pdf) · [FTB 5805，第 4 页](https://www.ftb.ca.gov/forms/2025/2025-5805.pdf#page=4)


同一笔 8,000 美元年度工资预扣款若在 12 月 12 日扣缴，十月售股算例按实际日期计入时，联邦加征额为 160.23 美元。按法定分期均摊时为零。可用 `income-wages-actual` 和 `income-wages-deemed` 复算。[工资预扣日期与分期](TaxLaw/WithholdingPeriods.lean)

联邦 §1 的 222 个正文位置包括历年税率的适用顺序、子女投资所得、信托和遗产、股息及特殊资本利得。Lean 证明任意输入下普通税档与五类资本利得档的合计恰等于应税所得。[逐段规则](TaxLaw/FederalIndividualRate.lean) · [税档求和定理](TaxLaw/FederalGainClasses.lean)

## 来源与许可

本项目的原创代码、证明和文档采用 **CC0 1.0 Universal**。在法律允许的范围内，权利人永久放弃相关版权。任何人均可复制、修改、商用和再发布，无须署名。[CC0 全文](LICENSE) · [Creative Commons 说明](https://creativecommons.org/publicdomain/zero/1.0/)

Lexifina 博客页面标明网站保留版权。文章提及的 CC0 1.0 Universal 适用于配套的 `global-law` 仓库，包括下列联邦模型。加州历史库的编排、工具和文档采用 CC BY 4.0，依据原库许可署名并注明改动。美国联邦和加州的官方法条按其公有领域地位转载。[17 USC §105](https://uscode.house.gov/us/usc/t17/s105/) · [California Government Code §10248.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=10248.5.)

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
