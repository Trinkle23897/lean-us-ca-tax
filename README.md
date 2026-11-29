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

2025 年合成算例，金额单位为美元。下表为抵免后的净税额。独资业主的联邦合计含自雇税。

| 算例 | 改变的事实 | 联邦净税 | 加州净税 | 合计 |
|---|---|---:|---:|---:|
| `hire-both` | 独资业主，两项申请均按期提交 | 14,152 | 187 | 14,339 |
| `hire-us-late` | 联邦用工认证申请晚一天 | 15,997 | 203 | 16,200 |
| `hire-ca-late` | 加州抵免预约晚一天 | 14,152 | 2,487 | 16,639 |
| `firm-hire` | C 公司，同等营业利润及工资 | 13,323 | 4,528 | 17,851 |
| `home-magi` | 自住历史建筑，修正后总收入 200,000 | 37,067 | 0 | 37,067 |
| `home-magi-high` | 修正后总收入 200,001 | 37,067 | 14,355 | 51,422 |

**雇用**　同一名新雇员在当年工作 900 小时，工资 18,000，符合两个计划的身份要求。两项申请按期提交时，联邦抵免 2,400、可扣工资 15,600。加州抵免 2,500、可扣工资 15,500。未用抵免转到以后年度时，工资扣除的调减发生在本年度。企业类型、税额上限和自雇税会影响净税差额。[IRS Form 5884](https://www.irs.gov/instructions/i5884) · [FTB 3831](https://www.ftb.ca.gov/forms/2025/2025-3831.pdf)

**修缮**　业主单身、全年在加州居住，修正后总收入全部来自工资。合格支出 140,000，已取得拨款和项目证明。在收入门槛内，州抵免 25,000，其中本年使用 14,355，结转 10,645。[加州历史建筑保护办公室](https://ohp.parks.ca.gov/?page_id=31717)

**租客**　两名分开申报的合格同住配偶，第二人当年应纳州税为零。把 120 全部分给第一人、平分、全部分给第二人，两人所得税合计分别为 3,618、3,678 和 3,738。可运行 `rent-first`、`rent-halves` 和 `rent-second`。[FTB 540](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)

### 影视抵免的两种年度口径

`owner-film-income` 和 `owner-film-sales` 用同一张合格的第 4 期证书，分别选择所得税和销售税。`owner-film-2025` 按 2025 年 FTB 说明，对合格超额的 90% 分五年申领。`incentive-fourth-installments` 单独核验 2026 年修订条文中 95% 分两年的规则。分期有奇数美分时，模型将最后一期限于余款。实际适用版本、证书、收入回收年度和已使用额须分别确认。[FTB 3541](https://www.ftb.ca.gov/forms/2025/2025-3541-instructions.html) · [RTC §17053.98.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.1.)

第 2、3 期普通结转的延长规则自 2025 年起适用。以 2016 年首次获准的一笔第 2 期额度为例，余额 89,000。第十年缺少第 4 期参与资格时使用 0，次年取得资格可用 17,000，在该组事实下结转期限止于 2031 年。可运行 `incentive-skip`、`incentive-resume`、`incentive-last` 和 `incentive-again`。[RTC §17053.95(c)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.95.)

### 证明边界

`Registered.creditAmountsOnBothForms` 覆盖租客、独资雇用、公司雇用、自住修缮及影视抵免的联算入口。`Registered.shortCreditSections` 新增九个附条件的整条模型，核对三批合计 75 个版本号互不重复。模型以已核实的外部定义、适用日期、其他抵免对税额的占用和证书为前提。加州第 10 部个人所得税法的 445 个版本均有可执行的局部规则，逐条全部法律效果的核验仍在进行。

## 核验范围

本版有 8,523 个合成算例。表中统计已匹配全文、可输入事实核验至少一项局部法律效果的条文版本。同号的不同版本分别计数。

| 法典 | 可核验局部效果 | 有正文的版本 | 覆盖率 |
|---|---:|---:|---:|
| 联邦 | 476 | 1,900 | 25.05% |
| 加州 | 1,261 | 7,384 | 17.08% |
| 合计 | 1,737 | 9,284 | 18.71% |

**整条法律审定数为 0。** 各条适用条件、例外和法律效果的完整性仍须逐项核查。[审定条件](TaxLaw/Whole.lean)

本次核验发现以下待修正项。

- 加州 §24674(a) 折价债券增值项目直接计入当年增值。旧计算函数还会套用联邦 §454(a) 首次选择时的往年补计额。会计方法变更的过渡调整须另行核实。
- 联邦 §527(g) 简报专用基金的 100 美元扣除应为 0。当前政治机构算例以一般政治组织为前提，将简报基金作为一般组织录入时可能少计联邦所得税。
- 联邦 §883(b) 的卫星通信收入要核对美国参加国际组织的依据。加州节能补贴还要核对公用事业资助方与节能措施。
- 部分新增条文的段落索引缺少证明链接。对应的按条查询、定理和具体算例可直接核验。

Lean 检查的是给定模型和前提下的推导。实际适用的法条版本、外部事实和法律解释仍需逐项核对。

## 来源与许可

联邦部分沿用 Lexifina 的个税和专题模型。上游源码与许可按版本保留。[个税模型](https://github.com/lexifina/global-law/tree/68189f1a5bfc4d8b157dc93fb5394f178fc2a21d/lean-proofs/TaxCode/Individual) · [专题库](https://github.com/lexifina/global-law/tree/7fbb46ab61a8ea07247584d2f9ae8479569e400a/lean-proofs) · [上游许可](vendor/LICENSE.md)

法条取自联邦与加州公开资料，按条号和版本重新整理。[Title 26](https://uscode.house.gov/download/119-138.html) · [加州税收法典](https://leginfo.legislature.ca.gov/faces/codesTOCSelected.xhtml?tocCode=RTC) · [加州历史库](https://github.com/lexifina/united-states-california-law/tree/81caf62c69c3bdff31132768d8261a18205bb026/rtc) · [历史库许可](vendor/CA_LICENSE.md)
