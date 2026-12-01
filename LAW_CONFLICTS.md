# 2025 年联邦与加州税法冲突记录

更新于 2026 年 12 月 1 日。主清单采用联邦 Title 26 的第 119-138 发布版和加州《税收与税务法典》（RTC）2025–26 会期正文，计算年度为 2025 年。历史交易、追溯修法和将来才开始适用的规定分别注明日期。

## 阅读与复算

### 记录范围

这里收录逐条审读和复算中已发现的分歧，包括条文互相抵触、条文与办税说明给出不同结果、疑似错引和已查明的改号。判断是否冲突，要先对齐税种、纳税人、事件和日期。核实了一项差异由例外、授权或生效日期解释的，保留原疑点和解决依据。

联邦 1,900 个版本、加州 7,384 个版本均有原文、条号核对和机器审读记录。对 33,336 处带条号引用和 28,277 处相对引用核对过所在原句。第二套可执行规则涉及 2,322 个版本，其中 1,942 个在列明的前提下逐段有解释，380 个仍有缺项。整条法律解释的外部独立审定数为 0。尚未发现的冲突仍可能影响结论。[逐条复核范围](README.md) · [审定条件](TaxLaw/Whole.lean)

后文标明哪一种解释有法规、判决或办税机关的具体支持。两套口径会改变结果而依据未定时，算例列出两个金额或返回待核。模型漏算、事实输入矛盾和联邦与加州有意采用不同税制，分别说明原因。涉及实际申报的未决解释，应由熟悉相应税种的专业人士结合交易资料核实。

### 显示分歧的 10 个默认算例

696 个补充算例中，以下 10 个在默认输入下返回 `conflict`，涉及 8 个问题。地址中 `#` 后是从 0 起算的正文位置和判断编号。更换输入可触发其余条目。

- 保护地役权的排除比例　`US:2031#5.2`
- 58 县的明细与合计　`CA:97.71@RTC97.71.20046107#3.1`
- 私人铁路车辆退税的计息方法　`CA:11555@RTC11555.1996108741#0.8`
- 部分年度居民支付的赡养费　`CA:17302@RTC17302.202623623#0.6`
- 儿童账户附加税所指条款　`CA:17509.5@RTC17509.5.2026856#1.2`
- 海岸基金续列的门槛　`CA:18748@RTC18748.202410004#3.1`
- 10 月 1 日的房产税缓缴申请　`CA:20622@RTC20622.201539114#0.4`
- 10 月 1 日的房产税缓缴申请　`CA:20639.8@RTC20639.8.201889615#0.4`
- 10 月 1 日的房产税缓缴申请　`CA:20640.8@RTC20640.8.201539133#0.4`
- 减灾收购后的替代土地税基　`CA:24949.5@RTC24949.5.20101478#3.1`

金额算例采用合成事实。`$` 表示美元。下文标为证明的结论可在 `LawConflictExamples.lean` 或所注明的专题文件按定理名查找。

在编译好的 devbox 工程中运行 `.lake/build/bin/taxlaw reviews US:2031` 查看原文、来源和两种结果。运行 `.lake/build/bin/taxlaw example US:2031 5 2` 只查该例，用 `template` 取出可修改的输入。加州同号多版时用上面的完整版本号，省去 `#` 和其后的数字。其他条号用 `assess` 查全年适用依据和未决问题。[补充算例的证明](ReviewChecks.lean) · [冲突算例与条件证明](LawConflictExamples.lean)

## 联邦申报义务与夫妻合报

### §§6012(f)、63、7703　收入恰好达到门槛、失明和夫妻分报

- §6012(f) 对按 §7703 未婚且毛收入**不超过**标准扣除额者给出豁免。2025 Form 1040 Chart A 从**达到**表列金额起要求申报，金额按年龄区分，未加失明额。单身、23 岁、非受抚养人、工资恰为 $15,750 且无其他事由，按条文豁免，按表须报。若失明，这一区间扩大到 $15,750 至 $17,750，含两端。户主和符合条件的丧偶者须分别代入相应扣除额。[§6012(f)](https://uscode.house.gov/us/usc/t26/s6012/) [§63(c)、(f)](https://uscode.house.gov/us/usc/t26/s63/) [1040 Chart A](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=9)
- 合报豁免另须合报资格、期末同住、收入合计在假设合报的标准扣除额内、配偶未另报，以及规定的受抚养人非劳动收入条件。配偶已分报，本人按 §7703 仍已婚且只有 $1 至 $4 正毛收入时，按条文须报，Chart A 的分报门槛是 $5。原程序 `Returns.withWages` 对两种判断不同的情况列为待核。Chart C 的其他事由可独立触发申报。[§6012(f)(2)](https://uscode.house.gov/us/usc/t26/s6012/) [§7703](https://uscode.house.gov/us/usc/t26/s7703/) [1040 Charts A–C](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=9)

### §§6012(f)(2)(D)、152(d)　已婚高龄受抚养人的利息

73 岁、未失明的母亲把全年唯一收入 $1,351 应税利息存下。成年子女负担其生活费并有权申报她为受抚养人。母亲与零收入配偶同住，分别财产制，可合报但双方尚未报。§6012(f)(2)(D) 的非劳动收入上限是 $1,350，因此母亲须报。Chart B 对这种身份用 $2,950，因此不触发。相同分歧覆盖 $1,351 至 $2,950 整美元。程序保留两种判断。若后来实际合报，须重核受抚养人身份。[§6012(f)](https://uscode.house.gov/us/usc/t26/s6012/) [§152(d)](https://uscode.house.gov/us/usc/t26/s152/) [1040 Chart B](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=10)

### §§6013(b)、151(d)　由分报改合报的视同申报日

- 一方依法须报并于 2026-04-15 分报，另一方 23 岁且零收入，双方于 2026-05-20 合法改报。§6013(b)(3)(A) 为 §§6501、6651 比较未报方的收入是否**低于** §151(d) 免税额。$0 严格小于 $0 不成立，程序取 **05-20**。条例按仅一方须报且已报处理，取 **04-15**。IRS 核税手册对 2018 至 2025 年列 $5 门槛，同取 **04-15**。手册未另列年满 65 岁者的加额。若两日不同，手册与法条算法在未满 65 岁的 $0 至 $4、年满 65 岁的 $5 至 $1,599 有分歧。§151(d)(5)(B) 保留扣除资格，IRS 据此确认了 §152 的亲属收入测试，尚未找到把同一金额用于 §6013 日期比较的明确依据。[§6013(b)(3)](https://uscode.house.gov/us/usc/t26/s6013/) [§151(d)(5)](https://uscode.house.gov/us/usc/t26/s151/) [26 CFR §1.6013-2(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/xhtml/CFR-2025-title26-vol15-sec1-6013-2.html) [IRM 25.6.1.9.4.4(8)](https://www.irs.gov/irm/part25/irm_25-006-001r) [T.D. 9913](https://www.irs.gov/irb/2020-45_IRB)
- 本例 §§6501、6502 的核税、扣押和诉请征收时效至少至 **2027-05-20**。§6511 退税时效独立取合报税表原届满日 **2026-04-15**。同一税表披露多付并请求退款或转缴时，还须核 §7502 邮寄例外。事后另提的请求按其申请日和可回溯付款另算。[§6013(b)(3)(B)、(4)](https://uscode.house.gov/us/usc/t26/s6013/) [26 CFR §301.6402-3(a)(5)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6402-3.pdf#page=1)
- 同一手册允许部分年内丧偶者在无遗产代理人时签署变更。程序对超过申报期的改合报依 §6013(b)(1) 和条例要求代理人，先前遗属可以签署原始合报的权限见 §6013(a)(3)。须核手册相关情形是否仅适用于申报期内。[§6013(a)、(b)](https://uscode.house.gov/us/usc/t26/s6013/) [26 CFR §1.6013-2(a)(3)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/xhtml/CFR-2025-title26-vol15-sec1-6013-2.html) [IRM 25.6.1.9.4.4(4)–(5)](https://www.irs.gov/irm/part25/irm_25-006-001r)

### §152(b)(2)、(c)(1)(E)　受抚养人合报只为取回预扣款

前款写夫妻合报排除扶养资格，后款对合格子女明列仅为退款的例外。已婚学生夫妇各自分报均无应纳税款，只为取回预扣或预缴款而合报。若把前款当作绝对禁令，父母失去扶养资格。Pub. 501 允许例外，其他要件齐备时仍是合格子女。IRS 2017 年拟议条例的说明引述国会协商报告，支持这一处理。程序的 `.pub501` 和 `.literal` 保留这对结果。还须核合报是否同时索取可退抵免。[§152](https://uscode.house.gov/us/usc/t26/s152/) [Pub. 501 的 Joint Return Test](https://www.irs.gov/pub/irs-prior/p501--2025.pdf) [REG-137604-07，Explanation §1.h](https://www.irs.gov/irb/2017-07_IRB)

Lean 证明　[dependent_refund_only](LawConflictExamples.lean#L206)

## 联邦所得税计算

### §1(h)(1)(B)、(j)(5)　资本利得优惠税率的零税率档

单身、只有 $70,000 合格股息，标准扣除 $15,750，应税所得 $54,250。§1(h)(1)(B)(ii) 的“应税所得减去调整后净资本利得”若保留负数，零税率档会覆盖 $54,250。IRS 工作表把该中间值截为零，零税率档只覆盖 $48,350，其余 $5,900 适用 15%，算得 **$885**。程序按工作表算税，另列有符号减法对零税率档的影响。此处的疑问只涉及负数能否进入差额计算。[§1(h)、(j)](https://uscode.house.gov/us/usc/t26/s1/) [1040 股息及资本利得工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=38) [Schedule D Tax Worksheet](https://www.irs.gov/pub/irs-prior/i1040sd--2025.pdf)

Lean 证明　[dividends_exceeding_taxable_income](LawConflictExamples.lean#L213)

### §911　修正后调整总收入（MAGI）中的境外所得

多项条文要求加回依 §911 从毛收入排除的金额。Form 2555 第 43 行列收入和住房排除总额，第 44 行是不得重复扣除的费用等，第 45 行是两者之差，第 50 行是单独的住房扣除。**IRS 申报工作表用第 45 行加第 50 行。** 程序另以第 43 行衡量按“毛收入排除”解释的影响。固定其他事实，两种 MAGI 的差恰为第 44 行减第 50 行。把第 43 行用于全部这类条款有待法律解释，申报表本身未提供二择一的选项。[§911(a)、(c)(4)、(d)(6)](https://uscode.house.gov/us/usc/t26/s911/) [Form 2555](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3) [26 CFR §1.911-6](https://www.ecfr.gov/current/title-26/section-1.911-6) [Schedule 1-A](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf) [Schedule A 工作表](https://www.irs.gov/pub/irs-prior/i1040sca--2025.pdf#page=7) [Schedule 8812](https://www.irs.gov/pub/irs-prior/f1040s8--2025.pdf)

| 条号及计算项目 | 第 45 行加第 50 行时的 MAGI → 金额 | 第 43 行时的 MAGI → 金额 |
|---|---:|---:|
| §151(d)(5)(C)，合报两位合格长者 | $183,750 → $7,950 | $228,206 → $2,615.28 |
| §163(h)(4)，单身，合格车贷利息 $1,000 | $100,000 → $1,000 | $101,000 → $800 |
| §164(b)(7)，非分报，州及地方税扣除上限 | $540,000 → $28,000 | $550,000 → $25,000 |
| §§224、225，合报，小费和加班费扣除 | $300,000 → $25,000、$15,000 | $301,000 → $24,900、$14,900 |
| §24(b)(1)，非合报，一名合格子女，可用税额充足 | $201,000 → $2,150 | $199,000 → $2,200 |
| §25A(d)，单身，合格学费 $10,000，终身学习抵免额（税额限制前） | $80,000 → $2,000 | $90,000 → $0 |

- 首行取 IRS 示例的境外自雇服务收入 $150,000、经营费 $50,000、可扣自雇税 $7,065，另设全年合格住房开支 $25,800、应税利息 $92,065。第 43、44、45、50 行分别为 $130,000、$49,456、$80,544、$5,000。先依 §221 扣 $1,250 学贷利息，再比较 §151。第 2 至 6 行为各自独立的门槛算例。程序 `CheckFederalSenior.scheduleMagi` 用申报表金额，`Income.from2555` 恢复第 43 行。§224 条例沿用“毛收入排除”的措辞。[IRS 境外自雇计算示例](https://www.irs.gov/individuals/international-taxpayers/figuring-the-foreign-earned-income-exclusion) [§151](https://uscode.house.gov/us/usc/t26/s151/) [§163](https://uscode.house.gov/us/usc/t26/s163/) [§164](https://uscode.house.gov/us/usc/t26/s164/) [§224](https://uscode.house.gov/us/usc/t26/s224/) [§225](https://uscode.house.gov/us/usc/t26/s225/) [26 CFR §1.224-1(b)](https://www.ecfr.gov/current/title-26/section-1.224-1)
- §221(b)(2)(C) 明定计算时整体不考虑 §911，因此可按 Pub. 970 工作表同时加回净排除额和住房扣除。在上述家庭，学贷的 MAGI 为 $185,000，扣除为 **$1,250**。§1411(d) 另有专门公式，只取 §911(a)(1) 超过相关 §911(d)(6) 不准扣除额的部分。[§221](https://uscode.house.gov/us/usc/t26/s221/) [Pub. 970 工作表 4-1](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=35) [§1411](https://uscode.house.gov/us/usc/t26/s1411/)
- 相同措辞还涉及 §§25E、30D 车辆抵免、§36B 医保保费抵免、§530(c) 教育储蓄账户。Form 8936 和 Form 8962 的说明明确加回第 45、50 行，Pub. 970 对教育项目列出住房扣除。车辆须同时检查上年 MAGI，医保须结合家庭收入，§530 须单独计算缴款限额。[§25E](https://uscode.house.gov/us/usc/t26/s25E/) [§30D](https://uscode.house.gov/us/usc/t26/s30D/) [Form 8936](https://www.irs.gov/pub/irs-prior/f8936--2025.pdf) [§36B](https://uscode.house.gov/us/usc/t26/s36B/) [Form 8962 工作表 1-1](https://www.irs.gov/pub/irs-prior/i8962--2025.pdf#page=8) [§530](https://uscode.house.gov/us/usc/t26/s530/) [Pub. 970 第 2、3、6 章](https://www.irs.gov/pub/irs-prior/p970--2025.pdf)

Lean 证明　[car_deduction](LawConflictExamples.lean#L223) · [foreign_salt_limit](LawConflictExamples.lean#L231) · [foreign_tips_and_overtime](LawConflictExamples.lean#L237) · [foreign_child_ceiling](LawConflictExamples.lean#L243) · [foreign_tuition_phaseout](LawConflictExamples.lean#L249)

### §22(b)、(c)　夫妻均因伤残退休，仅一人领应税伤残收入

夫妻均 58 岁，已因永久、完全伤残退休，并符合证明和退休年龄要求。一人领应税伤残收入 $8,000，另一人领 $0。§22(b) 的资格按退休和伤残事实判定，(c)(2)(B)(ii)(I) 以两人收入之和限制 $7,500 起算额。Schedule R 要求未满 65 岁的每名合格者有应税伤残收入，按仅一人合格起算 $5,000。另有 $4,000 利息、$1,500 合格慈善捐款。若依法选择列举扣除，应税所得 $10,500，抵免前税额 $1,053，两种 §22 抵免为 **$975 / $600**。若取标准扣除，两种实际抵免均为 **$0**。程序 `consideredR` 在实得抵免不同的情况下暂缓定额。[§22](https://uscode.house.gov/us/usc/t26/s22/) [Schedule R 说明](https://www.irs.gov/pub/irs-prior/i1040sr--2025.pdf) [Schedule A 第 18 行](https://www.irs.gov/pub/irs-prior/f1040sa--2025.pdf) [2025 税表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=69)

Lean 证明　[disability_on_joint_itemized_return](LawConflictExamples.lean#L257)

### §24(d)、(h)、(k)　可退子女抵免

- **另一名受抚养人的 $500。** 非合报，一名合格子女、另一名合格受抚养人，工资和 MAGI 均为 $240,000，其他抵免已耗尽可用税额，未选 §911。§24(h)(5) 算 (d)(1)(A) 时排除 (h)(4)，若先单独缩减子女抵免，剩 $2,200 − $2,000 = **$200**。Schedule 8812 第 16a 行从两项合计的余额计算，得 **$700**，低于本年每名合格子女 $1,700 的可退上限。争点是收入缩减如何分配。程序并列金额并要求复核。[§24(d)、(h)](https://uscode.house.gov/us/usc/t26/s24/) [Schedule 8812 第 8–17 行](https://www.irs.gov/pub/irs-prior/f1040s8--2025.pdf)
- **波多黎各。** §24(k)(2)(B) 对当地真正居民放宽“三名子女”限制。§24(d) 比较劳动收入和净社保税两种金额，Schedule 8812 第 20–27 行有此比较，1040-SS 第二部分只算工资税等。设一名合格子女，当事人有权使用 1040-SS，另有可计入联邦劳动收入的工资 $10,000，净社保税 $765。两口径分别为 **$1,125 / $765**。须核工资来源、§933 排除、工资税证明及是否应报 1040。若工资全被 §933 排除，例中的劳动收入项归零。程序只在确用 1040-SS 时转入该比较。[§24(k)](https://uscode.house.gov/us/usc/t26/s24/) [§933](https://uscode.house.gov/us/usc/t26/s933/) [1040-SS 第二部分](https://www.irs.gov/pub/irs-prior/f1040ss--2025.pdf#page=3) [Pub. 570](https://www.irs.gov/pub/irs-prior/p570--2025.pdf#page=21)

Lean 证明　[other_dependent_refund](LawConflictExamples.lean#L274) · [puerto_wages](LawConflictExamples.lean#L279)

### §§25A、1(g)　教育抵免的两处门槛

- 18 岁、未婚、一方父母在世，未被父母申报为受抚养人，其他资格齐全，劳动收入 $10,000 恰为生活与教育总开支 $20,000 的一半。§25A(i) 引 §1(g)(2)，收入**不超过**一半时阻止退付，Form 8615 也含等号。Form 8863 第 7 行说明与 Pub. 970 使用**低于**一半。$2,500 美国机会抵免中可退部分为 **$0 / $1,000**。程序在 $9,999 和 $10,001 分别得一致结果，在 $10,000 要求核定。[2025 年适用的 §25A(i)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partIV-subpartA-sec25A.htm) [§1(g)](https://uscode.house.gov/us/usc/t26/s1/) [Form 8863 说明](https://www.irs.gov/pub/irs-prior/i8863--2025.pdf) [Form 8615 说明](https://www.irs.gov/pub/irs-prior/i8615--2025.pdf)
- 2025 年 §25A(g)(1) 对美国机会抵免明定税号取得期限。Form 8863 说明表 1 另把学生的期限列入终身学习抵免。学生在含延期的申报期限后才取得税号，随后填妥号码，其他资格齐全，合格学费 $8,000，申报后退回 $1,400。程序按旧法文字算本年抵免 $1,600、以后追回 $280，按指引均为 $0。2026 年起的新号码规则另行适用。[2025 年适用的 §25A(g)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partIV-subpartA-sec25A.htm) [Form 8863 说明表 1](https://www.irs.gov/pub/irs-prior/i8863--2025.pdf#page=2) [§25A 修法及生效注](https://uscode.house.gov/us/usc/t26/s25A/)

Lean 证明　[student_at_exact_half](LawConflictExamples.lean#L291) · [late_student_id](LawConflictExamples.lean#L297)

## 联邦节能和经营项目

### §25C　住宅节能改善抵免

Form 5695 第二部分与条文有三处会改变金额。以下均假设 2025 年投入使用、证明及厂商编号齐全、税额限额充足。程序 `CheckFederalRetrofit` 比较两种计算，在税额限制后仍有差异时要求核定。[§25C(b)、(d)](https://uscode.house.gov/us/usc/t26/s25C/) [Form 5695 第 22–25 行](https://www.irs.gov/pub/irs-prior/f5695--2025.pdf#page=3) [2025 说明](https://www.irs.gov/pub/irs-prior/i5695--2025.pdf#page=6)

| 同一组事实 | 条文读法 | 申报表读法 |
|---|---|---|
| 两套各自独立合格的中央空调，每套 $2,000 | (b)(2) 每件限 $600，两件合计 **$1,200** | 第 22d 行按同类合计封顶 **$600** |
| $2,000 燃油暖炉，达到 2021 ENERGY STAR 且厂商认证可用含至少 20% 合格燃料的混合燃料，未达 CEE 最高档 | (d)(2)(A)(v)、(C) 分列两条资格路径，走 (C) 得 **$600** | 第 24a、24b 行说明同时要求两类标准，得 **$0** |
| $500 合格外门，另有 $2,000、200 安培、符合电气规范且确实使该门得以安装和使用的配电设施 | (d)(2)(D) 包含配合合格节能改善的设施，得 **$750** | 第 25b 行代码未列外门。若无法填报配套设施，仅外门得 **$150** |

IRS 的说明网页也把 $600 写为每件限额。需先确认两套设备确为独立项目。第 25b 行的代码同样未列绝热材料，而该行前后的文字涵盖合格节能改善。第三行比较的是缺少代码时的办理后果，能否用补充说明申报仍待核实。[IRS 节能抵免说明](https://www.irs.gov/credits-deductions/energy-efficient-home-improvement-credit) [Form 5695 指引第 25a–25c 行](https://www.irs.gov/pub/irs-prior/i5695--2025.pdf#page=6)

Lean 证明　[two_independent_air_conditioners](LawConflictExamples.lean#L306) · [oil_and_panel](LawConflictExamples.lean#L312)

### §30C(f)(1)(A)　两轮及三轮电动车充电设备

被引的 §30C(a)(2) 缺失。财政部与 IRS 在拟议条例说明中认定这是笔误，明确表示适用时略过该条件，保留可折旧及其他资格要求。2025 Form 8911 说明也涵盖这类商用充电设备。设单项设备 2025 年启用，所在区域、工资和学徒条件均合格，成本 $320,000，已按 §179 扣 $20,000。程序依该处理算出可进入 §38 的抵免 **$90,000**，当年实际可用额另算。未采纳该解释时，程序保留待核状态。[§30C(f)](https://uscode.house.gov/us/usc/t26/s30C/) [拟议 §1.30C-2(b)(5) 说明](https://www.govinfo.gov/content/pkg/FR-2024-09-19/pdf/FR-2024-09-19.pdf#page=64) [Form 8911 说明](https://www.irs.gov/pub/irs-prior/i8911--2025.pdf)

Lean 证明　[bike_charger_reference](LawConflictExamples.lean#L324)

### §179D(b)　商用建筑扣除的既往扣除额

同一栋楼 10,000 平方英尺，节能 40%，本年合格成本 $50,000。令 G 为本年节能水平对应单价乘面积，H 为同一档最高单价乘面积，P 为既往扣除。条文限额为 `max(0,G−P)`。Form 7205 第 2 行限额为 `min(G,max(0,H−P))`。两者还受成本和设计人获分配金额限制。[§179D(b)](https://uscode.house.gov/us/usc/t26/s179D/) [Form 7205 第 2 行](https://www.irs.gov/pub/irs-pdf/f7205.pdf) [2025 单价和计算说明](https://www.irs.gov/pub/irs-prior/i7205--2025.pdf)

| 2025 档位 | 本年单价 / 同档最高单价 | 2022 年本人已扣 | 条文 | Form 7205 |
|---|---:|---:|---:|---:|
| 普通档 | $0.88 / $1.16 | $5,000 | **$3,800** | **$6,600** |
| 符合加额要求 | $4.70 / $5.81 | $1,000 | **$46,000** | **$47,000** |

- 复算时先核工资、学徒及开工时间例外。程序 `room7205` 取 `(cents179D x).maximum`，普通档必须用 $1.16。第二套规则 `Building.result` 返回两项金额和差异标记。两种方法若列入相同的 P，成本和分配额限制前的差恰为 `min(G,P,max(0,H−P),H−G)`。[RP 2024-40 §2.26](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf) [Form 7205 第 2(b) 栏说明](https://www.irs.gov/instructions/i7205)
- **既往年度也可能不同。** 条文对本人取紧前 3 个税年，对他人取截止本年末的 4 个税年内结束的税年。Form 7205 指引对本人及他人都写前 3 年，设计人用 4 年。设本年为 2025 日历年，另一纳税人的税年已于 2025 年结束且就同楼扣过 $1,000，程序按条文计入，按表的“前期”读法计入 $0。须核扣除归属、他人税年结束日和设计人分配。[§179D(b)(1)(B)](https://uscode.house.gov/us/usc/t26/s179D/) [第 2(a) 栏说明](https://www.irs.gov/instructions/i7205)

Lean 证明　[ordinary_building_deduction](LawConflictExamples.lean#L331) · [enhanced_building_deduction](LawConflictExamples.lean#L338) · [preceding_four](LawConflictExamples.lean#L344) · [building_limit_gap](LawConflictExamples.lean#L352)

### §40A(b)(4)、(g)　小型农业生物柴油生产商上半年抵免

旧法截至 2024-12-31。P.L. 119-21 §70521(j) 同时延长小型生产商抵免、提高费率并新增原料条件，但 (j)(3) 把本款修正限于 2025-06-30 后销售或使用的燃料。按该日期约束延长条款，上半年为零。IRS 明定 1 月至 6 月每加仑 $0.10，7 月起符合新条件者每加仑 $0.20。合格生产商 6 月 30 日售 1,000 加仑，两种结果为 **$0 / $100**。每年 1,500 万加仑的上限还可能影响下半年。若两口径此前分别用去 14,998,000 和 14,999,000 加仑，再售 1,500 合格加仑，当批抵免为 **$300 / $200**。程序 `Farm.result` 分别记已用量并列差异。[2024 §40A](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partIV-subpartD-sec40A.htm) [P.L. 119-21 §70521(j)](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) [2025 Form 8864 第 7–8 行说明](https://www.irs.gov/pub/irs-prior/i8864--2025.pdf#page=2) [IRS 适用日期](https://www.irs.gov/businesses/small-businesses-self-employed/excise-fuel-incentive-credits-for-businesses)

§6426(k) 航空燃料混合物的时点已有明确协调依据。截至 2025-09-30 仍可抵消费税，§6427 直接退付截至 2024 年末。与 §45Z 重叠时，7 月 4 日前销售或使用且截至该日已支付或已准许的部分受过渡保护。IRS 两份表格和程序 `Mixture.run` 均按这一界限处理。[§6426(k)](https://uscode.house.gov/us/usc/t26/s6426/) [Form 4136 说明](https://www.irs.gov/pub/irs-prior/i4136--2025.pdf) [Form 7218 说明](https://www.irs.gov/pub/irs-prior/i7218--2025.pdf#page=3)

Lean 证明　[june_producer](LawConflictExamples.lean#L365) · [producer_remaining_gallons_july](LawConflictExamples.lean#L373)

## 联邦税基、试点项目与征管

### §§139L(d)(4)、265(b)(6)(A)(ii)　乡村或农业地产贷款

§139L(d)(4) 写了 §265(b)(6)(A)(a)(ii)，美国法典编校注认为很可能多了一个 (a)。Notice 2025-71 就 §265 协调规则征求意见。设受 §265(b) 约束的合格贷款人在 2025-07-04 后新作合格贷款，贷款计税基础 $800,000，与之直接相关的负债本金 $200,000，其利息已按 §265(a) 限制扣除。采用编校意见，计入 §265(b) 利息分摊的免税资产余额为 **($800,000 − $200,000) × 25% = $150,000**。若该处替换指令因错引而未生效，先按 §139L(d)(3) 取 25% 的基础再减全部负债，余额 **$0**。程序 `carrying` 在指向未经核定且余额有差异时同时列示。最终不得扣除的利息还取决于机构的平均资产和利息开支。[§139L(d) 及编校脚注](https://uscode.house.gov/us/usc/t26/s139L/) [§265(b)(6)](https://uscode.house.gov/us/usc/t26/s265/) [Notice 2025-71 第 12 页](https://www.irs.gov/pub/irs-drop/n-25-71.pdf#page=12)

Lean 证明　[adjusted_debt](LawConflictExamples.lean#L380)

### §2031(c)(2)　保护地役权的估值精度

2025 年死亡，遗产依法选择适用排除。捐赠时土地扣除保留开发权后的价值 $1,000,000，合格地役权 $299,999，占 29.9999%。按条文每低于 30% 一个百分点或其零头，排除率从 40% 减两个百分点，得 **38%**。Schedule U 第 11 行要求算到三位小数，未指定该行的舍入方向。若四舍五入成 0.300，后续得 **40%**。假设遗产中该地块可适用比例的价值为 $800,000，无其他地块占用 $500,000 总限额，排除额为 **$304,000 / $320,000**。差额 $16,000 影响遗产计税基础。程序保留精确比例，并证明第 11 行若截去三位以后的数字，再按第 12 行向上取整，总能重现条文比例。[§2031(c)](https://uscode.house.gov/us/usc/t26/s2031/) [Form 706 Schedule U 第 8–14 行](https://www.irs.gov/pub/irs-prior/f706su--2025.pdf)

Lean 证明　[estate_easement_both_amounts](LawConflictExamples.lean#L385)

### §§6434(c)、(e)、6659　儿童账户试点中的资格与处罚

- §6434(c) 用实际合格子女、美国公民身份、2025 至 2028 年出生、此前无人作过选择来界定资格，(e) 另要求申请时填入**申请日前**已签发的合格社保号码。2026 年拟议 §301.6434-1(b) 用预期扶养事实、此前无人作过且已获处理的选择，并把号码要求纳入资格。拟议规则明定这些定义只在该节使用。已申请但未处理、预期与实际扶养身份不一致，以及号码签发日期，均可能改变资格判断。[§6434(c)、(e)](https://uscode.house.gov/us/usc/t26/s6434/) [拟议 §301.6434-1(b)、(d)、(e)](https://www.irs.gov/irb/2026-13_IRB) [Form 4547 指引](https://www.irs.gov/instructions/i4547)
- 以 2025 年出生的合格公民子女为例，无先前选择，2026-04-15 首次申请，合格号码当天签发。试点给付金额均为 **$0**。假定确已作出法律上的选择且有过失，§6659 按 §6434(c) 的子女定义计罚 **$0**，若采用拟议定义计罚 **$500**。§6659 对欺诈另定 $1,000。拟议定义能否用于处罚、未获处理的申请是否构成选择、是否有归责事由，都须另核。程序 `pilotTerms` 对差额提示待核。另一例中号码已及时签发，但有一份尚未处理的先前选择。若它已构成法定选择，按条文失去资格。按拟议规则仍可能入账 **$1,000**，以账户启用及财政部确认为前提。**§6659 自 2025-12-31 后开始的税年适用。**[§6659 及生效日](https://uscode.house.gov/us/usc/t26/s6659/) [P.L. 119-21 §70204(e)](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm)

Lean 证明　[eligibility_for_penalty](LawConflictExamples.lean#L393) · [child_prior_election_unprocessed](LawConflictExamples.lean#L402)

### §§7429、6852　政治支出的紧急核税能否获快速复核

§501(c)(3) 组织涉嫌严重违反政治支出禁令而被即时核税。§7429(a)(1)、(g) 明列 §6852，要求事先书面批准、向纳税人说明理由，并分别把措施合理性和金额适当性的举证责任交给政府及纳税人。(a)(3)(A)、(b)(3)(A) 规定行政及司法复核事项时却只列 §§6851、6861、6862。修法注显示 1987 年曾加进 §6852，1988 年重写复核事项时漏列。§6852(b)(2) 自身仅援用 §§6851(b)、6861(f)、(g)。程序 `assessmentIssues` 对及时提出的 §6852 复核要求标记争议，在诉讼分支列出举证责任。能否据此要求裁决合理性和金额，仍需法律判断。[§7429 及修法注](https://uscode.house.gov/us/usc/t26/s7429/) [§6852](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap70-subchapA-partI-sec6852.htm)

Lean 证明　[political_assessment_review_gap](LawConflictExamples.lean#L410)

### §§7436(b)(2)、(d)、6213(a)　境外雇主向税务法院起诉的期限

§7436(b)(2) 要求在寄出身份认定通知后的第 91 天前起诉。§7436(d) 援用 §6213 的原则，IRS 对寄往境外的通知按 150 天办理。税务法院在 2025 年的 *Belagio* 案脚注 5 保留了 150 天是否适用的问题，并确认该期限可适用衡平中止。设 2025-07-25 向境外当事人寄出通知，无其他延期，90 天与 150 天分别至 **10-23 / 12-22**。当事人 11-03 起诉，程序 `workerLimit` 显示 IRS 期限，`petitionWithinLimit` 等法院结论。须核通知送达地址、通知所列期限、中止事由及法院裁定。[§7436](https://uscode.house.gov/us/usc/t26/s7436/) [§6213(a)](https://uscode.house.gov/us/usc/t26/s6213/) [RP 2022-13](https://www.irs.gov/pub/irs-drop/rp-22-13.pdf#page=9) [164 T.C. 163，第 170 页脚注 5](https://ustaxcourt.gov/files/documents/164_TC_163-174.pdf#page=14)

Lean 证明　[foreign_petition_between_dates](LawConflictExamples.lean#L423)

### §6081(a)、(b)　C 公司延期已有条例依据

2025 日历年普通 C 公司按时以 Form 7004 申请延期且符合全部条件。§6081(b) 的过渡条款给 5 个月，单独据此算至 **2026-09-15**。财政部另依 (a) 授权在条例中给 6 个月，IRS 列明至 **2026-10-15**。程序 `corporation7004` 在核定表格适用后取后者。缴税期限另计，6 月末结账者也另有规则。[§6081](https://uscode.house.gov/us/usc/t26/s6081/) [26 CFR §1.6081-3](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/pdf/CFR-2025-title26-vol15-sec1-6081-3.pdf) [财政部对授权的说明](https://www.irs.gov/irb/2017-32_IRB) [Form 7004 说明](https://www.irs.gov/pub/irs-prior/i7004--2025.pdf)

Lean 证明　[corporation_extension_under_regulation](LawConflictExamples.lean#L430)

## 联邦税额、计税基础与征收期限

### IRC §1202(b)　同一款下两个 (4) 与小企业股票的施行日

2025 年修法后，印本 (b) 有两个 (4)。纳税年度、取得日、发行日各自决定适用的限额。若对 2025 日历年出售的旧股直接用新版夫妻分报限额，会高估可排除的利得。模型保留两段的原始顺序，按 §70431 的生效条款分别判断。[IRC §1202](https://uscode.house.gov/us/usc/t26/s1202/) · [公法 119-21 §70431](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [持有与限额证明](IncomeAmounts.lean)

这批合格小企业股票于 2015-12-01 发行，适用 100% 排除比例。2025-11-01 出售，净对价 1,270 万美元，税基 10 万美元。以前年度合报的用量须在夫妻之间平分。本例按申报身份分别设定，分报人本人以前已用 60 万美元，合报情形下两人以前合计已用 60 万美元。夫妻分报可排除 440 万美元，合报可排除 940 万美元，两者都高于十倍税基。[联邦 §1202(b)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partI-sec1202.htm)

另设一家新公司，发行后的总资产为 50,000,000.01 美元。2025-07-04 发行超限，07-05 发行则低于新门槛 7,500 万美元。发行人向纳税人及其关联方回购，查发行前两年起的四年。大额回购另查发行前一年起的两年。两段期间到 2025 年底都还没结束。[修法 §70431](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [回购规则](https://www.ecfr.gov/current/title-26/section-1.1202-2)

### IRC §1341、RTC §17049　退还往年所得的扣除与抵税

2025 年退回以前按权利主张计入的 5,000 美元。IRS Pub. 525 例 40 的上年税差为 568 美元。对应本年应税所得 49,950、44,950，例题列税额 5,903、5,156，按抵税法应缴 5,335 美元。同一收入和身份在 1040 税额表中查得 5,909、5,159，按抵税法为 5,341 美元。两种口径最终都选较低的扣除法。程序保留两组金额，普通工资联算用税表。加州另算其本州往年税差。[IRC §1341](https://uscode.house.gov/us/usc/t26/s1341/) · [加州 §17049](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17049.) · [Pub. 525 例 40](https://www.irs.gov/pub/irs-prior/p525--2025.pdf#page=1) · [2025 年 1040 税额表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=74)

### IRC §1252　出售农地时追回多少扣除

Pub. 225 的日期是 2017 年 1 月 19 日购入、2025 年 10 月 5 日卖出。例题按第八年、40% 算。若没有其他承接持有期，按日期已是第九年，Form 4797 第 26 行适用 20%。对 15,000 美元原扣除，`farm-date` 追回 3,000 美元，两地合计税额 35,672 美元。`farm-written` 只把购入年移到 2018 年，复现 6,000 美元追回额，两地税额 35,942 美元。[IRC §1252](https://uscode.house.gov/us/usc/t26/s1252/) · [2025 年 Pub. 225](https://www.irs.gov/pub/irs-prior/p225--2025.pdf#page=62) · [Form 4797 说明](https://www.irs.gov/pub/irs-prior/i4797--2025.pdf#page=1)

### IRC §§219、408A　传统 IRA 扣除额和 Roth 供款额的舍入

Pub. 590-A 的传统账户实例写 6,825 美元。`ira-one` 按 §219(g)(2)(C) 和工作表 1-2 的规则取 6,830 美元。另一人可扣 7,000，两人合计 13,830 美元。[IRC §219](https://uscode.house.gov/us/usc/t26/s219/) · [Pub. 590-A 传统账户示例与工作表](https://www.irs.gov/pub/irs-prior/p590a--2025.pdf#page=17)

Roth 例题在 MAGI 151,000 美元时，正文列 6,530 美元，填好的工作表 2-2 列 6,540 美元。程序采用工作表的向上取整方法。在 150,000 美元时，本例可供款 7,000 美元。[IRC §408A](https://uscode.house.gov/us/usc/t26/s408A/) · [Pub. 590-A 正文](https://www.irs.gov/pub/irs-prior/p590a--2025.pdf#page=40) · [工作表 2-2](https://www.irs.gov/pub/irs-prior/p590a--2025.pdf#page=44)

### IRC §4483(d)　重型公路车辆预估恰达里程线

暂缓纳税的法条写低于里程线，26 CFR §41.4483-3 和 2025 年 Form 2290 采用不超过。`suspension_only_at_limit` 证明在其他要求都满足时，两者仅在预计行驶恰好 5,000 英里或合格农用车恰好 7,500 英里时不同。最终实际里程等于上限可免税。程序分别算暂缓、最终免税和退款，金额仍有差异时返回待核。[IRC §4483](https://uscode.house.gov/us/usc/t26/s4483/) · [财政部条例 §41.4483-3](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol18/pdf/CFR-2025-title26-vol18-part41-subpartB.pdf#page=10) · [Form 2290 说明](https://www.irs.gov/pub/irs-prior/i2290--2025.pdf#page=1) · [里程边界证明](LawConflictExamples.lean)

Lean 证明　[suspension_only_at_limit](LawConflictExamples.lean#L136)

### IRC §6157　季度联邦失业税的 100 美元与 500 美元

法条禁止在累计未缴额不超过 100 美元时要求按季缴付。2005 年起，存税条例允许累计不超过 500 美元时递延。两条可以同时成立。模型按 2025 年 Form 940 的 500 美元判断存缴义务，同时保留法条的较低保护线。年末未缴税款的结算另计。[IRC §6157](https://uscode.house.gov/us/usc/t26/s6157/) · [26 CFR §31.6302(c)-3](https://www.ecfr.gov/current/title-26/section-31.6302(c)-3) · [Form 940 说明](https://www.irs.gov/pub/irs-prior/i940--2025.pdf#page=1)

### IRC §199A(b)(3)(A)　门槛以下略去哪一个 (B)

按同段最靠近的编号找 (B) 会落在过渡段 (3)(B)。从句首限定的 (2) 中找，才是工资和合格财产限制 (2)(B)。对合格业务所得为正且工资、财产都为零的低收入纳税人，两种定位可使扣除从正数变成零。模型明确指定 (2)(B)，另核整体所得上限和其他例外。[IRC §199A](https://uscode.house.gov/us/usc/t26/s199A/) · [Form 8995 说明](https://www.irs.gov/pub/irs-prior/i8995--2025.pdf#page=1)

### IRC §7103(a)(4)　征收担保和预先通知

查阅指引仍指向 §6672(b)。1996 年修法把暂缓征收的担保移至 (c)，现行 (b) 是预先通知。依据 §7806(a)，`see` 引文只供查阅，旧号本身不创设义务。`US:7103` 保留原文并给出改号后的去处。[IRC §7103](https://uscode.house.gov/us/usc/t26/s7103/) · [IRC §6672](https://uscode.house.gov/us/usc/t26/s6672/) · [IRC §7806](https://uscode.house.gov/us/usc/t26/s7806/) · [查阅指引的复核](TaxLaw/ReviewedTexts.lean)

## 联邦相对引用与 2025 年后果

括号中的段号从 0 起。法典照录原号，以下给出行政执行依据、核算结果及仍需核实的事实。金额例均为合成输入。

### IRC §6417(g) 地方政府的直接支付和追回（79）

原文指向不存在的 (c)(2)(A)。财政部与 IRS 在最终条例 T.D. 9988 前言脚注 3 明确按 **(d)(2)(A)** 执行，并引国会税务联合委员会 JCS-1-23 第 284 页。核定适用实体的抵免时，视相关财产用于经营，排除 §50(b)(3) 和 (b)(4)(A)(i) 的免税组织、政府用途限制。其余适用的 §50 税基调整和追回规则继续执行。[法典 §6417](https://uscode.house.gov/us/usc/t26/s6417/) · [T.D. 9988 脚注 3 及 26 CFR §§1.6417-2、1.6417-6](https://www.irs.gov/irb/2024-15_IRB)

- 2025 年地方政府拥有合格的 §48 财产，成本 $80,000，取得专用于该项购建的免税拨款 $60,000，原可得抵免 $40,000。按 §1.6417-2(c)(3) 的超额利益限制，选作支付的金额是 **$20,000**。例中预登记、按期选择和其余条件均满足。直接套用一般 §50 政府用途筛查会得 0。原程序的 `annualElection` 已另按 §6417 处理，以输入的可得抵免为起点。`grossShifting` 给出选作支付的毛额，实际现金退款还取决于本年税款和其他抵免。例子改用地方政府，金额沿用条例中公益慈善机构的例 3。[§1.6417-2(c)、(e)](https://www.irs.gov/irb/2024-15_IRB)
- §1.6417-6(b)(3) 的政府实例于 2023 年 12 月投用，已收到 $100,000，按 §50(c) 减税基 $50,000。2025 年 7 月失去资格，追回 **$80,000**，恢复税基 **$40,000**，申报 Form 990-T 和所需附表（如 4255）。§6417(d)(6) 对原先超额支付加税是另一种事由。原程序分别提供追回和超额支付入口，需要给出相应事实。[§1.6417-6(a)、(b)](https://www.irs.gov/irb/2024-15_IRB)

Lean 证明　[subdivision_elective_payment](LawConflictExamples.lean#L734) · [government_recapture_second_year](LawConflictExamples.lean#L740)

### IRC §§48A(b)(2)、48B(b)(2) 项目融资（8、5）

两条都要求比照 §48(a)(4)，但排除其 (D)。2009 年同一部法律把 2008 年末以后的终止规则列为 (D)，并明文将 §§48A、48B 排除在该终止规则之外。2022 年修法重写 §48(a)(4) 并改引 §45(b)(3)，适用于 **2022-08-16 之后开工**的财产，新文已无 (D)。[P.L. 111-5，Div. B §1103(b)](https://www.govinfo.gov/content/pkg/PLAW-111publ5/html/PLAW-111publ5.htm) · [P.L. 117-169 §§13101、13102(m)、(q)(3)](https://www.govinfo.gov/content/pkg/PLAW-117publ169/html/PLAW-117publ169.htm)

2025 Form 3468 Part II 仍要求从基础中剔除应归属政府补贴能源融资或免税私营活动债券的部分。程序 `currentInvestment` 从外部取得该剔除额，并另扣既报工程进度额、受剩余批准投资额限制。条件对照采用新 §45(b)(3)，只按免税债融资占累计资本增加额的比率削减抵免，最多削减 15%。**两条间接援引是否也随 2022 年改法更新，尚未找到针对性的官方解释。** 实际申报表采用前一种算法。[2025 Form 3468 说明第 11–12 页](https://www.irs.gov/pub/irs-prior/i3468--2025.pdf#page=11) · [§45(b)(3)](https://uscode.house.gov/us/usc/t26/s45/)

取 §48A Phase III 已获有效额度的假设项目，按 30% 计算 2025 年投用的一批 $100,000 投资，未报工程进度款，剩余额度覆盖全额。免税债情形假定全项目累计融资比率也为 20%。普通应税银行贷款假定可追索并已满足 §49 等独立限制。以下是核定抵免，§38 下本年实用额另算。[IRS Notice 2020-88 第 3 节](https://www.irs.gov/irb/2020-53_IRB) · [IRS Publication 5615 第 18 页](https://www.irs.gov/pub/irs-pdf/p5615.pdf#page=18)

| 开工日及该批的 $20,000 资金 | 2025 表格 | 若随转引更新 |
|---|---:|---:|
| 2022-08-16 免税私营活动债 | $24,000 | $24,000 |
| 2022-08-17 同类债 | $24,000 | $25,500 |
| 2022-08-17 符合定义的政府补贴融资，无免税债 | $24,000 | $30,000 |
| 2022-08-17 普通应税银行贷款 | $30,000 | $30,000 |
| 同批免税债，批准额度已撤销 | $0 | $0 |

§48A 例设 2021-03-01 申请，05-27 获接受，2022-04-08 举证，05-09 获认证，2025-06-03 投用。须核项目真实获批情况、协议、开工日、两年内举证和认证后五年内投用，以及额度、捕集及持续资格。§48B 发证期截至 2015-09-30，IRS 通常要求接受函起七年内投用。其旧项目例设 2014-04-06 接受、2021-04-06 投用，旧额累计已用 $30,000，2025 尚有 **$24,000** 待适用结转限额。晚一天投用或推至 2025，例中原额均为 0。按此期限，不能从上表推定 2025 仍有新获批的 §48B 抵免。[§48A](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapA-partIV-subpartE.pdf#page=43) · [§48B(d)](https://uscode.house.gov/us/usc/t26/s48B/) · [IRS Publication 5615 第 18 页](https://www.irs.gov/pub/irs-pdf/p5615.pdf#page=18)

Lean 证明　[coal_bonds_start_boundary](LawConflictExamples.lean#L767) · [coal_subsidy_bank_and_revoked_award](LawConflictExamples.lean#L772) · [gas_prior_credit_and_late_service](LawConflictExamples.lean#L778)

### IRC §45(b)(7) 工资补付及罚款（45）

§45(b)(7)(B)(iii)(II) 中被替换的 5,000 漏写美元符号。法典编校注、原 (i)(II)(aa) 和最终条例 §1.45-7(c) 一致指向 $5,000。以一名工人一年欠薪 $1,000、按法定特别利率计息 $50 为例，在需要补救以取得增强抵免、无免罚事由时，一般应付工人 **$1,050**、缴罚款 **$5,000**。IRS 认定故意无视规定时，应付工人 **$3,150**、缴罚款 **$10,000**。IRS 作出最终认定后另有 180 日补救期限。[§45(b)(7)](https://uscode.house.gov/us/usc/t26/s45/) · [T.D. 9998，§1.45-7(c)](https://www.irs.gov/irb/2024-34_IRB)

合规项目劳工协议涵盖的工作还有免罚例外。协议至少须约束各级承包商，规定防止罢工或停工、解决争议、现行工资和学徒使用等条款，并与合格劳工组织订立。工人补偿须在申领增强抵免之日或之前付足。即使故意违例，符合特定免罚条件时，补偿仍为 **$3,150**，本例罚款为 **$0**。学徒有独立的协议免罚规定，涉及 50 个本应按故意违例每小时 $500 处罚的工时，罚款可以从 **$25,000** 降至 **$0**。`penaltyReliefApplies` 指已核实适用于该档罚款的免罚事由，学徒整项免罚要求覆盖全部涉罚工作。一般少额欠薪豁免不能径用于故意违例。例设 2024-07-01 开工，2025 年投用，早期开工项目另核条例的选择与一致适用要求。[§§1.45-7(c)(6)(ii)、1.45-8(f)(2)(v)](https://www.irs.gov/irb/2024-34_IRB)

同一组事实进入 `legacyOutput` 后也改变抵免。例设太阳能设施最大净输出 1 MW，2025 年售出 100 万 kWh，符合两项各 10% 的本土含量与能源社区加成。§103 融资占 25%，按 15% 上限削减。一般额是 $6,000 × 1.20 × 0.85 = **$6,120**。未获免罚且罚款未付时取一般额。两项罚款均获协议免除且付足纠正款时，满足五倍条件，核定 **$30,600**。`project_labor_agreement_relief` 检查了通常入口、两种罚款的逐段结果及少付 $1 的边界。[2025 Form 8835 第 2 页](https://www.irs.gov/pub/irs-prior/f8835--2025.pdf#page=2) · [填表说明第 4 页](https://www.irs.gov/pub/irs-prior/i8835--2025.pdf#page=4)

同条 §45(b)(9)(B)(i)（74）所称 49 CFR “section 661”，编校注和 IRS 所用的是 **Part 661**。其中钢铁援引 §661.5，制成品另核本土成本和认证要求。[Notice 2023-38 第 3、5 页](https://www.irs.gov/pub/irs-drop/n-23-38.pdf#page=3)

Lean 证明　[prevailing_wage_correction_and_penalty](LawConflictExamples.lean#L785) · [project_labor_agreement_relief](LawConflictExamples.lean#L805)

### IRC §951(c) 同额收益重复计入（12）

旧 (a)(1)(A)(i) 是美国股东应分摊的 Subpart F 收益。P.L. 115-97 §14212(b)(1)(A) 重写后，2025 年对应 (a)(1)(A)。先核 §1297(d) 同时符合 CFC、PFIC 身份的合格期间。如同一股东、同一年度的同一金额仍须按 §951 和 §1293 双重计入，依 §951(c) 仅按 §951 计入一次。`proRataBefore2026` 以 Subpart F 金额抵减 `possible1293Overlap`，该输入限于会与本项重合的金额，无关的 QEF 收益另计。[§951 及修法注](https://uscode.house.gov/us/usc/t26/s951/) · [2025 Form 8621 说明第 2 页](https://www.irs.gov/pub/irs-prior/i8621--2025.pdf#page=2)

P.L. 119-21 §70354 的新持股分摊制用于 2025 年末之后开始的外国公司税年。2025 年仍核当年最后一个 CFC 日的持股。另有即时的股息过渡规则，涵盖该公司税年跨 6 月 28 日且股东截至该日尚未持有该股时在此前或当日支付或视同支付的股息，以及此日后至第一个新制税年开始前的股息。计算旧 §951(a)(2)(B) 减项，须核相应股息是否增加受美国所得税约束者的应税所得及通知所列细则。[Notice 2025-75 第 5–6 页](https://www.irs.gov/pub/irs-drop/n-25-75.pdf#page=5)

### IRC §832(b)(7)(E)(ii) 互惠保险人的准备金（57）

原文小写 (c)。同条 (b)(4) 只有大写 (A) 至 (C)，P.L. 99-514 §1021(a)、(b) 同时加入过渡项 **(C)** 和 (7)。按结构推定指 (C)。法典继续用小写，IRS 表格将过渡调整单列。通常的 1987–1992 年分期早已结束，§832(b)(7)(D)(ii) 保留了延后开始的情况。例如 1987 年前某年按旧 §821(a) 或 §831(a) 纳税，首个 1986 年后税年因 §831(b) 或 §501 免税而未按 §831(a) 纳税，其后才恢复适用 §831(a)。应核真正起算年、当时准备金和剩余调整。[§832 及修法注](https://uscode.house.gov/us/usc/t26/s832/)

现年按州法以净额报告未赚保费准备金的 §835(a) 互惠保险人，依 (E)(i) 先加回取得保费的费用，再按 80% 计算相应期初、期末额。旧过渡项按 (E)(ii) 核对历史准备金与“历史准备金加取得费用之和的 80%”的差额。程序 `earnedNonlife` 计算现年额，延后过渡须输入经核实的调整额。[2025 Form 1120-PC 第 23 页 Schedule E，第 2d、4d、6 行](https://www.irs.gov/pub/irs-prior/i1120pc--2025.pdf#page=23)

### IRC §42 低收入住房抵免（115、350、398）

- §42(e)(3)(B) 中的 (b)(2)(B)(ii) 已由 P.L. 110-289 改号为 **(b)(1)(B)(ii)**。购自政府且作出选择，可免除翻修额达到起始调整税基 20% 的条件，采用现值 30% 档。其余要求仍须满足，尤其 2025 年一般每低收入单元 $8,500 的合格税基门槛。现值 30% 用于确定年度抵免率，另核适用月、4% 下限及分配额。[§42(e) 和 References in Text](https://uscode.house.gov/us/usc/t26/s42/) · [Rev. Proc. 2024-40 §2.08](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=10)
- §42(i)(3)(C)(ii) 中的 (d)(2)(D)(iii) 已改号为 **(d)(2)(D)(ii)**。住宅出租单元不超过四户，由楼内住户本人或其关联人拥有时，全楼各单元均不得算入低收入单元。须核 §§267(b)、707(b)(1) 及共同控制关系。[§42(d)、(i) 和 References in Text](https://uscode.house.gov/us/usc/t26/s42/)
- §42(j)(5)(C)(i) 所引 (B)(i) 在 P.L. 100-647 §4004(a) 改写后只剩 **(B)**。Form 8611 仍将夫妻及其遗产合计一人。若 35 人中恰有一对夫妻，实计 34，未达到门槛。实计至少 35 人且未作不可撤销的退出选择，由合伙企业统一计算追回额和利息，依应税所得分配方法分摊。现有 `thirty_five_partners` 例中，满 35 人追回税款 $10,000，选择退出后按已使用抵免追回 $8,000 并调减未用额 $2,000，利息另计。[§42(j)(5)](https://uscode.house.gov/us/usc/t26/s42/) · [Form 8611 第 3 页](https://www.irs.gov/pub/irs-pdf/f8611.pdf#page=3)

P.L. 119-21 §70422 的州额度上调 12% 从 2026 年起。§42(h)(4)(B) 的整栋免单独分配规则，2025 年投用仍核合格债融达到建筑和土地合计基础的 50%。新增的 25% 路径要求在 2025 年后开始的税年投用，且 2025 年后发行的适用债券融资至少达合计基础的 5%。[IRS Form 8609 更新说明](https://www.irs.gov/forms-pubs/updates-to-the-instructions-for-form-8609-low-income-housing-credit-allocation-and-certification-rev-december-2025-for-projects-financed-with-tax-exempt-bonds-clarified-may-29-2026)

### IRC §72(t)(2)(A)(viii) 联邦雇员退休年金（281）

P.L. 112-141 §100121(c) 和法典都两次写作 5 USC §8366a。编校注和 IRS Notice 2018-74 均指向 **§8336a(a)(5)** 阶段退休年金及 **(a)(1)** 综合退休年金，另一套制度所引 §8412a(a)(5)、(a)(1) 正确。合格款项免 10% 提前分配附加税，普通所得的应税部分仍按年金规则处理。例中若 $10,000 全额应税且本会触发该附加税，免除额是 $1,000。2025 Form 5329 例外代码 17 明列阶段退休年金，综合年金适格须核计划文件，程序以 `.phasedAnnuity` 接收经核定的事实。另见同条 (q)(2)(F)（216）的多余连接词编校注，后续列明的例外仍逐项判断。[P.L. 112-141](https://www.govinfo.gov/content/pkg/PLAW-112publ141/html/PLAW-112publ141.htm) · [§72 和脚注](https://uscode.house.gov/us/usc/t26/s72/) · [Notice 2018-74 第 3 页](https://www.irs.gov/pub/irs-drop/n-18-74.pdf#page=3) · [2025 Form 5329 第 5 页](https://www.irs.gov/pub/irs-prior/i5329--2025.pdf#page=5)

### IRC §1042(b)(3)(B)(ii) 售股给合作社（15）

原文是小写字母 l。编校注拟读作 **(1)**，其中 (B) 是合格的员工所有合作社。按 2025 年 IRS 说明，须附有权代表合作社的人员签署的经核实书面同意书，接受 §§4978、4979A 相应税负。缺同意书，程序 `esop` 不按 §1042 递延。普通路径还须核国内非上市 C 公司合格股份、持有至少三年、售后持股达到每类或总值的 30% 及及时选择。替代资产购入期为售前三个月至售后十二个月，售款超过合格替购成本的部分仍可产生应税收益。§1042(g) 的农业合作社有专门的 100% 和发行人规则。P.L. 117-328 Div. T §114 的 S 公司扩展用于 2027 年后出售。[§1042 和生效注](https://uscode.house.gov/us/usc/t26/s1042/) · [2025 Publication 550 第 96–97 页](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=96)

### IRC §9816 医疗账单争议（69、72、104、179）

- §9816(c)(8)(A) 所引 (3) 是合并争议的规则，编校注拟改为选定独立争议解决（IDR）机构的 **(4)**。CMS 要求 2025 年启动的联邦 IDR，每宗每方分别缴 **$115** 行政费，另有机构费。单项争议也有行政费。程序中 `partyAdminFee` 默认 0，2025 年适用此收费的案件须填 115，机构费另填。确切标准依启动日。[§9816(c)](https://uscode.house.gov/us/usc/t26/s9816/) · [CMS 适用日期和费额](https://www.cms.gov/initiatives/no-surprise-billing/overview/notices)
- (c)(3)(A)(iv)（104）的连字符编校注不改变期限。法律写 30 日，并授权特定情形采用其他期间。2025 年执行规则用同一 30 个工作日期间，或适用时同一 90 个日历日期间。须核服务提供方、支付方及是否治疗类似病症。TMA IV 撤销了原先同一或相近计费代码的条件。程序以 `bundledOrBatchApproved` 输入是否获准合并，未逐件核定。[2025 年 26 CFR §54.9816-8T(c)(3)(i)(D)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol19/pdf/CFR-2025-title26-vol19-sec54-9816-8T.pdf#page=7) · [CMS 撤销判决后的说明](https://www.cms.gov/files/document/faqs-batching-air-ambulance.pdf#page=2)
- (a)(3)(H)(ii)（69）多余的右括号、(a)(3)(J)（72）的动词拼写均保留在法典。前项仍须核计划适用的州法、全支付方示范协议和合格支付金额。后项“稳定患者”的定义见《社会保障法》§1867(e)(3)，即 42 USC §1395dd(e)(3)。[法典 §9816(a) 和编校注](https://uscode.house.gov/us/usc/t26/s9816/)

### IRC §1400Z–2 机会区（39、40、59）

- (d)(2)(D)(ii)（39）少一个右括号，且转引的乡村定义与新制投资条款生效时间不同。IRS Notice 2025-50 明确 **2025-07-04 起作出的判定**，对全属乡村的 2018 年指定机会区内有形财产，在取得后 30 个月计量期内增加的税基必须**超过**期初调整税基的 50%。其他一般判定须超过 100%。起始税基 $100,000 时，符合乡村条件、增加 $50,000 仍不足，$50,001 则达标。`improve` 采用该界点。全属乡村与否须核官方附表。新制投资和购置的其他相关变动在 2026 年后分别生效。[P.L. 119-21 §70421(c) 生效注](https://uscode.house.gov/us/usc/t26/s1400Z-2/) · [Notice 2025-50 第 5 节及附表](https://www.irs.gov/pub/irs-drop/n-25-50.pdf#page=6)
- (d)(2)(D)(iii)（40）所指的 (d)(8) 不存在。2025 条例对购入有形财产明定 **(e)(2)**，在 §§267(b)、707(b)(1) 将原 50% 替换为 20%，其他关联关系和归属持股规则仍适用。例如只涉及 §267(b)(2) 的个人与公司，按价值持股**超过** 20% 时关联，25% 股东卖给该公司不满足非关联购买要求。租赁另有规则。[2025 年 26 CFR §1.1400Z2(d)-2(b)、(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1400Z2d-2.html)
- (f)(1)（59）的 90% 投资要求，编校注拟读作 **(d)(1)**。完整基金税年通常取前六个月期末和年度期末两次合格资产占比的平均值。未达标时按月核定不足额、按 §6621(a)(2) 相应利率计罚，证明合理原因可免。年中成为基金及可暂时排除的资产须另核。[§1400Z–2(d)、(f)](https://uscode.house.gov/us/usc/t26/s1400Z-2/) · [Form 8996 第 III、IV 部分](https://www.irs.gov/instructions/i8996)

## 联邦退款与听证中的法条和执行口径

### 染色燃料由甲缴税、乙提货

§6435(a)、(b) 指定从终端提取合格永久染色柴油或煤油的人领取无息款项。法条对这批燃料要求先前已缴 §4081 税、未抵免退款且符合 §4082(a) 免税条件。原税由谁缴，(b)(2)(A) 没有明定。P.L. 119-21 §70525(c) 规定从颁布后第 180 天起按提货日适用，2025 年只有 **12 月 31 日**符合日期条件。[§6435](https://uscode.house.gov/us/usc/t26/s6435/) · [§70525(c) 生效条款](https://uscode.house.gov/us/usc/t26/s6206/) · [§4082](https://uscode.house.gov/us/usc/t26/s4082/)

财政部解释，31 USC §1324 的常设拨款支持按 §6402 向原纳税人退还多缴税款，欠缺向其他提货人付款的拨款授权。临时规章 §48.6435-1T(b) 保留了燃料本身的条件，(c)–(g) 则要求申请人对原税负有责任、已向 IRS 缴税并从获准终端提货。IRS 在 2025 年 12 月 22 日请申请人等候办理指引。申请须在提货后、原税 §6511 退款期限届满前，以 Form 8849、Schedule 5 和纳税人报告提交，表内仅可合并其他 §6435 请求。该规章 2026 年 5 月 1 日生效，适用于 2025 年 12 月 31 日起的提货。到 2029 年 5 月 1 日或法律另行拨款允许向其他人支付之日，以较早者为准，规章届满。[31 USC §1324](https://uscode.house.gov/us/usc/t31/s1324/) · [Announcement 2026-1](https://www.irs.gov/pub/irs-drop/a-26-01.pdf) · [临时规章及理由](https://www.irs.gov/irb/2026-21_IRB) · [Schedule 5 说明](https://www.irs.gov/instructions/i8849s5)

假定 2025 年 12 月 31 日提取上述煤油，原税含储罐基金税共 **$1,220**，及时完整提交凭证且其他条件均满足。甲缴税、甲提货可退 **$1,220**。若甲缴税、乙提货，燃料仍可满足先前已纳税的条件，按该临时规章乙可领取 **$0**。现有 `payment6435` 采用后一支付口径，`samePersonPaidAndReported4081` 把身份、缴税和申报合为一个输入。该值为假时，须核查实际纳税人、同批燃料的缴税和抵退凭证，以及办理时是否另有拨款。模型中燃料资格项也同时归为未满足，不能据此断言原税从未缴纳。[§48.6435-1T(b)–(j) 及 §6430](https://www.irs.gov/irb/2026-21_IRB)

### 催征听证前收到欠税通知

§6330(c)(2)(B) 用“未收到法定欠税通知，或此前没有其他争议机会”的表述。规章 §301.6330-1(e)(3) 问答 E2 和 IRS 实务把“收到”限定为**收到时仍来得及向税务法院申请复核**。同笔税款已有这种机会，即使未行使，通常也不能在催征听证中再质疑基础税额。迟收通知又确无其他机会者，仍可就该税额提出争议。对适用欠税程序的税款，核定前单是获邀与 Appeals 会谈，无碍此项权利。前案已提出并审议、且当事人实质参与，另见 (c)(4)(A)。[§6330](https://uscode.house.gov/us/usc/t26/s6330/) · [§301.6330-1，问答 E2](https://www.ecfr.gov/current/title-26/section-301.6330-1) · [IRM 8.22.8](https://www.irs.gov/irm/part8/irm_08-022-008)

2025 年算例的基础债务为 **$25,000**。其余限制均排除时，`priorOpportunity=false`，`noticeReceived` 从假改真，就会失去听证中争议基础债务的途径。该输入应按上述可及时起诉的含义填写，送达时点有争议须核实。程序结论本身没有确定欠税金额。

### 家庭和医疗假最低覆盖天数随税年改变

对 2025 年开始的税年，§45S(c)(4) 旧文和 Notice 2018-71 要求在最低带薪假、支付比例及抵免额的计算中排除州或地方支付或强制提供的假期。P.L. 119-21 §70304 对 2025 年 12 月 31 日以后开始的税年改用 (c)(4)(A)、(B)，在衡量雇主提供的假期时计入，抵免金额仍排除。以全职雇员自愿带薪假一周、依法必须提供的另一周为例，满足其余要求时，最低两周的门槛在 2025 年未达到，2026 年可以达到。旧口径与新口径各有适用税年。[§45S 及新旧条文与生效注](https://uscode.house.gov/us/usc/t26/s45S/) · [Notice 2018-71](https://www.irs.gov/irb/2018-41_IRB)

## 加州个人所得、信托与住房

### RTC §§17301.3、17302　年中迁居者支付的赡养费

2022-12-31 签署的协议，付款符合加州沿用的旧 §215 条件。2025 年当居民期间付 4,000 美元，当非居民期间付 6,000 美元。扣赡养费前，加州 AGI 40,000 美元，全部来源 AGI 100,000 美元。按 §17302(a) 对全年统一乘以 40%，扣 4,000 美元。依 §17301.3(a) 和 Schedule CA (540NR) 第 19a 行，居民期间按全额、非居民期间按 40%，扣 6,400 美元。补充规则同时列示，FTB 申报说明采用后者。[加州 §17301.3](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17301.3.) · [加州 §17302](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17302.) · [Schedule CA (540NR) 第 19a 行](https://www.ftb.ca.gov/forms/2025/2025-540nr-ca-instructions.html)

2026 年 SB 1435 §23 明确适用旧联邦条文，§46 追溯至 2025 年开始的税年。2025-12-31 后签署，或旧协议在该日后明确选择适用新规则的修改，另按新制。上述按期间分配的差异仍须解释。`support_gap` 证明在本例 40% 的比例下，任意整美元付款的两种扣除额相差居民期付款的 60% 向下或向上取整。[SB 1435 §§23、46](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB1435) · [算例与期间计算](TaxLaw/ReviewIncomeCalifornia.lean)

Lean 证明　[forty_percent_support](LawConflictExamples.lean#L52) · [support_by_period](LawConflictExamples.lean#L57) · [support_gap](LawConflictExamples.lean#L66)

### RTC §17509.5、IRC §§530A、72(t)　儿童账户的附加税

仅涉及 2026 年起的税年。州法 (b) 指定用 2.5% 替换 IRC §530A(d)(2) 的税率。该联邦项规定允许分配如何扣除税基，找不到所称的税率。州法 (c) 又明确排除 §530A(d)(5)(C) 对返还超额供款的附加税。增长期内合规退还超额本金和对应净收入，`growth_year_transition` 证明 2025 年这项州规则未生效，2026 年起依 (c) 计算的这一项州附加税为零。[加州 §17509.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17509.5.) · [加州 SB 180 §6](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB180) · [联邦 P.L. 119-21 §70204](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm)

增长期结束后若发生 IRA 提前分配，先核实 §72(t) 和州 §17085。例中应税额 5,000 美元，2,000 美元另有例外，依这条独立依据计算为 75 美元。(b) 原拟替换哪项税仍待核定。[IRC §72](https://uscode.house.gov/us/usc/t26/s72/) · [加州 §17085](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17085.) · [分配类型与例外](TaxLaw/ReviewIncomeCalifornia.lean)

Lean 证明　[growth_year_transition](LawConflictExamples.lean#L91)

### RTC §§17742–17744　信托受益人权益不等时怎么分摊

2025 年，唯一受托人在州外，两名受益人都有确定权益。加州居民的一份占 25%，州外居民占 75%。§17744 同时提到人数和权益，命依 FTB 法规分配。州外净所得 100,000 美元，按 Form 541 Schedule G 第 1 行各栏说明的人数比计入 50,000 美元，按 18 CCR §17744 中最终会分给州内受益人的份额计入 25,000 美元。州内来源收入另全额计入。`trust_by_head_or_interest` 证明对任意州内金额和四的整数倍的州外金额，两种分配恰好相差州外金额的四分之一。[加州 §17742](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17742.) · [加州 §17744](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17744.) · [2025 Form 541，Schedule G](https://www.ftb.ca.gov/forms/2025/2025-541-booklet.html) · [18 CCR §17744](https://govt.westlaw.com/calregs/Document/IF3C5B5534C8311EC89E5000D3A7C4BC3?viewType=FullText)

若两名受托人中有一位在州内，先按 §17743 计 50,000 美元。余款再分所得，两个候选合计是 75,000 和 62,500 美元。§17744 法规中这段文字以受托人均为非居民为条件。第二个算例还须核实权益法可否用于混合受托人，以及每份所得最终如何分配。程序保留两个数。[加州 §17743](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17743.) · [申报程序与两组结果](TaxLaw/CheckTrustAllocation.lean)

Lean 证明　[trust_by_head_or_interest](LawConflictExamples.lean#L102)

### RTC §17042、IRC §§2、152　以未婚子女取得户主身份

设有同住的未婚合格子女，关系、年龄、住所和生活费均满足要求，子女只因 §152(b)(3) 所列国籍或居住地条件而无法作受抚养人，又没有其他合格亲属。§17042 引用 §2(b)。§2(b)(1)(A)(i) 对相关条件的排除针对已婚子女。IRS Pub. 501 表 4 支持联邦户主资格。加州 FTB 3532 则把国籍或居住地测试列在通用条件中。`unmarried_child_and_parent` 验证程序在资格完全取决于这名子女时返回待核。另有独立合格亲属时，可据其资格判断。[加州 §17042](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17042.) · [IRC §2](https://uscode.house.gov/us/usc/t26/s2/) · [Pub. 501 表 4](https://www.irs.gov/pub/irs-prior/p501--2025.pdf#page=10) · [FTB 3532](https://www.ftb.ca.gov/forms/2025/2025-3532-instructions.html) · [身份判断](TaxLaw/CheckStateIndividual.lean)

### RTC §17087(c)、IRC §105(h) 与 (i)　铁路病假津贴

州法按名称排除《铁路失业保险法》病假津贴，写作 IRC §105(h)。1986 年立法一度把 (i) 移到 (h)，1989 年又追溯恢复原状。2025 年 (i) 是铁路津贴，(h) 是自保医疗计划的歧视测试。FTB 明确这项法定津贴在加州免税，铁路公司自己支付的福利另判。模型保留原编号及相应提示。能否据旧字母排除自保计划的测试，仍需独立的州法依据。[加州 §17087](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17087.) · [联邦 §105 和 1986、1989 年编校注](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec105.htm) · [FTB Pub. 1005 第 4 页](https://www.ftb.ca.gov/forms/2025/2025-1005-publication.pdf#page=4) · [津贴规则](TaxLaw/BenefitsWithPriorPayment.lean)

### RTC §§17138.8、24308.10　住宅减灾补助能否追溯适用扩大的定义

SB 195 于 2026-09-18 生效。新版 (a) 列 2024 至 2030 年起算的税年，(b) 新增《公共资源法》§91510 的补助等项目。FTB 的施行分析把扩大的范围用于 2026 年起的税年。两种读法会改变个人和公司在 2025 年的排除额。例中业主取得 2,500 美元，只有新增计划符合。按 FTB 的年度处理可排除零元，若新定义追溯则可排除 2,500 美元。[加州 §17138.8](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17138.8.) · [加州 §24308.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24308.1.) · [SB 195](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB195) · [FTB 分析第 2 页](https://www.ftb.ca.gov/tax-pros/law/legislation/2025-2026/SB195-082826.pdf#page=2) · [2025 Form 4197](https://www.ftb.ca.gov/forms/2025/2025-4197-instructions.pdf)

(b)(1) 写 wildfire mitigation，(b)(3) 把 wildfire loss mitigation 定义为降低住宅或其物品的火灾风险。项目只符合较宽的描述时，模型还保留这项用词疑问。符合原项目、住宅、费用等条件的同额补助在两种读法下都可排除。[时间与用词的两个算例](TaxLaw/CheckWildfire.lean)

### RTC §§18036.5、18155.5、旧 §18038.5　替代小企业股票的成本

§18036.5 指向旧 §18038.5(b)(4)。在 AB 1412 §1 中，(b)(3) 明定将递延收益从替代股税基中减去，(b)(4) 涉及持有期和资格。程序按这两个事项分别处理。2012-12-31 卖出原股，2013-02-28 买入全部合格替代股，适用旧州法递延 55,000 美元，税基从 100,000 降至 45,000 美元。若晚一天买入，错过含出售日的 60 日期限，州税基为 100,000 美元。2025 年以 135,000 美元卖出时，分别确认 90,000 和 35,000 美元利得。应核对旧交易的适用版和递延记录。[加州 §18036.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18036.5.) · [加州 §18155.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18155.5.) · [2013 年 AB 1412](https://www.leginfo.ca.gov/pub/13-14/bill/asm/ab_1401-1450/ab_1412_bill_20131004_chaptered.htm)

### RTC §§18041.5(b)、24955(b)　保障性公寓出售的承诺期限

出售整项开发项目时，(a) 取 30 年与剩余联邦援助期限中的较长者。多数单元转成公寓后销售的 (b) 只写两者之一。若还剩 20 年援助、买方承诺 25 年，这笔公寓销售按较短期限可过、按较长期限不过。`condominium_commitment` 证明转换、过半和买方条件满足后，程序恰在承诺达到短期且低于长期时留待解释。递延还须核登记义务及两年内将全部收入再投资于州内合格住房等条件。[加州 §18041.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18041.5.) · [加州 §24955](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24955.) · [住房重投与期限](TaxLaw/AffordableHousing.lean)

Lean 证明　[condominium_commitment](LawConflictExamples.lean#L125)

## 加州专项基金、地方征税与税基

### RTC §§18748、18873　保护海岸基金还能否续列

专条取 FTB 在 9 月 1 日前对当年捐款额的估计，门槛为 20 万美元。2024 年 AB 178 降低门槛，同时把存续期延到 2032 年。通则 §18873 对 2017 年 1 月 2 日起新设或延期的基金规定 25 万美元实收门槛，并用优先适用的措辞。两条的观察日期和计量对象也有区别。[加州 §18748](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18748.) · [加州 §18873](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18873.) · [FTB 对 AB 178 的说明](https://www.ftb.ca.gov/tax-pros/law/legislation/2023-2024/AB178-082424.pdf)

合成预测为 225,000 加 24,999，共 249,999 美元，超过专条门槛。FTB 另列 2025 年实收 247,745 美元，低于通则门槛。FTB 仍列 2026 年该项基金。计算器同时给出两项判断，对终止效力保留 `conflict`。`coast_receipts_window` 证明若两条都代入同一个金额，结论不同恰在 200,000 至 249,999 美元。`coast_estimate_and_actual` 对照预测和实收。[FTB 历年门槛与实收](https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/protect-our-coasts-and-oceans.html) · [两项证明](LawConflictExamples.lean)

Lean 证明　[coast_receipts_window](LawConflictExamples.lean#L79) · [coast_estimate_and_actual](LawConflictExamples.lean#L85)

### RTC §18898(c)(1)　学用品捐款门槛的基年

印本把计算起点和调整结果都称为该日历年的最低捐款额。FTB 的序列支持从上一年起算。2024 年 257,750 美元增加 3.3%，按整美元取 266,256 美元。2025 年实收 479,871 美元，2026 年门槛列为 274,244 美元。程序对照年度表，保留重复年份文字及另核以后年度的要求。[加州 §18898](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18898.) · [FTB 门槛和实收](https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/school-supplies-for-homeless-children-fund.html)

### RTC §17307、IRC §162　非居民自雇医保扣除上限

州法写数字 (1)，自雇医保在联邦 (l)，即小写字母 L。按计划所属业务的州内劳动所得，本例上限为 3,000 美元。若保留联邦基数则为 10,000 美元。540NR 第 17 行分摊的金额为 1,200 美元，低于两个上限。模型同时检查两种上限，实际扣除额相同。[加州 §17307](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17307.) · [IRC §162](https://uscode.house.gov/us/usc/t26/s162/) · [Schedule CA (540NR) 第 17 行](https://www.ftb.ca.gov/forms/2025/2025-540nr-ca-instructions.html)

### RTC §17133、IRC §§1286、1272　免税债券拆分后的折价

加州援引 §1286(d) 的免税债券规定。联邦 2018 年把旧 (d) 移到 (c)，新 (d) 是定义，§1272 折价对应款也从 (d) 移到 (c)。模型保留加州条号，按旧、新年版的标题和整款文字核对。2025 年债券计息仍要核实发行人、免税条件、州的采纳日期和州内外来源。[加州 §17133](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17133.) · [IRC §1286](https://uscode.house.gov/us/usc/t26/s1286/) · [IRC §1272](https://uscode.house.gov/us/usc/t26/s1272/)

### RTC §17856、IRC §751(d)(3)　合伙权益出售中的存货

州法写明外国投资公司股票。联邦在 2004 年删除了这项，把旧 (d)(4) 关于合伙人直接持有时的分类改号为 (d)(3)。若货物只按合伙人直接持有才算存货，两种读法会改变普通所得和资本利得的分配。`exit-oldparagraph-goods` 返回待核，`unresolved_state` 证明联算在该条件下不能给出唯一金额。[加州 §17856](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17856.) · [IRC §751](https://uscode.house.gov/us/usc/t26/s751/)

### RTC §§23332.5、23183、23156、23332　公司解散与终税年

§23332.5 仍指向旧 §23183(d)，主清单中的 §23183 已无 (d)。程序保留旧引文，另用最终申报、备案、经营停止和解散日期计算。§23332(c) 的十二个月按不含申报周年日处理，§23156 的十二个月内解散按含周年日处理。两项规则的起点和所需行为不同。遇到周年日、延期、提前备案或闰日，还须核对相应法案及收件记录。[加州 §23332.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23332.5.) · [加州 §23183](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23183.) · [加州 §23156](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23156.) · [加州 §23332](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23332.) · [FTB Pub. 1038](https://www.ftb.ca.gov/forms/misc/1038.html)

### RTC §7204.2　航空航天承包商退税公式重复使用 T

公式 (7) 写作 `T = T × X`。按等式两端 T 是同一个数理解，X 不为 1 时金额只能是零。模型把左端读为分配给该区的退税额，右端 T 读为交通区系数。`district_scope` 的区税算例得 25,000 美元。地方税、自计使用税与已付税的路径分别判断。区税路径保留符号疑点。[加州 §7204.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7204.2.) · [CDTFA 法律指南](https://cdtfa.ca.gov/lawguides/vol1/ulsutl/7204-2.html) · [区税证明](TaxLaw/ReviewIncomeCalifornia.lean)

### RTC §36005(c)(7)　科研拨款累计上限要不要调价

年度拨款按加州物价变化调整，同时全期科研有 100 万美元的总上限。假定前序项目已获足额资金、议会已拨款、加州大学校董会同意接受，过去已拨 990,000 美元。物价累计上涨 1% 时，固定累计限额可再拨 10,000 美元，同步调整累计限额可再拨 20,000 美元。`first_tranche_is_continuous` 保留两种结果。[加州 §36005](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=36005.) · [年度和累计上限](TaxLaw/CheckFederalCaliforniaFund.lean)

### RTC §§7284.10、7284.12　地方食品税和代征合同

§7284.10 存在同号两版，(g) 分别定义食品税费和地方机构。§7284.12(f) 还规定在特定情况下中止代征合同。加州上诉法院在 Cultiva La Salud 案认定该处罚条款不可执行。`soda-ruling` 在判决适用时排除这一后果。若两版定义会产生不同结果且判决适用待定，程序停止该项计算。地方权限其余部分要另核。[加州 §7284.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7284.1.) · [加州 §7284.12](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7284.12.) · [加州上诉法院判决 C095486](https://law.justia.com/cases/california/court-of-appeal/2023/c095486.html) · [CDTFA 诉讼记录](https://www.cdtfa.ca.gov/legal/litigation-roster/2023-11-SUT-Roster.pdf#page=34)

### RTC §6591.5　销售税利息的近似系数

对适用年利率 10% 的 2025 年期间，模型用年利率除以 12 或 365，在计息后一次取整至美分。直接乘机关表中截短的小数，金额大或期数长时会出现分差。须分别核对适用期间、计息方式和机关通知所用精度。[加州 §6591.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6591.5.) · [CDTFA 利率表](https://cdtfa.ca.gov/dataportal/dataset.htm?url=InterestRates)

## 加州公司税、销售与使用税、保险税

### 亏损可抵前两年所得的日期与限额

RTC §§17276(c)(1)、24416(d)(1) 把“2018 年 12 月 31 日以后”和“2013 年 1 月 1 日以前”用 and 相连。若把两项同时加在一个起日上，区间为空。结合各自第 (2)、(3) 项、两条 .22、AB 91 及 2025 年两张税表，应按**两个禁用期间**理解。普通亏损只有起始于 2013–2018 年的税年可抵前两个税年的所得，最早抵至 2011 年。OTA 在 Albrecht 案第 3 页注 1 明确依 §17276(c)(1) 拒绝以 2019 年个人亏损回抵，该案无先例效力。`state_loss_2025_limits` 证明 2025 年普通亏损在余额有效时可回抵额为零，基本结转期为 20 年。[§17276(c)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17276.) · [§24416(d)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.) · [§17276.22](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17276.22.) · [§24416.22](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.22.) · [AB 91](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200AB91) · [FTB 法案分析，第 15–16 页](https://www.ftb.ca.gov/tax-pros/law/legislation/2019-2020/AB91.pdf#page=16) · [3805V](https://www.ftb.ca.gov/forms/2025/2025-3805v-instructions.html) · [3805Q](https://www.ftb.ca.gov/forms/2025/2025-3805q-instructions.html) · [Albrecht](https://ota.ca.gov/wp-content/uploads/sites/54/2022/11/220310015-Albrecht-SCP-Opinion-083122wm.pdf#page=3)

两条的第 (2) 项写明对“任何税年”回抵的上限，2013 年为 50%，2014 年为 75%。FTB 公司审计手册按两年**共用额度**。假设税年是完整日历年、未放弃回抵，且第二个目标年度有足够所得。2013 年亏损 $10,000，已抵 2011 年 $4,000，剩余可抵 2012 年的只有 $1,000。`lossCalendar` 自动扣除先前用额。在这个回抵问题里，`CheckFederalCaliforniaLoss.cap` 的 `unused` 须填可回抵额度余下的 $1,000。误填全部剩余亏损 $6,000，会算出上限 $5,000。如果全额误用，往后结转的亏损会少 $4,000，可能影响 2025 年余额。`carryback_after_first_claim` 和 `carryback_pool_for_2012` 核对这两条计算路径。手册另一例是 2014 年亏损 $8,000，可回抵 $6,000，2012 年吸收 $4,000 后，2013 年最多再用 $2,000。[FTB 多州审计手册第 8000 章，第 5 页](https://www.ftb.ca.gov/tax-pros/procedures/multistate-audit-technical-manual/chapter-8000.pdf#page=5)

Lean 证明　[state_loss_2025_limits](LawConflictExamples.lean#L542) · [carryback_after_first_claim](LawConflictExamples.lean#L548) · [carryback_pool_for_2012](LawConflictExamples.lean#L557)

### 公司亏损延期的起算日

2025 年 FTB 3805Q 网页说明把延长一年的亏损年度写成从 2026 年 1 月 1 日起、到同日之前，区间为空。RTC §24416.24(b)(1) 和 2025 年 Form 100 都从 **2025 年 1 月 1 日**起算。按日历年、普通亏损可结转 20 年，2025 年新亏损通常到 2045 年届满。若 2026 年暂停规则仍适用，且该批亏损至少有一部分原本可扣却因暂停而被拒，整批期限延至 2046 年。公司扣亏前所得达到 $1,000,000 后，还须核实更早的亏损是否已用尽当年可扣金额。合格灾损另算。Lean 的 `extension_for_2025` 采用法条日期。[§24416.24](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.24.) · [3805Q 暂停说明](https://www.ftb.ca.gov/forms/2025/2025-3805q-instructions.html) · [Form 100](https://www.ftb.ca.gov/forms/2025/2025-100-booklet.html) · [FTB Legal Ruling 2011-04，情形 1](https://www.ftb.ca.gov/tax-pros/law/legal-rulings/2011-04.pdf#page=2)

### 停权公司跨年复权前是否必须先缴最低税

假设普通 C 公司依 §23301 停权，2025 年按 §23305 申请跨年复权，往年欠款已清，最低税为 $800。§23282(a) 第二句把先缴最低税列为发证条件，未写截止日。第一句所引的开业规则有历史时限，(b) 对 1972–1999 年重述先缴条件，(c) 对 2000 年以后只规定按复权当年净所得计税并设最低额。FTB 征收手册要求催缴当期到期预估税，同时允许先复权。手册没有专门解释 (a) 的先缴款与当期预估税是否相同。模型 `later_revival_records_both_sources` 算出全年税 $8,840，将 $800 是否须在发证前缴清列为待核，避免把一笔预缴重复计为税额。[§23282](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23282.) · [§23222(b)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23222.) · [§23305](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23305.) · [FTB 征收手册，第 54 页](https://www.ftb.ca.gov/tax-pros/procedures/collection-procedure-manual/cpm_pcss.pdf#page=54)

### 免税信托的无关业务所得适用哪档替代性最低税

2025 年，§23731(b) 的免税信托有加州来源的无关业务所得。§23455(a)(3)、(d) 明列这类信托，1997 年起税率为 6.65%。§23731(b) 的常规税指向个人所得税规则，FTB Form 109 又要求信托用 Schedule P (541) 算最低税，该表第 III 部第 8 行与 §17062(b)(3)(A)(iv) 均用 7%。两套计算扣除各自免税额后，若税基同为 $600,000，暂定最低税分别为 $39,900 和 $42,000。实际加税还要分别减去常规税并以零为下限。模型 `even_identical_bases_produce_different_tax` 保留两数，适用税率待核。§23731(a) 的营业信托另按公司规则判断。[§23731](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23731.) · [§23455](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23455.) · [§17062](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17062.) · [Form 109](https://www.ftb.ca.gov/forms/2025/2025-109-booklet.html) · [Schedule P (541)](https://www.ftb.ca.gov/forms/2025/2025-541-p.pdf#page=2)

### 政府减灾收购与替代土地的计税基础

RTC §24949.5(c)、(d) 仍把 IRC §1033(j) 称为微波设施迁移，把 (k) 称为政府减灾收购。2014 年联邦法删除旧 (j)，将 (k) 移至 (j)，原 (l) 移至 (k)。2025 年加州接轨的联邦版本已经改号。州法同时援引两个字母款，符合 Stafford Act 或 National Flood Insurance Act 的政府减灾收购仍可按非自愿处置处理。旧迁移交易影响以后税负的，另核联邦保留条款。模型 `renumbering_preserves_mitigation` 验证改号前后都有减灾规则。[§24949.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24949.5.) · [加州 2025 年接轨法](https://www.ftb.ca.gov/tax-pros/law/legislation/2025-2026/SB711-FINAL.pdf#page=1) · [公法 113-295 §221(a)(77)、(b)](https://www.govinfo.gov/content/pkg/PLAW-113publ295/html/PLAW-113publ295.htm) · [IRC §1033](https://uscode.house.gov/us/usc/t26/s1033/)

替代资产的州计税基础仍有疑问。§24944 处理 1952 年以后的现金处置，(a)(2) 在判断是否“购买”时暂不计 §24947 的调整。§24947(c) 引入联邦扣减递延收益的规则时，却把适用对象改成仅涵盖 1953 年以前现金处置的 §24943(b)。公司 2025 年售地得 $300,000，原基础 $200,000，及时花 $280,000 直接购买合格替代土地并选择递延，两地均确认 $20,000、递延 $80,000。联邦基础为 $200,000。州内若按 §24912 成本计算为 $280,000，若作递延调整为 $200,000。FTB Legal Ruling 409 处理多州分摊的财产因子，未直接裁定此处的州基础。模型 `MitigationSale.terms` 列出两数，`replacement_land_basis_candidates` 核对上述金额，`basis_gap` 证明差额恰等于递延收益。[§24912](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24912.) · [§24943](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24943.) · [§24944](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24944.) · [§24947](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24947.) · [FTB Legal Ruling 409](https://www.ftb.ca.gov/tax-pros/law/legal-rulings/1977-409.html)

Lean 证明　[replacement_land_basis_candidates](LawConflictExamples.lean#L523)

### Woolsey 山火和解款的凭证义务

公司税 §24309.1(a)、(b)(1)–(2) 对 2017 年 Thomas 和 2018 年 Woolsey 两起山火都允许排除合格 Edison 和解款。(b)(3) 定义须应 FTB 要求出具凭证的付款方时，却只引 Thomas 的 (A)、(B)。个人税 §17138.6 和 FTB 对 SB 1246 的分析均覆盖两起。2025 年 Woolsey 的公司受款人在列举县内有房产或营业场所、已支付并发生费用，如同时满足 §24309.2 的灾害声明及受损地区等条件，付款方仍须应 FTB 或合格受款人要求提供记录。若只满足旧条，付款方的义务待核。模型 `edison_and_general_overlap` 对照 2020 年与 2025 年，款项只排除一次。[§24309.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24309.1.) · [§17138.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17138.6.) · [§24309.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24309.2.) · [FTB 法案分析，第 1–2 页](https://www.ftb.ca.gov/tax-pros/law/legislation/2021-2022/SB1246-FINAL.pdf#page=1)

### 保育捐赠的公共利益和历史保护条件

州 §24357.7(c)(3) 把“显著公共利益”写在政府政策项，把历史保护列在开放空间项下。IRC §170(h)(4)(A) 对公众观景和政策两项均要求显著公共利益，历史保护则单列。两种读法即使对受赠方资格没有争议，也会影响 2025 年公司所得扣除。模型 `exterior_and_protected_purpose` 设向合格政府机构捐赠供公众观景的开放空间权益，欠缺显著公共利益。按州条文的分项结构，当年扣除上限 $5,600，按联邦分项结构为零。对不属于开放空间的合格历史建筑，保护目的的判断方向相反。州内能否采用联邦分项结构待核。[§24357.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24357.7.) · [§24357](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24357.) · [IRC §170(h)](https://uscode.house.gov/us/usc/t26/s170/)

### 电影抵免旧表列九年，新法追溯延长

2025 年 FTB 3541 把 2.0、3.0 普通项目的结转列为九年。2026 年 SB 186 明定从 2025 年 1 月 1 日起可结转至第 15 个税年，旧期限已过的批次也在内。第 10–15 年实际抵税须满足 4.0 参与条件，核查本人及法定关联方当年的未发证分配额或当年发证记录。模型 `short_year_and_affiliate` 中，2016 年批次因短税年在 2025 年进入第 10 年，尚余 $6,000。关联公司满足条件，集团本年限额余 $2,000，可用 $2,000、结转 $4,000。仅凭旧表会把该批判为已过期。若历年都是完整日历年，2025 年才是第 9 年。3.0 摄影棚的 (k) 项仍为九年。因总额限制另获顺延至第 15 年之后时，参与要求待核。[2025 年 FTB 3541](https://www.ftb.ca.gov/forms/2025/2025-3541-instructions.html) · [SB 186 §§3–4、8–9](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB186) · [§23695(c)(11)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23695.) · [§23698(c)(11)、(k)(11)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.) · [§23036.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23036.4.)

### 免费回填料的运输费

§§6011(c)(8)、6012(c)(8) 的排除条件是运费单列且合理，或全部对价都是运输费。CDTFA 规章 1628(c) 还要求单列，并对免费材料限制自运的合理运费或第三方实际成本。假设 2025 年卖方把免费回填土从开挖处自运到买方指定地点，到货转移所有权，单列运费 $300，合理费用 $200。按法条第二种条件，`GoodsLaw.omitted` 排除全部 $300。按规章 (c)(2) 无法据此全额排除，(c)(1) 至多支持 $200。`free_fill_price_and_receipts` 证明按法条计算的销售总收入和使用税购买价均为零，按该规章上限至少有 $100 计入税基。实际可排除金额待核。[§6011](https://cdtfa.ca.gov/lawguides/vol1/sutl/6011.html) · [§6012](https://cdtfa.ca.gov/lawguides/vol1/sutl/6012.html) · [规章 1628(c)](https://cdtfa.ca.gov/lawguides/vol1/sutr/1628.html)

Lean 证明　[free_fill_price_and_receipts](LawConflictExamples.lean#L511)

### 已收未缴税款的小额例外

§6597(c) 限于 §§6481、6511、6536 所在三节的核定。规章 1703(c)(3)(D) 和 CDTFA 审计手册仍列月均 $1,000 或期间税负的 5%。依 §6597(a)(2)、(d)，**2025 年 1 月 1 日起作出的核定**改用月均 $1,500 或该期间已收款所对应税负的 25%。比较欠缴总额时，门槛取 $1,500 × 期间月数与上述税负 × 25% 中较高的一项，等于门槛也免罚。假设卖方 2024 年 12 月知情收取 $10,000、少缴 $2,000，2025 年作出核定，且无其他免罚事由。沿用旧门槛会加罚 $800，按新法为零。`retained_sales_2025_amounts` 调用 `Merchants.fine` 核对这笔款项。少缴额为 $2,500 时仍免罚，增加一美分后按全额的 40% 算，取最近美分为 $1,000。`retained_sales_new_exemptions` 证明新增小额例外恰好覆盖高于旧门槛、至多等于新门槛的金额。超过门槛时还要核查合理事由或不可控情形、通常注意义务及有无故意疏忽，符合条件应予减免。[§6597 及修法记录](https://cdtfa.ca.gov/lawguides/vol1/sutl/6597.html) · [规章 1703](https://cdtfa.ca.gov/lawguides/vol1/sutr/1703.html) · [审计手册，第 43 页](https://cdtfa.ca.gov/taxes-and-fees/manuals/am-05.pdf#page=43) · [规章修订计划](https://cdtfa.ca.gov/taxes-and-fees/rulemaking-calendar.htm)

Lean 证明　[retained_sales_small_preserved](LawConflictExamples.lean#L474) · [retained_sales_new_exemptions](LawConflictExamples.lean#L481) · [retained_sales_2025_amounts](LawConflictExamples.lean#L495)

### 销售税少报与漏报的罚金能否相加

- **已申报。** §§6484、6485 分别按整笔核定缺额加罚 10% 和 25%，任一部分存在对应过错即可触发。CDTFA 系统在同一审计期间不同时加这两罚，申报行为中途改变的分案处理。欺诈或逃税须有清晰且令人信服的证据。首次审计且无法排除善意合理误报时，通常免加过失罚。模型 `same_sales_period` 对同一期间已证实欺诈的取 25%。在 $8,900 缺额中，即使只有一美分涉及欺诈，罚款也是 $2,225。[§6484](https://cdtfa.ca.gov/lawguides/vol1/sutl/6484.html) · [§6485](https://cdtfa.ca.gov/lawguides/vol1/sutl/6485.html) · [规章 1703(c)(3)](https://cdtfa.ca.gov/lawguides/vol1/sutr/1703.html) · [审计手册 §0511.00](https://cdtfa.ca.gov/taxes-and-fees/manuals/am-05.pdf#page=49)
- **未申报。** §6514 明定因欺诈或逃税而漏报的，在 §6511 的 10% 外再加 25%，额外罚以不含罚金的应付金额为基数。若两项基数均为 $8,900，未获减免时共 $3,115。模型 `nonfilingBill` 单列基础罚与额外罚。[§6511](https://cdtfa.ca.gov/lawguides/vol1/sutl/6511.html) · [§6514](https://cdtfa.ca.gov/lawguides/vol1/sutl/6514.html)
- **同时涉及无证经营或已收未缴。** 依 CDTFA 口径，同一系列行为及期间，§7155 的 50% 与 §§6485、6514 的 25% 择一。§7155 要求为逃税而明知仍未在首份报表到期前取得有效许可。无证经营期间月均计税基数不超过 $1,000，或车船飞机的相关税额已适用 §6485.1 或 §6514.1 时，有法定例外。§6597 的 40% 也不与同一月或季度已适当核定的过失、欺诈或逃税罚重复。§6511 漏报罚可与 §7155 或 §6597 适当并罚，各用其自身基数。`salesAssessment` 与 `nonfilingBill` 只处理前两项普通路径，涉其他罚款须另核。[§7155](https://cdtfa.ca.gov/lawguides/vol1/sutl/7155.html) · [审计手册 §0511.00](https://cdtfa.ca.gov/taxes-and-fees/manuals/am-05.pdf#page=49) · [法律意见 320.0133，第 2 页](https://cdtfa.ca.gov/lawguides/annotations/320-0133.pdf#page=2)

### 保险税少报中混有欺诈的部分

§12422 审查已报税额发现缺额，依书面建议核定后，§12634 对过失或故意无视规则但无欺诈意图的情形加罚 10%。§12635 对任何部分由欺诈造成的缺额明定另加 25%。若 2025 年 $100 缺额中一美分出于欺诈，其余出于过失，“无欺诈意图”是针对过失部分还是整笔缺额，会使罚金合计为 $35 或 $25。模型 `insuranceCharges` 列出分项，`insuranceTotal` 对该混合情形保留总额待核。[§12422](https://cdtfa.ca.gov/lawguides/vol4/tinsl/tinsl-12422.html) · [§§12634–12635](https://cdtfa.ca.gov/lawguides/vol4/tinsl/tinsl-ch5-all.html)

若根本未申报，依 §12423 估算并核定，则 §12633 的 10% 没有上述意图条件。相同金额且证实欺诈时，未获减免合计 $35。§12636 对保险人要求具结事实、合理原因且超出控制、已尽通常注意且无故意疏忽，由主管机关裁量。该条列明 §12633 可减免，未列 §§12634、12635。模型 `insurance_fraud_on_estimate` 和 `insurance_relief_scope` 保留此区别。[§12423](https://cdtfa.ca.gov/lawguides/vol4/tinsl/tinsl-12423.html) · [§§12633–12636](https://cdtfa.ca.gov/lawguides/vol4/tinsl/tinsl-ch5-all.html)

## 加州公司税与抵免的款项引用

下列 23 处引用见于 10 个法条版本的 21 段。编号 `#` 从正文第 0 段算起。个人与公司并列时，段号也按这个顺序列出。历史文本能说明某个编号原来指什么。2025 年仍须分别核实该事项的实体规则和机关权限。

### 合并申报与转让定价罚款

**§19164(a)(2)(C)，#6。** 计算 IRC §6662(e) 的集团项目时，加州改用依 §§25101、25110 应合并申报的实体，并要求 §25110(a)(4)、(6) 的成员仅按纳入合并申报的部分计算。2006 年 SB 663 把修订前后的 §25110 写在同一法案中。旧 (4) 涉及美国来源所得与分摊因素，旧 (6) 涉及受控外国公司（CFC）的部分纳入。旧制度限于 2006 年 1 月 1 日前作出的特定选择，该版于 2014 年 1 月 1 日废止。现行 (4) 规定由 FTB 协调两类纳入，(6) 已缺项。[§19164](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19164.)、[SB 663 §§1–2，第 2 页起](https://www.leginfo.ca.gov/pub/05-06/bill/sen/sb_0651-0700/sb_663_bill_20060508_chaptered.pdf#page=2)

2025 年选择按水岸规则（water’s-edge）合并申报时，先判断 §25110(a)(1) 的全额纳入。其余成员依 (a)(2)(A)(i) 计入美国来源部分，依 (ii) 按 CFC 当年 Subpart F 所得与当年盈余及利润之比计入，上限为 1。两项可同时适用，重合部分只计一次，并受 (a)(3) 的全球合并范围限制。§9 的修法援引通则、法案新旧对照和 Form 100W 均支持这两类实体的部分纳入。2026 年 SB 1435 对 2025 年全额纳入范围的修订也未恢复 (6)。就**罚款门槛**而言，尚未查到将 §19164 的旧号明确替换为 (a)(2)(A)(i)、(ii) 的订正。[§9](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9.)、[§25110](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=25110.)、[2025 Form 100W 说明](https://www.ftb.ca.gov/forms/2025/2025-100w-booklet.html)、[SB 1435 §§45–46、48](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB1435)

例如，只看 IRC §6662(e)(1)(B)(ii) 的净调整测试。若剔除法定例外后的净调整为 400 万美元，部分纳入下集团总收入为 3,000 万美元，则超过 300 万美元门槛。若全额纳入为 6,000 万美元，则未超过 500 万美元门槛。最终罚款还取决于少缴税额、其他测试和免责。这个条件算例保留两个输入口径，未裁定哪一个具有约束力。[IRC §6662(e)](https://uscode.house.gov/us/usc/t26/s6662/)、[26 CFR §1.6662-6](https://www.ecfr.gov/current/title-26/section-1.6662-6)

### 通勤设施折旧与历史建筑修复收费

**§24343.5(a)(8)，#8。** 雇主为鼓励员工拼车、骑车或步行通勤而改造设施，法条明定可按 36 个月折旧，优先于本条 (c)。2000 年 AB 1843 §123 的颁布稿与现行正文均只列 (a)、(b)，(c) 原拟排除哪项限制仍待核。2025 年的 `commuteDeduction` 按明列期间计算。自行车架成本 3,600 美元，已计 30 个月，本年使用 12 个月，则本年计余下 6 个月，共 600 美元。[§24343.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24343.5.)、[AB 1843 §123，第 181 页起](https://www.leginfo.ca.gov/pub/99-00/bill/asm/ab_1801-1850/ab_1843_bill_20000929_chaptered.pdf#page=181)、[州立法分析办公室的折旧说明](https://lao.ca.gov/1999/tax_expenditure_299/tep_299_incometax3.html)

**§§17053.91(n)、23691(n)，#53、#44，共四处。** 两条分别援引本条和对方的 (g)(4)、(5) 及 (h)，允许在合理行政成本内收费。2025 年两次修订后的 (g) 均止于 (4)。历史保护办公室（OHP）依 (g)(4) 建立审批程序，抵免分配委员会（CTCAC）依 (h) 分配、发证和报告。个人条款另有 (h)(5) 的住宅抵免追回手续，已包含在 (h) 内。两部规章列有实际收费标准，单凭缺失的 (g)(5) 能否另收一项费用仍待核。[2025 年 SB 132 §§9、18](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB132)、[2025 年 SB 711 §§4、84](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB711)、[§17053.91](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.91.)、[§23691](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23691.)

例如，2025 年用于创收的修复项目，申报和最终核实的合格支出均为 10 万美元，实际获配 2 万美元。按公布的收费表，OHP 收 1,000 美元，CTCAC 收申请费 1,000 美元和分配额的 2% 即 400 美元，合计 2,400 美元。修复抵免入口计算税额，行政收费须另行核算。[OHP 收费表，第 15 页](https://ohp.parks.ca.gov/pages/1074/files/2024-1002-01SR%20-%20Approval%20Rem.pdf#page=15)、[CTCAC 规章，第 2–3 页](https://www.treasurer.ca.gov/ctcac/programreg/2024/rehab.pdf#page=2)

### 电影抵免 2.0 和 3.0

**§§17053.95(e)(1)(B)、23695(e)(1)(B)，#104、#113。** 2014 年 AB 1839 原稿已经要求州长商业与经济发展办公室（GO-Biz）预先批准界定合理事由的拟议规章及实质修订，却指向缺失的 (d)(2)(E)。定义实际在 (D)，须由纳税人举证、州电影委员会（CFC）认定发生了无法预见且超出控制的情形。(B)、(C) 直接规定免责。缺号涉及规章审批的引文，减额与免责条件有独立明文。[AB 1839，第 13–14、33–34 页](https://www.leginfo.ca.gov/pub/13-14/bill/asm/ab_1801-1850/ab_1839_bill_20140918_chaptered.pdf#page=13)、[§17053.95](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.95.)、[§23695](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23695.)

发证时，`jobsPenalty` 比较最终与申请时的就业比率。未获免责时，非独立制作降幅**超过** 10% 按降幅削减，超过 20% 还须从认定日起至少一年拒收该纳税人及其受控集团成员的申请。独立电影降幅超过 30%，按降幅削减并另减原可抵额的 10%。正好达到对应界点时，该项后果尚未触发。2025 年使用既往发证项目的余额，结转额另依有效期间、证书及实际使用额计算。[CFC 2.0 指引，第 18 页](https://cdn.film.ca.gov/wp-content/uploads/2023/11/Program-2-Guidelines.pdf#page=18)

**§§17053.98(h)(2)(A)(iii)、23698(h)(2)(A)(iii)，#182、#191。** 2018 年 SB 878 的 (g)(2)(A)(x) 是高管签署的选址声明，(xii) 是特定岗位的人口统计资料，(xiii) 是自愿扩大女性及少数族群代表性计划的摘要。2025 年 AB 1138 中三者依次位于 (viii)、(x)、(xi)。(xii) 已成为其他相关资料，(xiii) 缺项，(xi) 内的签字人仍指向 (x)。CFC 年度公开义务明列按制作项目汇总多元化资料及汇总自愿计划，其余申请资料受 (h)(2)(B) 保密规则约束。历史对照支持报告内容与签字人身份，旧号本身不能扩大公开范围。[2018 年 SB 878，第 13、29 页](https://cdn.film.ca.gov/wp-content/uploads/2020/10/20170SB878_96-1.pdf#page=13)、[2025 年 AB 1138 §§1、4](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260AB1138)、[§17053.98](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.)、[§23698](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.)

### 电影抵免 4.0

§§17053.98.1、23698.1 自 2025 税年起适用，通常以发证税年为准，最早为 2025 年 7 月 1 日。以下 13 处引文已见于 2025 年 7 月 3 日颁布的 AB 1138，2026 年 SB 186 所载版本也保留这些编号。[AB 1138 §§2、5](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260AB1138)、[SB 186 §§5、10](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB186)、[§17053.98.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.1.)、[§23698.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.1.)

- **工资与福利，(b)(6)(B)，#32、#32。** 防止重复计费的条款援引 (b)(21)(A)(i)。在 3.0，(21) 定义合格工资。在 4.0，(21) 定义视觉特效，合格工资移至 (22)。(22)(A)(i) 列明应扣缴的合格工资，(ii) 只计可归属的福利。`includedScreenWages` 将工资与养老金、健康等福利相加，须分别录入互不重叠的数额。重复录入会抬高抵免基数及就业比率。[CFC 4.0 支出表，第 6 页起](https://film.ca.gov/wp-content/uploads/2025/10/Program4.0QEC.pdf#page=6)
- **大型竞赛节目，(b)(19)(D)，#69、#69。** 真人秀排除条款所援引的 (A)(ix) 缺项。(A)(viii) 明列在州内制作、每集制作预算至少 100 万美元的大型竞赛节目，排除传统真人秀、游戏、谈话和跟拍纪实节目。CFC 2025 指引也列此类竞赛。适用 `expandedScreen` 的项目仍需核实节目类型及州内拍摄日数或预算占比等条件。是否属于被排除的节目类型有争议时，预算达标本身不能解决分类。[CFC 4.0 指引，第 5 页](https://film.ca.gov/wp-content/uploads/2025/08/4.0-Program-Guidelines-1.pdf#page=5)
- **申请及公开，(g)(2)(A)(ix)，#144、#154 和 (h)(2)(A)(iii)，#220、#230。** 适用时，申请人应说明自愿扩大代表性的计划及宣传办法，签署声明的高管在 CFC 需要并提出要求时补充资料。所引 (xi) 缺项，选址声明及签字人在 (vii)。CFC 年度公开自愿计划汇总所引 (xiii) 也缺项，对应内容见 (ix)。领取额外 4% 的多元化工作计划另受 (g)(3)(D) 的提交、达标或善意努力要求约束。该 4% 的基数为已分配额。[§23698.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.1.)
- **电视剧续季，(i)(2)(A)，#230、#240 和 (i)(2)(C)，#236、#246。** 两处都指向缺失的 (g)(2)(D)(v)。3.0 的同号规定续季，4.0 相应规定在 (iv)(I) 至 (V)，大写 (V) 只列额度短缺时的调整。迁入剧集首季的类别占年度分配额的 15%，后续归入 40% 加适用的上年未用额度的类别。CFC 通常可调拨某类别最多 30% 的资金，续季短缺另有按序调整的权限。前季主体拍摄完成后 18 个月内未申请，将丧失续季保证并须重新申请。类别资金比例不能直接乘以项目成本求抵免。项目入口以实际分配及证书为限，未模拟 CFC 跨类别调拨。[CFC 4.0 指引，第 6–7 页](https://film.ca.gov/wp-content/uploads/2025/08/4.0-Program-Guidelines-1.pdf#page=6)、[§23698](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.)、[§23698.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.1.)
- **绩效比较，仅 §17053.98.1(l)(2)(G)，#271。** 所引第 (1) 至 (6) 项与本款层级不符。相邻 (l)(2)(A) 至 (F) 恰列申请项目数量和类型、申请额、分配额、认证额、预算岗位数及迁入项目数。(H) 另列申请退税的金额。(l)(3) 要求州立法分析办公室最迟于 2028 年 5 月 1 日向议会有关委员会及公众提交评估，并另指向 (a) 的指标。列举的指标并非穷尽，比较范围仍待澄清。这项机关报告义务本身没有规定 2025 年个别纳税人的减额或罚款。[§17053.98.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.1.)

## 加州同一案件的罚款或资格

### 烟草漏报的 25% 附加罚，RTC §§30183、30221、30224、30282

2025 年，§30183 要求依 §30108 代征税款的分销商，就香烟数量交 `report`，就其他烟草产品批发成本交 `return`。分销商自身的申报另见 §§30181、30182。§30221 的 10% 估补罚涵盖两者。§30224 的欺诈或故意逃税加罚只写 `report`。1989 年修法曾在 §30221 两处补上 `or return`。CDTFA 审计手册例 3 同时列香烟和烟草产品，称漏交 `return` 可并罚。设核定税额 $8,900，应持牌却无牌且欺诈，无减免。无牌罚 $2,225 加估补罚 $890 共 $3,115。漏交 `report` 时再加 $2,225，共 $5,340。若仅漏交法定 `return`，模型另列这 $2,225 为有待解释的金额。§30282(a) 可酌免的清单含 §30221，适用文字却只写逾期报告或付款，单纯逾期交 `return` 的减免也需核实。清单未列 §30224。[§30181](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30181.html) · [§30182](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30182.html) · [§30183](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30183.html) · [§30211](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30211.html) · [§30221 及沿革](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30221.html) · [§30224](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30224.html) · [§30282](https://cdtfa.ca.gov/lawguides/vol3/ctptl/ctptl-30282.html) · [审计手册 §0511.05 例 3](https://cdtfa.ca.gov/taxes-and-fees/manuals/am-05.pdf#page=52)

### 使用燃料税的欺诈罚能否酌免，RTC §§8735、8801、8804、8877

2025 年适用的 §8877(a) 只列 §§8760、8801、8854、8876。CDTFA 审计手册例 4 却在 §8804 的 25% 欺诈罚旁也注明可据 §8877 减免。供应商在有关章节按使用者处理。例中无证、逃税、漏报，税 $5,000，估补罚 $500、欺诈罚 $1,250。模型列减免前合计 $1,750。即使能就逾期证明合理事由、不可控原因、通常注意及无故意疏忽，仍需查明减免 $1,250 的授权。手册该例本身也未认定具备减免事实。[§8735](https://cdtfa.ca.gov/lawguides/vol3/uftl/uftl-8735.html) · [§8804](https://cdtfa.ca.gov/lawguides/vol3/uftl/uftl-8804.html) · [§8877](https://cdtfa.ca.gov/lawguides/vol3/uftl/uftl-8877.html) · [审计手册 §0511.05 例 4](https://cdtfa.ca.gov/taxes-and-fees/manuals/am-05.pdf#page=53)

## 加州房产税申请与分配

### 10 月 1 日当天提出缓缴申请，RTC §§20622、20630.5、20639.8、20640.8

普通住宅、合作住房、预制住宅和占有权益四条都写 10 月 1 日之后。州主计长 2025–26 财年申请包明确从 2025-10-01 受理并依次处理，常规截止日为 2026-02-10。以首日为申报日时，差别会影响及时性与资金用尽前的受理顺序。模型单列 `instructionsDiffer`，保留实际邮戳、收件及受理记录。2026–27 财年官网也把 10 月 1 日列为首日。[§20622](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20622.) · [§20630.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20630.5.) · [§20639.8](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20639.8.) · [§20640.8](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20640.8.) · [2025–26 申请包第 5 页](https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf#page=5) · [主计长公布的受理期](https://www.sco.ca.gov/ardtax_prop_tax_postponement.html)

Lean 证明　[postponement_filing_edges](LawConflictExamples.lean#L630)

### 缓缴申请后才符合残障标准，RTC §§20505(b)、20621(a)、20627、20640.3(c)

条文允许申请时或该财年 2 月 10 日符合标准。州主计长 2025–26 申请说明只列申请时。设申请人到 2025-12-31 仍未满 62 岁，无视障，提交时未达残障标准，2026-02-10 已符合。模型依条文认可这项身份条件。按申请清单则可能需补件或重新申请。仍须核实法定残障、证明取得日，以及补件是否影响受理顺序。[§20505](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20505.) · [§20621](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20621.) · [§20627](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20627.) · [§20640.3](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20640.3.) · [主计长申请包第 7–9 页](https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf#page=7)

Lean 证明　[postponement_february_disability](LawConflictExamples.lean#L641)

### 住宅净值门槛的款号，RTC §§20621(f)、20583

2025–26 财年，§20621(f)(1) 要求提供留置权等文件以核 40% 净值，却指向 §20583(b)(1) 的分期售地合同买受人。§20583(e)(1) 才独立规定每次申请须达到 40% 净值，并列税用全值和主计长认可的市值两条途径。模型依据后者核资格，保留原引文。按 §20621(f)(2)，实际取证费用至多 $50 抵减当年留置金额，给税务机关的付款面额照付。[§20621](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20621.) · [§20583](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20583.) · [主计长申请说明](https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf#page=7)

### 58 县合计多 $2，RTC §97.71(a)

2004–05、2005–06 两个财年，每年按 (a)(1) 县别表求和得 $350,000,002，(a)(2) 指定同一组县合计 $350,000,000。两项要求逐美元无法同时满足。模型逐县照表，另列总额差 $2，(b) 的城市分配另算。2025 年追溯旧分配时，调整由哪个县承担须查主计长及县审计官的原始分配账。[§97.71 原表与总额](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.71.)

### 灾害减收补拨取哪个财年，RTC §§195.128–195.133

2007 年公告所涉七县灾害与 Riverside 风灾分别立项。县申报估计的减收都属 2008–09 财年。§§195.130(a)、195.133(a) 要求截至 2009-06-30 清算多拨款，补拨句却用“紧接在前的财年”。按清算时点读是 2007–08，按原项目读是 2008–09。两年损失不同会改变州应补多少。模型分别列两年的合格减收，补拨按 2007–08 年试算，须结合原拨款、实际清算日及双方付款核账。2025 年只涉及旧账。[七县估计](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.128.) · [七县清算](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.130.) · [Riverside 估计](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.131.) · [Riverside 清算](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=195.133.)

## 加州申报期限、税额与利息

### 预扣信息表跨年补报，RTC §19183

(h) 把修法门槛定在 2026-01-01 起**应报**的信息表。FTB 1016 和 1017 却按**实际提交**年份列档。无免责时，一张 2025-12-22 到期、2026-01-07 才交的房地产预扣表 593，分别计 $40 和 $60。普通计算按应报年，专项比较同时保留两个金额。州法 (b)(2) 另把 IRC §6041A(b)、(e) 的引文定位于 §6722(c)，实际在 §6722(e)(2)(A)。州法 (d)(2)(B)、(d)(3)(B) 已分别排除对应凭证，不能据这处错位把所有小额纠错宽免一并取消。[§19183](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19183.) · [SB 711 §71](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB711) · [FTB 1016](https://www.ftb.ca.gov/forms/misc/1016.html) · [FTB 1017](https://www.ftb.ca.gov/forms/misc/1017.html) · [IRC §6722](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap68.pdf#page=86)

Lean 证明　[withholding_due_year](LawConflictExamples.lean#L595)

### 同一年补报也可能跨档，RTC §19183(a)、IRC §6721(b)

无免责且逾期超过 30 日，联邦一般规则的中档截止日是到期当年的 8 月 1 日，联邦实施条例还对特定到期日以外的信息表排除中档。加州 2025 年表 593、592 和 592-PTE 说明则写逾期 6 个月以内。假设表 593 在 2025-08-20 到期，10 月 10 日交。普通计算按固定截止日得 $130，房地产专用计算按 6 个月得 $80。FTB 1016 的故意违规段落还跳过了 2025 年。该年表 593 说明和 FTB 1024 明列 $330 起罚。案卷须核具体表种、收件方、是否故意违规和加州对联邦条例的采纳范围。[§19183](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19183.) · [IRC §6721](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap68-subchapB-partII-sec6721.pdf) · [26 CFR §301.6721-1(b)(6)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6721-1.pdf#page=3) · [表 593](https://www.ftb.ca.gov/forms/2025/2025-593-instructions.html) · [表 592](https://www.ftb.ca.gov/forms/2025/2025-592-instructions.html) · [表 592-PTE](https://www.ftb.ca.gov/forms/2025/2025-592-pte-instructions.html) · [FTB 1016](https://www.ftb.ca.gov/forms/misc/1016.html) · [FTB 1024](https://www.ftb.ca.gov/forms/misc/1024.html)

Lean 证明　[withholding_august_cutoff](LawConflictExamples.lean#L586)

### 跨境公司信息罚，RTC §19141.5、IRC §§6038A、6038C

从 2025 年开始的税年，州法 (a)(3) 明订将 §6038A(d) 的 $25,000 换成 $10,000。FTB 1024 的 2026 年 1 月网页在两类公司下都列 $25,000。其 PDF 在两项下都列 $10,000，但版次是 2012 年 10 月。受 §6038A 管辖的美国公司按州法取 $10,000。在美经营的外国公司走州法 (c)(2) 和 §6038C(c)，后者又引用 §6038A(d)。模型按州修订额计算，并列保留联邦原额的结果。争议涉及初罚及通知后逾 90 日每满或不足 30 日的续罚，每档差 $15,000。须核该项州金额替换能否经 §6038C 传递。[州法](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19141.5.) · [IRC §§6038A、6038C](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap61.htm) · [FTB 1024 网页](https://www.ftb.ca.gov/forms/misc/1024.html) · [FTB 1024 PDF 第 5–6 页](https://www.ftb.ca.gov/forms/misc/1024.pdf#page=5)

### 自愿披露中的 LLC 成员，RTC §§19191、19192

§19192(a)(5) 列个人、公司和 LLC。(a)(6) 对个人设签字前六个税年的居民申报义务和所得来源限制。FTB 4925 的 2025 年 10 月版还列信托、合伙及多层 LLC 成员，居民年度的说明省略了须报税条件，限制减免非申请 LLC 所得的表述也更宽。模型按条文判断角色、年度和所得。其他成员能否参加、各项罚款能否免除，仍取决于 FTB 的协议和认定。另有 (a)(1)(B) 写第 11 部起于 §23011，同款 (C) 写 §23001。模型按第 11 部核既往申报，并列出忽略这类申报会改变资格的案件。[§19191](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19191.) · [§19192](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19192.) · [FTB 4925 第 7 页](https://www.ftb.ca.gov/forms/misc/4925.pdf#page=7)

### 大额公司欠税加息，RTC §19521(c)、IRC §6621(c)

2025 年，C 公司同一税期欠税及有效通知所载本金均超过 $100,000 时，触发日期影响其后欠额是否加息 2 个百分点。IRC §6621(c)(2)(B)(ii) 的 30 天自寄出当日起算。FTB 和联邦条例采用寄出后 30 天内付清的口径。模型将寄出日记作第 0 天，寄出后第 30 天付清也忽略该通知。联邦另列普通欠额程序以外的核税通知，州法列拟核税通知和付款通知。只有其他类型的通知会改变当日利率时，模型要求补核。须查文书性质、寄出日、实际付清日及是否另有有效通知。[§19521](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19521.) · [IRC §6621](https://uscode.house.gov/view.xhtml?req=granuleid:USC-prelim-title26-section6621&num=0&edition=prelim) · [实施条例 (c)(5)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6621-3.pdf#page=3) · [FTB Notice 91-5](https://www.ftb.ca.gov/tax-pros/law/ftb-notices/1991-5.pdf) · [FTB 5949](https://www.ftb.ca.gov/forms/misc/5949.html)

### 私人铁路车辆税退款，RTC §§11555、19521(b)

§11555 首句并列付款日与到期次月首日。退款止息日由委员会选定，须落在付款令发出前 30 日内。(a) 又指定批准退款或通知尚未申请者可申索两者中较早日期的次月底。若 2025-04-16 批准、此前无通知，次月底为 05-31。付款令 06-30 发出可满足两项要求，07-01 发出便无法同时满足。抵税也有核准抵记日与被抵债务止息日两个口径。即便日期相合，§11555 引入的是年利率，§19521(b) 的每日复利还取决于是否引入计算方法。以公司被违法收取的 $240、04-01 至 05-31 计息 60 天、年率 5% 为例，单利 $1.97，日复利 $1.98。模型只在日期及美分金额均吻合时给单值，其他案件列差异待核。[BOE 汇编 §§11554–11555](https://boe.ca.gov/proptaxes/pdf/pub8.pdf#page=34) · [§19521](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19521.) · [FTB 历史利率](https://www.ftb.ca.gov/pay/penalties-and-interest/interest-and-estimate-penalty-rates.html)

### 报税员低报税额，RTC §19166、IRC §6694

对适用 2025 年联邦衔接规则的普通不合理立场，州法把最低额改为 $250，联邦比例为本次报税收费的 50%。故意或鲁莽低报的最低额 $5,000，比例为 75%。FTB 1024 的 2026 年 1 月网页却分别列 75% 和 50%。符合 §19166(b)(2) 的特殊交易另有 $1,000 普通最低额。模型分别列法条和网页金额。普通情形收费 $500 时为 $250 对 $375。如已按时就部分付款申索退款，暂停追缴的 15% 付款门槛分别是 $37.50 和 $56.25。按整数美元收费、无已付普通罚计，两种口径的普通罚最早从收费 $334 出现差别，故意或鲁莽罚从 $6,667 出现差别。应查实际罚单和适用年度。[州法](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19166.) · [IRC §6694](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap68-subchapB-partI-sec6694.pdf) · [FTB 1024](https://www.ftb.ca.gov/forms/misc/1024.html)

Lean 证明　[ordinary_fee_disagreement](LawConflictExamples.lean#L604) · [reckless_fee_disagreement](LawConflictExamples.lean#L611) · [preparer_collection_stay](LawConflictExamples.lean#L619)

### 谁能批准和解，RTC §19442

和解减免税款加罚款须与当年联合审批上限比较。以 $7,500 的法定基额、公开的 6 月加州 CPI 序列和按百元取整的规则重建，模型得 2025 年 $13,600。改从 FTB Notice 2020-03 注 1 公布的 2020 年 $11,500 续算，得 $14,000。总减免大于 $13,600 且不超过 $14,000 时，两种重建对执行官和首席法律顾问能否联合审批给出相反结果。两数均为计算值，模型列出差异。须核 DIR 实际送交 FTB 的租金等值调整指数、上次调高年份及 FTB 适用的 2025 年金额。[§19442](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19442.) · [FTB Notice 2020-03 注 1](https://www.ftb.ca.gov/tax-pros/law/ftb-notices/2020-03.pdf#page=6) · [DIR 指数表](https://dir.ca.gov/oprl/cpi/entireccpi.pdf)

### 租客抵免的一美元门槛，RTC §17053.5

2025 年夫妻或注册伴侣合报、户主、丧偶后符合资格的配偶或注册伴侣，FTB 租客简介把州调整后总收入上限列为 $107,987。540 和 540NR 抵免资格表列 $107,988。其他条件都满足且州净税足够时，恰好 $107,988 的申报单位相差 $120。模型采用当年申报说明，含上限。单身及夫妻或注册伴侣分报的上限为 $53,994。[§17053.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.5.) · [FTB 简介](https://www.ftb.ca.gov/file/personal/credits/nonrefundable-renters-credit.html) · [540](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html) · [540NR](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html)

### 州公园基金最低募款额，RTC §18900.4

2025 年为 $333,194。FTB 总表列 2026 年 $343,190，专项表列 $343,194。前数符合上年金额增加 3.0% 后取最接近整美元的算法。若 FTB 预测收入介于 $343,190 和 $343,193，是否触发废止会有不同答案。模型用总表和法定取整。该差异只影响 2026 年门槛。[§18900.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18900.4.) · [FTB 总表](https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/index.html) · [FTB 专项表](https://www.ftb.ca.gov/file/personal/voluntary-contribution-funds/annual-contribution/state-parks-protection-fund-parks-pass-purchase.html)

## 加州销售税、专项税费与追缴

### 地方税的 110 天从哪天算，RTC §7265

2025 年法定基准为条例通过日。CDTFA 办理指南正文也写通过日，其例子却从选民投票日算。SB 863 §3 明确自 2026-01-01 改用投票日。两版都要求开征当日为季度首日，且相隔严格超过 110 天。例如通过日为 2025-08-15、投票日为 11-04 时，拟选的 2026-01-01 仅满足前一口径。改至 04-01 则两项均满足。模型按适用年度计算，2025 年或更早投票、2026 年起开征而两种读法有别时，要求核对条例的法定通过日、过渡规则和 CDTFA 实际公告。[§7265 及修订记录](https://cdtfa.ca.gov/lawguides/vol1/tutl/7265.html) · [办理指南及实例](https://cdtfa.ca.gov/industry/local-jurisdictions-and-districts/implementing-new-local-jurisdictions-district-taxes.htm) · [SB 863](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB863)

Lean 证明　[district_cross_year_vote](LawConflictExamples.lean#L651)

### 关联企业的旧坏账，RTC §§6055、6203.5、6902

前两条 (a)(2)(B) 从 2025-01-01 起禁止仅凭关联身份按 (a)(1) 扣减。CDTFA L-951 允许继续就此前已确定无法收回且已核销的款项扣减或请求退款。规章 1642(a) 将扣减归入确认与核销期。2025 年交的 2024 年第四季度原表仍属 2024 年。旧期漏扣后请求退款，也有该规章依据。如果把旧账列作 2025 年当期扣减，法条限制仍须核实。关联企业另须核规章 (h)(3) 的共同选择与账户条件。满足两条 (b) 的贷款人另有途径，2028 年起启用替代版本。[§6055](https://cdtfa.ca.gov/lawguides/vol1/sutl/6055.html) · [§6203.5](https://cdtfa.ca.gov/lawguides/vol1/sutl/6203-5.html) · [L-951](https://cdtfa.ca.gov/formspubs/L951.pdf) · [规章 1642](https://cdtfa.ca.gov/lawguides/vol1/sutr/1642.html)

### 坏账退款截止日

L-951 从无法收回且核销之日起算三年。规章 1642(a) 转引 §6902。该条通常从多付所归季度或年度结束后的次月底算三年，并与多付日起六个月、特定核定终局日起六个月取最晚，另有书面展期。两种算法可能改变退款申请是否及时。模型列出通知口径下的潜在金额和期限，最终须核多付所属期间、申请人资格及适用的退款程序。[L-951](https://cdtfa.ca.gov/formspubs/L951.pdf) · [规章 1642](https://cdtfa.ca.gov/lawguides/vol1/sutr/1642.html) · [§6902](https://cdtfa.ca.gov/lawguides/vol1/sutl/6902.html)

### 替代燃料年费覆盖哪一天，RTC §8651.7(b)

条文从实缴月份月底起算，CDTFA 出版物 12 从应缴月份首日起算。已获准统一车辆年期的车主在 2025 年 10 月加车，基本年费 $72，至次年 3 月为六个月，实缴 $36。模型对 10 月 30 日用车给出法条未覆盖、指南已覆盖，对 10 月 31 日两者均覆盖。需查该车付款日、到期月、车贴许可及实际有效期，决定是否还要按燃料用量缴税。[§8651.7](https://cdtfa.ca.gov/lawguides/vol3/uftl/uftl-8651-7.html) · [CDTFA 出版物 12](https://cdtfa.ca.gov/formspubs/pub12/users.htm)

### 酒类税核定终局后的 10% 罚基，RTC §32305

条文采用核定应缴额。类似的烟草税 §30264 和木材税 §38446 明列剔除利息及罚款。CDTFA 征管手册 §764.010 按核定中剩余未付的税费本金计罚。2025 年有部分付款、利息或既有罚款的核定，基数可能不同。专项模型按手册扣除已入账的本金，酒类税条款的适用范围仍待核。需查核定组成、付款冲抵顺序及针对酒类税的依据。[§32305](https://cdtfa.ca.gov/lawguides/vol3/abtl/abtl-32305.html) · [§30264](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30264.) · [§38446](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38446.) · [征管手册 §764.010](https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-07.pdf#page=227)

### 紧急电话附加费的扣押返还，RTC §41172.5(a)(2)

条文写已订立且正在履行 §41127.5 分期协议，且无任何协议允许此次扣押。§41127.5 规定合伙资产与追偿，§41127.6 才授权书面分期。2025 年若返还完全取决于这份分期协议，模型要求核对转引。违法扣押、返还有助征收或符合州及纳费人最佳利益的依据另行判断，按 (a)(1)、(2) 返还还受 §41174 约束。[§41172.5](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41172-5.html) · [§41127.5](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41127-5.html) · [§41127.6](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41127-6.html)

### 退款争议听证费的起算日

以 2025 年紧急电话附加费为例，RTC §41169 允许计入提出退款请求后发生的有关费用。OTA 上诉规则 §30702 将起点定在请求被驳回后。例如两日之间就一个合格争点支付 $180，合理金额 $150，两种时点对应可计上限分别为 $150 和 $0。模型依听证及裁给机关计算，向 CDTFA 直接申索按前者，向 OTA 上诉还须满足后者，另核合理金额、获支持的争点及期限。各税种按自身条文和主管机关判断。[§41169](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41169.) · [OTA §§30701–30702](https://ota.ca.gov/wp-content/uploads/sites/54/2023/08/OTAs-Rules-for-Tax-Appeals-effective-June-30-2023-rev2.pdf#page=72) · [CDTFA 征管手册 §155.019](https://cdtfa.ca.gov/taxes-and-fees/manuals/cpm-01.pdf#page=51)

Lean 证明　[fees_after_claim_before_denial](LawConflictExamples.lean#L660)

### 危废处置的旧期逾缴或逾报，RTC §§43155、43155.01

对 2024-11-30 起到期的产废与处理费，SB 156 §§52–53 将 HSC §§25205.5、25205.5.2 都纳入阶梯罚，并排除普通 10% 罚。2025-01-01 生效的 SB 1528 §78 将阶梯罚的适用条款缩为 §25205.5，普通罚的排除仍涵盖两条。CDTFA 的 L‑963 对 2024–25 财年概称适用阶梯罚。2026-07-06 生效的 SB 166 §§9–10 又明列旧 §25205.5.2，起算日仍为 2024-11-30。对仅依旧 §25205.5.2 征费的案件，究竟可否补罚，尤其 2025 年已终结的核定，模型要求另核。依 §25205.5 征收的 2025 年产废费在 2026–27 财年缴报，适用 10%、25%、50%、100% 的档次，§43155.01(a)、(b) 合计以应缴总费为限。[SB 156](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202320240SB156) · [SB 1528](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202320240SB1528) · [SB 166](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB166) · [CDTFA L‑963](https://www.cdtfa.ca.gov/formspubs/L963.pdf) · [产废与缴报年份](https://cdtfa.ca.gov/taxes-and-fees/hazardous-substances-fee/generation-and-handling-fee.htm)

### 危废指南抄录的条号，RTC §43155.01(e)

CDTFA 的 2026 年版指南在 (e) 写旧 HSC §25205.2，在 (c) 写旧 §25205.5.2。§25205.2 管设施费，§25205.5.2 管产废与处理费。模型依据颁布法和议会法典在两处均用 §25205.5.2。该条号若漏一个 5，会把另一类收费误带入上述旧期罚款问题。[CDTFA 抄本](https://cdtfa.ca.gov/lawguides/vol4/hstl/hstl-43155-01.html) · [议会 §43155.01](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43155.01.) · [HSC §25205.2](https://cdtfa.ca.gov/lawguides/vol4/hwf/hwf-25205-2.html) · [旧 §25205.5.2](https://cdtfa.ca.gov/lawguides/vol4/hwf/hwf-25205-5-2.html)

### 固体废物管理费的罚基，RTC §45153

(a) 对逾期付款按 `fee` 加 10%，(b) 的逾报与 (c) 的同表合计上限却都按 `surcharge` 计 10%。§45151 要求报缴的是 `fee`。2025 年普通季度表逾期，若案卷总费 $500，另列 $300 附加费，两种假设下上限为 $50 对 $30。这是检验两者是否同一金额的算例。模型分别计价，金额相同才给一个结果。电子转账另查 §45160。[§45153](https://cdtfa.ca.gov/lawguides/vol4/iwmfl/iwmfl-45153.html) · [§45151](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45151.)

### 逾期固废申报何时形成留置权，RTC §45451(b)(2)

应缴款仍未清偿时，条文取收件日和 §45151 费用到期日的“下一年”两者较晚，后者缺具体日期。可理解为到期周年，或下一日历年内某日。模型对 2025 年到期、2026 年收件的逾期件保留待核。若 2027 年才收，收件日晚于整个次年，两种解释一致。按时寄出但逾期后才收到的案件，还须核 (b)(1) 的收件与 (b)(2) 的申报用语。[§45451](https://cdtfa.ca.gov/lawguides/vol4/iwmfl/iwmfl-45451.html) · [§45151](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45151.)

### 固废退款或抵税能否靠书面展期，RTC §45652(a)–(b)

两处写 §45204，同章授权书面延长核定期的是 §45203。2025 年若已过通常时限，且没有独立的暂停或特别救济，退款还须在约定期满前针对同一期间有效申索。符合 18 CCR §35034(g) 的通知展期可支持申索及时。模型将仅靠该展期的批准或抵税列为有条件结果，须核协议、税期和机关接受记录。个人失能暂停另核 §35034(h) 的授权代理期间。[§45652](https://cdtfa.ca.gov/lawguides/vol4/iwmfl/iwmfl-45652.html) · [§45203](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45203.) · [18 CCR §35034](https://cdtfa.ca.gov/lawguides/vol1/rta/35034.html)

## 加州有独立法源可对照的旧条号

### 城市农业优惠估值，RTC §422.7

(a) 引政府法典 §51040.3，(b)(1) 却指向无法对应合同的 §52010.3。政府法典 §51042(f) 本身要求合同存续期按 §422.7 估值。模型依据有效土地合同和登记事实，按 2025-01-01 留置权日每英亩 $20,200 乘面积，与 §§110、110.1 的两项估值取最低，保留编号疑点。2025 年稍后公布的 $20,900 适用于下一留置权日。合同不符合登记惯例时还须核一般土地限制规则。[§422.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=422.7.) · [政府法典 §51042](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=51042.) · [BOE 2024/029](https://boe.ca.gov/proptaxes/pdf/lta24029.pdf) · [BOE 2025/027](https://boe.ca.gov/pdf/lta25027.pdf)

### 旧公司税基，RTC §24962(c)–(d)

(c) 写旧 §25071(d)、(e)、(f)。旧法影印本中 §25071 是成本通则，另有独立条号 §25071d、§25071e、§25071f。(d) 单独承接 §25071m 认股权。对 2025 年仍需沿用旧税基的财产，模型将前述括号对应到独立条号，明确保留解释前提。举例说，1954 年唯一的个人股东将税基 $10,000 的无债土地换成本公司新股及现金，若依法确认收益 $2,000，按 §25071f 公司土地税基为 $12,000，后续调整另计。[§24962](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24962.) · [1949 年印页 1009–1010](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1949/49Vol1_Chapters.pdf#page=1008) · [1951 年印页 324–326](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1951/51Vol1_Chapters.pdf#page=205) · [1957 年印页 1605](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1957/57Vol1_57Chapters.pdf#page=1062)

### 两部旧法共用 §17788，RTC §18039(b)

1952 年第 5 章重组分股条和第 7 章换房条都曾用该号。1953 年第 135 章 §4 明订换房条改号 §17789，重组条仍为 §17788。追溯 1954 年取得财产到 2025 年时，模型按更正后的重组条解释 §18039(b)，换房沿用旧税基须另查适用依据。[§18039](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18039.) · [1952 年第 7 章，印页 126](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1953/53Vol1_52Chapters.pdf#page=125) · [1953 年第 135 章，印页 895](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1953/53Vol1_Chapters.pdf#page=290)

## 加州税债和解

### 停业或转让后仍参与同类企业，能否申请税债和解

2025 年有 12 条 RTC 使用同一句话。加上已颁布、定于 2028 年取代其中 9 条的版本，共 21 版。以 §40211.5(c) 为例，若把 *no longer* 仅用于已转让企业，后面的 *or has a controlling interest or association* 就会允许仍控制同类企业的人申请。若否定同时修饰两项，申请人须与两类企业都脱离关系。CDTFA 对已销户业务的说明采用后一种读法，问答甚至排除任何持有权益的情形。模型按两类企业均无控制权或关联判定。被动持有少量权益是否属于关联，须另核。[§40211.5(c)](https://cdtfa.ca.gov/lawguides/vol4/ersl/ersl-40211-5.html) · [CDTFA 和解资格](https://cdtfa.ca.gov/legal/offer-in-compromise/) · [已销户业务问答](https://cdtfa.ca.gov/legal/offer-in-compromise/frequently-asked-questions.htm)

`closed_business_disagreement` 证明，在模型采用的控制权或关联条件下，两种读法恰在原业务已停业或转让、申请人仍控制或关联同类企业时得出相反结论。各条另要求债额终局、核查偿付能力及州利益，并保留机关裁量。以下各税种还须分别检查适用的逃税限制。

- **三条未设这项临时例外。** 电力附加费 §40211.5(c)、有害物质税 §43522.5(c)、固体废物管理费 §45867.5(c) 均保留有歧义的原句。[§40211.5](https://cdtfa.ca.gov/lawguides/vol4/ersl/ersl-40211-5.html) · [§43522.5](https://cdtfa.ca.gov/lawguides/vol4/hstl/hstl-43522-5.html) · [§45867.5](https://cdtfa.ca.gov/lawguides/vol4/iwmfl/iwmfl-45867-5.html)
- **另九条临时放宽营业关联限制。** 2022 年第 474 章的现行版本从 2023-01-01 至 2027-12-31 有效。机关依各条列举的程序核定税费，且未发现向他人收取相应税费或补偿款的证据时，符合条件的终局债额可申请和解。部分税种还有下列独立途径。申请人或法定关联企业曾依此例外就实质相似的交易取得和解时，另受重复和解禁令约束。[SB 1496 §§10–11、25–26、35–36、38–39、64–65、88–89、97–98、107–108、117–118](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202120220SB1496)

下列括号内列出相应核定程序所在各条组的首条。承继责任另有依据。

- **销售税与使用税 §7093.6(c)(2)**（§§6481、6511、6561）另包括 §6811 起规定的营业承继债务，以及无需持有 §6066 许可证的消费者所欠使用税。**燃料使用税 §9278(c)(2)**（§§8776、8801、8851）另包括 §9021 起规定的承继债务。[§7093.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7093.6.) · [§9278](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=9278.)
- **烟草税 §30459.15(c)(3)**（§§30201、30221、30261）另包括无需按 §30140 起规定持牌的消费者。其独立的 (c)(2) 自用途径在替代版本中仍有效。向州外商家购买未税烟草自用者须具结不再购买，违反声明的申请不得考虑。**紧急电话附加费 §41171.5(c)(2)**（§§41070、41080、41085）另包括无需按 §41040 起规定登记的消费者。[§30459.15](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30459.15.) · [§41171.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41171.5.)
- **溢油防治费 §46628(c)(2)**（§§46201、46251、46351）另包括 §46451 起规定的承继债务以及无需按 §46101 起规定登记的原油或石油产品所有人。**柴油税 §60637(c)(2)**（§§60301、60310、60350、60360）另包括 §60471 起规定的承继债务，以及在公路使用染色柴油的免税客车运营者、政府机构或合格公路车辆运营者。[§46628](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46628.) · [§60637](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60637.)
- **酒类税 §32471.5(c)(2)**（§§32271、32291、32301）、**地下储罐费 §50156.18(c)(2)**（§§50113、50114）和**一般费用征收 §55332.5(c)(2)**（§§55061、55081）的临时途径限于机关未发现收取相应款项证据的核定。[§32471.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32471.5.) · [§50156.18](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50156.18.) · [§55332.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55332.5.)

九条现行版本允许书面约定分期至多一年。依临时例外和解的，附带协议可约定此后五年内收入足够时恢复全部或部分债额。后续申报缴款须按时履行五年，申报义务更早终止的计至终止日。CDTFA 的介绍将临时规则写到 2028-01-01，颁布法定在该日起废止原版、启用替代版本。模型以和解日选版。跨日待审的申请和已签协议的后续效力须另核。`closed_account_and_sales_exception` 核对电力与销售税不同的申请结果，`last_day_temporary_compromise` 核对两个版本的交接日。[CDTFA 期间说明](https://cdtfa.ca.gov/legal/offer-in-compromise/) · [颁布法](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202120220SB1496)

Lean 证明　[closed_business_disagreement](LawConflictExamples.lean#L691) · [closed_account_and_sales_exception](LawConflictExamples.lean#L700) · [last_day_temporary_compromise](LawConflictExamples.lean#L714)

## 加州旧款号对应的条件和金额

### ERAF 消防拨款的州级合计和县级上限

RTC §97.31(b)(4) 前句用 (b)(3) 的合计决定是否按比例调减，后句却用已不存在的 (e)。1993 年第 905 章 §11 原 §97.036(e) 正是各合格县消防经费缺口的总和，(f) 的两句都用它。1994 年第 155 章 §7 将合计移到 (b)(3)，只改了下一项的第一句。第 1167 章随后改号为 §97.31。2004 年修法仍保留这处旧引文。沿原文对应，两句均以全州 $2,000,000 为界，等于门槛时无需按比例调减。(c) 另给 Madera 县 $100,000、Tulare 县 $200,000 的定额，州级上限只管 (b)。[1993 年印页 5062–5064](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1993/1993_Stats_vol3.pdf#page=887) · [1994 年印页 1615–1616](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1994/1994_Vol_1.pdf#page=2077) · [同年改号，印页 6935–6936](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1994/1994_Vol_4.pdf#page=747) · [2004 年第 211 章 §20，印页 33–34](https://www.leginfo.ca.gov/pub/03-04/bill/sen/sb_1051-1100/sb_1096_bill_20040805_chaptered.pdf#page=33)

另有真实的上限差额。1993-10-08 起，原 (g) 以**调减后**的县额为半额上限。1994-07-11 起，(b)(5) 改用**调减前**的县缺口。假设一县缺 $600,000，全州缺 $3,000,000，先按比例缩至全州 $2,000,000，该县得 $400,000。旧上限为 $200,000，后来为 $300,000。`county_fire_half_ceiling` 对照两个金额。县额原应最迟于 1994-01-15 通知。第 1167 章 §28 保留此前合法处分，2004 年文本要求从 1994–95 财年起把调整计入后续分配。核对 2025 年拨款基数时须看当时通知、后续更正及 §97.313 的公共安全调整。`cappedFireGrant` 给出后期公式容许的上限，实拨金额须查账。[1993 年生效及原上限](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1993/1993_Stats_vol3.pdf#page=876) · [1994 年生效及修订](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1994/1994_Vol_1.pdf#page=2063) · [第 1167 章 §28，印页 6993](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1994/1994_Vol_4.pdf#page=805) · [§97.31](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.31.) · [§97.313](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.313.)

Lean 证明　[county_fire_half_ceiling](LawConflictExamples.lean#L835)

### 旧车牌费分配款仍可按指定年度定位

RTC §97.71(b)(1)(A)(i)–(ii) 指定 **2002–03 财年**的 §11005(c)。当时有效的 1999 年第 550 章 §31 自 2000-01-01 实施。(a) 先计算扣除和预留后的拨款，(c) 将 (a) 拨款的一半按人口分配给城市及市县合一地区。(d) 另拨一半给县及市县合一地区。市县合一地区在 (b)(1) 项下的减额，是该地区依旧 (c) 实收额占全部城市及市县合一地区依同款实收额的比例乘 $350,000,000。模型的 `combinedLicenseFees` 两项须取主计长当财年月报中的城市份额，排除县份额。2004 年第 211 章 §§39–40 废旧立新，第 610 章 §7 仍明确指定旧财年的 (c)。这项减额只适用于 2004–05、2005–06 财年，2025 年仅在追查旧分配时用到。实际月报数字待核。[1999 年第 550 章 §§31、33，印页 28–31](https://www.leginfo.ca.gov/pub/99-00/bill/sen/sb_0251-0300/sb_275_bill_19990928_chaptered.pdf#page=28) · [2004 年废旧立新，印页 65–66](https://www.leginfo.ca.gov/pub/03-04/bill/sen/sb_1051-1100/sb_1096_bill_20040805_chaptered.pdf#page=65) · [第 610 章 §7 引用旧 (c)，印页 21](https://www.leginfo.ca.gov/pub/03-04/bill/asm/ab_2101-2150/ab_2115_bill_20040920_chaptered.pdf#page=21) · [§97.71](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.71.)

### 回馈捐赠披露罚款所引的第 (1) 项

RTC §19182.5(b) 的第 (1) 项在 1997 年第 611 章 §61 初版中已缺位。该法 1997-10-03 生效，明确适用于同年 1 月 1 日起的捐赠。同章 §56 所立 §18648.5(b) 独立规定，能证明该笔已符合联邦 §6115 的即满足州披露要求。因此 §19182.5(a) 的违约条件不成立。2025 年，对属于法定范围且含回馈的捐赠，单笔总额**超过 $75** 才产生该项义务。受赠机构应在募捐或收款时书面说明扣除限额及回馈的善意估值。无免责时每笔罚 $10，每场募款或每次邮寄各封顶 $5,000。FTB 1024 同列合理事由及联邦合规免罚。模型 `stateEventPenalty` 对每场活动分别计数，`showing_compliance` 证明已证实合规的一笔不增加罚额。联邦关于微不足道回馈及无形宗教利益等例外须先核实。[第 611 章 §§56、61，印页 35、38](https://www.leginfo.ca.gov/pub/97-98/bill/sen/sb_0451-0500/sb_455_bill_19971003_chaptered.pdf#page=35) · [§18648.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18648.5.) · [§19182.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19182.5.) · [FTB 1024](https://www.ftb.ca.gov/forms/misc/1024.html) · [IRS 披露要求与例外](https://www.irs.gov/charities-non-profits/charitable-organizations/charitable-contributions-quid-pro-quo-contributions)

### 因医疗暂离住所，宗教照护机构是否合格

RTC §20507(b) 原始印本就引用《健康与安全法典》§1312(c)。1972 年该款专指由公认教会或教派的信徒为信徒经营、照护依该信仰通过祈祷或灵性方式疗病者的机构。1973 年第 1202 章 §§1–2 废旧章，在医疗机构章 **§1270(a)** 沿用同文。第 1203 章 §13 使该章修订旧 §1312 的 §2.5 未实施。1988 年第 1478 章 §14 仍在 §1270(a) 保留原句。当前 §1270(c) 涉及只供食宿且住户均无医疗需要的机构，沿用旧字母会认错对象。[1972 年原款，印页 2230](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1972/72Vol1_Chapters.pdf#page=2228) · [1973 年废旧章，印页 2564](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1973/73Vol2_Chapters.pdf#page=280) · [重订 §1270(a)，印页 2569](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1973/73Vol2_Chapters.pdf#page=285) · [并行法排除 §2.5，印页 2595](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1973/73Vol2_Chapters.pdf#page=311) · [1988 年修法，印页 5233](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1988/88Vol3.PDF#page=1205) · [现行 §1270](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=HSC&sectionNum=1270.)

1977-10-01 生效的第 1242 章 §14 仍写旧号。依据《健康与安全法典》§2 与《政府法典》§9604 的同文接续规则，2025–26 财年可将这处转引理解为 §1270(a)。当事人因医疗原因暂时入住机构，入住前该住宅是主要住所，才有 §20507 的缺席保护。医院和条文明列机关经营或发牌的机构另有独立途径。`medical_institution_reference` 证明在何种事实下漏掉宗教机构会改变缺席保护的结果。具体机构是否合格须核实。州主计长当年缓缴申请说明第 15 项还要求住宅未出租并提供证明，其他缓缴条件仍须满足。[1977 年原引文，印页 4200–4201](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1977/77Vol2.PDF#page=1894) · [生效及适用，印页 4213–4214](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1977/77Vol2.PDF#page=1907) · [§20507](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20507.) · [《健康与安全法典》§2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=HSC&sectionNum=2.) · [《政府法典》§9604](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=9604.) · [州主计长 2025–26 申请说明第 10 页](https://sco.ca.gov/Files-EO/2025-26_PTP_Application_Package.pdf#page=10)

Lean 证明　[medical_institution_reference](LawConflictExamples.lean#L858)

## 条号印本、历史改号与核查位置

### 年金换约的申报人罚款

§6724(g)(2) 指向 §72(q)(3)(C)，修法实际增设的是 (B)，第 (g)(3) 项也指向 (B)(iii)。IRS 允许符合条件的非合格年金换约合并计算后续付款。领款人的等额支付能否延续，与申报人能否免责是两个问题。算例先假定已发生应罚 340 美元的申报违规。按印本且未获免责时保留 340 美元。按 (B) 理解且满足本款条件时，罚额为零。若正确申报，或符合 §6724(a) 关于合理原因且无故意疏忽的免责条件，罚额为零。[联邦 §6724](https://uscode.house.gov/us/usc/t26/s6724/) · [国会税务联合委员会说明](https://www.govinfo.gov/content/pkg/CPRT-117JPRT53965/pdf/CPRT-117JPRT53965.pdf#page=462) · [IRS 年金指引](https://www.irs.gov/pub/irs-prior/p575--2025.pdf#page=31) · [免责法规](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6724-1.pdf#page=3)

### 房地产投资信托的租金特别税

法典编者在 §857 脚注 2 推定，§856(d)(8)(F) 应为 (d)(9)(F)。以 §52 判断客户关联关系时，本例若适用可比服务豁免，§857(b)(7) 特别税从 900 美元降到 650 美元。另一项租金豁免成立时，剩余特别税为 100 美元。获豁免部分仍可能按 §482 调整所得。[§857 脚注 2](https://uscode.house.gov/us/usc/t26/s857/) · [IRS 裁定 2002-38](https://www.irs.gov/pub/irs-drop/rr-02-38.pdf#page=4)

### 有条号的 13 个未决引用

按条号、法典和版本追到同一原句后，以下 12 个版本仍留有条号疑点。即使个案可以另据一条法律处理，印本里的号码仍保留。小数点、括号和字母的区别会改变被引对象。`#` 后为正文位置。

- **IRC §6724**　`US:6724#107` 里的 `72(q)(3)(C)`。P.L.117-328 T 编 §323(b) 增列 §72(q)(3)(B) 年金交换，(c) 在 §6724(g)(2) 却援引不存在的 (C)。2025 年据此免信息申报罚仍待确定援用条款及分配事实。 年金交换的申报人罚款。详见上文的 340 美元与免责边界。[IRC §6724](https://uscode.house.gov/us/usc/119-149/t26/s6724/) · [IRC §72](https://uscode.house.gov/us/usc/119-149/t26/s72/) · [公法 117-328](https://www.govinfo.gov/content/pkg/PLAW-117publ328/html/PLAW-117publ328.htm)
- **IRC §857**　`US:857#94` 里的 `856(d)(8)(F)`。§856(d)(8) 只有 (A)、(B) 两项。§856(d)(9)(F) 有 §52 单一雇主关联规则。2025 年对子公司服务费适用该例外前，须核是否援用 (9)(F)。 租户服务的特别税。详见上文两种金额及另一个租金豁免。[IRC §857](https://uscode.house.gov/us/usc/119-149/t26/s857/) · [IRC §856](https://uscode.house.gov/us/usc/119-149/t26/s856/) · [年版法典](https://www.govinfo.gov/content/pkg/USCODE-2000-title26/html/USCODE-2000-title26-subtitleA-chap1-subchapM-partII-sec856.htm)

- **RTC §45652**　`CA:45652@RTC45652.200154346#0` 里的 `45204`、`CA:45652@RTC45652.200154346#1` 里的 `45204`。RTC §45652 原写 §45204。1987 年第 1319 章增设 §§45201–45203，现行 §45203 为双方书面延长欠费通知期的规定。尚缺改号或更正依据，2025 退税与抵扣期限须核此转引。 通常时效与书面展期分别见固废退款条目。[RTC §45203](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45203.) · [CDTFA 指南](https://cdtfa.ca.gov/lawguides/vol4/iwmfl/iwmfl-45652.html) · [议会印本](https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1988/88Vol4_StatRecord.pdf#page=1104) · [RTC §45652](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45652.)
- **RTC §422.7**　`CA:422.7@RTC422.7.20134063#1` 里的 `52010.3`。RTC §422.7(b)(1) 原写 §52010.3。同条 (a) 用《政府法典》§51040.3(b) 定义城市农业激励区，签约权见 §51042。疑为错引，2025 须查合同及地块适用规则。 签约土地估值取三者中的最低值，见城市农业条目。[AB551](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201320140AB551) · [GOV §51040.3](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=51040.3.) · [GOV §51042](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=51042.) · [BOE 指引](https://www.boe.ca.gov/proptaxes/pdf/lta18005.pdf) · [RTC §422.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=422.7.)

- **RTC §19192**　`CA:19192@RTC19192.20172882#3` 里的 `23011`。原文称第 11 部起于 §23011。§23001 明列第 11 部为《公司税法》，本部其他条款也把 §23001 写作起点。须核对所指申报历史。 申请人或前身仅在第 11 部下有申报历史时，两种读法可能改变资格。本例若 FTB 先前已作出足以排除资格的询问，两种读法都排除申请人。[RTC §23001](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23001.) · [RTC §18621](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18621.) · [RTC §19192](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19192.)
- **RTC §19141**　`CA:19141@RTC19141.201241928#0` 里的 `17713.08`。加州公司法 §17713.08 没有 (e)。同一原句前面引用 §17713.09(a)，§17713.09(e) 本身就规定查明及时报送、及时缴费或州务卿过失漏发通知时，迅速撤回 LLC 认证并撤销已核定罚款。§19141 末句的转引仍待确认。 本例按《公司法典》§17713.09(e) 的独立依据撤销 250 美元罚款。[CORP §17713.08](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=CORP&sectionNum=17713.08.) · [CORP §17713.09](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=CORP&sectionNum=17713.09.) · [RTC §19141](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19141.)

- **RTC §6902.10**　`CA:6902.10@RTC6902.10.2021826#26` 里的 `23268`。RTC §6902.10(f) 原文写 §23268，同条其余款及同次立法均指向公司招聘抵免 §23628。疑为笔误。2025 对机关共享资料的权限仍须确认此转引的法定含义。 若认定是 §23628，CDTFA 须按约定方式提供核查旧抵免的额外资料。2025 年已停止新额度预约。[RTC §23628](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23628.) · [AB 150](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202120220AB150) · [RTC §6902.10](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6902.10.)
- **RTC §6902.8**　`CA:6902.8@RTC6902.8.2020412#15` 里的 `23267`。RTC §6902.8(f) 原文写 §23267，同条其余款及同次立法均指向公司招聘抵免 §23627。疑为笔误。2025 对机关共享资料的权限仍须确认此转引的法定含义。 若认定是 §23627，CDTFA 须按约定方式提供核查旧抵免的额外资料。2025 年已停止新额度预约。[FTB 申报说明](https://www.ftb.ca.gov/forms/2025/2025-3540-instructions.pdf#page=2) · [SB1447](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200SB1447) · [RTC §6902.8](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6902.8.)

- **RTC §23704.6**　`CA:23704.6@RTC23704.6.200025232#2` 里的 `501a(c)(3)`。印作 501a(c)(3)。本条开头和 IRC §504 指向 §501(c)(3)，(b) 明定州法对应 RTC §23701d。保留原字母 a 的疑点。 若按 §23701d 解释，本例 2024 年游说支出超限，该组织从 2025 年起也不能作为 §23701f 的社会福利组织免税。[IRC §504](https://uscode.house.gov/us/usc/119-149/t26/s504/) · [IRC §501](https://uscode.house.gov/us/usc/119-149/t26/s501/) · [RTC §23701d](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23701d.) · [RTC §23704.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23704.6.)
- **RTC §24416.22**　`CA:24416.22@RTC24416.22.202623642#0` 里的 `22416.7`。§24416.22 印作 22416.7。附近条款反复列举 §24416.7，该条涉及合格农户及特定经营亏损。§24416.7(f) 只涵盖 2001 或 2002 年发生的农损，和本条 2008 年起的亏损互不重叠。条号仍待确认。 本例的农损特殊规则与普通 20 年结转期对同一笔亏损不能同时适用。[RTC §24416.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.7.) · [RTC §24416.24](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.24.) · [RTC §24416.22](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.22.)

- **RTC §24357.7**　`CA:24357.7@RTC24357.7.20101472#10` 里的 `23701(d)`。RTC §23701(d) 实为 FTB 制规授权，另条 §23701d 才列慈善等组织。2025 年须核州机关是否按后者解释本款，另查 IRC §509(a)(2) 或 (3) 的条件及控制关系。 采用 §23701d 时，部分权益规则的上限由零变为 8,800 美元。本例另因受赠人未通过 §24359 的条件，本年上限仍为零。[RTC §24357.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24357.7.) · [RTC §23701](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23701.) · [RTC §23701d](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23701d.) · [IRC §509](https://uscode.house.gov/us/usc/119-149/t26/s509/)
- **RTC §17307**　`CA:17307@RTC17307.200192013#2` 里的 `162(1)`。2001 年第 920 章 §13 也写数字 (1)。IRC §162(l) 是自雇医保扣除，2025 Schedule CA (540NR) 第 17 行按收入比例计算。它与本句吻合，原编号的正式订正待核。 两种医保扣除上限的复算见非居民自雇医保条目。[RTC §17307](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17307.) · [IRC §162](https://uscode.house.gov/us/usc/119-149/t26/s162/) · [FTB 申报说明](https://www.ftb.ca.gov/forms/2025/2025-540nr-ca-instructions.html) · [颁布法 AB 1115](https://leginfo.ca.gov/pub/01-02/bill/asm/ab_1101-1150/ab_1115_bill_20011014_chaptered.html)

### 同一条或被引条文中的款号疑点

例如 (a)(2) 可能有多个上级条款，也可能已改号。回查原句后，另有以下 11 个版本需要留意年度或款号。

- **IRC §36B**　`US:36B#80` 里的 `clauses (i) and (ii) of subsection (b)(2)(A)`。§36B(b)(2)(A) 为单段投保保费，未列 (i)、(ii)。IRS 对修法前规则的说明分别扣除归属于不具合法在美居留身份的家庭成员的投保保费和调整后的基准计划保费。2025 另核 26 CFR §1.36B-3(l) 的家庭人数和收入。[IRC §36B](https://uscode.house.gov/us/usc/t26/s36B/) · [26 CFR §1.36B-3](https://www.ecfr.gov/current/title-26/section-1.36B-3)
- **IRC §467**　`US:467#40` 里的 `clauses (ii) and (iii)`。原引 §1274(c)(4)(C)(ii)、(iii)。OLRC 注明母项改号为 (c)(3)(C)，涉及非债务对价公允价与交易合并。原编号已无对应项。[IRC §467](https://uscode.house.gov/us/usc/t26/s467/) · [IRC §1274](https://uscode.house.gov/us/usc/t26/s1274/)

- **IRC §243**　`US:243#12` 里的 `paragraph (1)(B)(ii)`。P.L. 115-141 §401(d)(1)(D)(v) 重写 §243(b)(1)(B)，已无 (ii)。原文见 OLRC 2018 年修法注。[IRC §243](https://uscode.house.gov/us/usc/t26/s243/)
- **IRC §250**　`US:250#26` 里的 `subparagraph (A)(ii)`。本版 §250(b)(2)(A) 仅定义境外使用，无 (ii)。OLRC 注称可能应为 (B)(ii)。2025 还须区分 P.L. 119-21 对境外所得计算的各项生效日。[IRC §250](https://uscode.house.gov/us/usc/t26/s250/)

- **IRC §168**　`US:168#21` 里的 `paragraph (2)(D)`。OLRC 明注 P.L. 115-97 §13203(b) 将原 §168(b)(2)(D) 改号为 (C)。原编号无对应项。[IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- **IRC §1062**　`US:1062#21` 里的 `subsections (b) and (c)`。税法写作《1986 年粮食安全法》§1001。OLRC 注称可能应为《1985 年粮食安全法》§1001A(b)、(c)。原文并列的 7 USC §1308-1(b)、(c) 与 IRS Form 1062 一致。分期选择适用于 2025-07-04 后开始税年的出售或交换。[IRC §1062](https://uscode.house.gov/us/usc/t26/s1062/) · [7 USC §1308-1](https://uscode.house.gov/us/usc/t7/s1308-1/) · [Form 1062](https://www.irs.gov/forms-pubs/about-form-1062)

- **RTC §5151**　`CA:5151@RTC5151.20249227#8` 里的 `subdivision (h)`。本条列至 (g)，计息截止例外所引 (h) 无对应项。[加州 §5151](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5151.)
- **RTC §5153**　`CA:5153@RTC5153.19933879#0` 里的 `subdivision (a)`。《政府法》§26906.1 两会期有争议税款暂存规则，均未另分 (a)。[加州 §5153](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5153.) · [《政府法典》§26906.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=26906.1.)

- **RTC §6909**　`CA:6909@RTC6909.2000325#6` 里的 `subdivision (a)`。退税从拨款限制中排除的文字见《加州宪法》第 XIII B 条 §8(a)。印本第 XIII 条 §8 是土地和历史财产估价，并无 (a)。保留两处供核对。[加州 §6909](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6909.) · [宪法第 XIII B 条 §8](https://leginfo.legislature.ca.gov/faces/codes_displayText.xhtml?lawCode=CONS&article=XIII%20B)
- **RTC §24416**　`CA:24416@RTC24416.202623636#23` 里的 `clause (i) of subparagraph (B) of paragraph (2)`。2000 年 AB 1843 的 §24416(b) 以 (2) 指新企业、(3) 指合格小企业。本版分别列作 (3)、(4)，原引 (2)(B)(i) 已无对应项。[加州 §24416](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24416.)

- **RTC §18537**　`CA:18537@RTC18537.2025732#7` 里的 `subdivision (f)`。2025 年 AB 1518 §3 的 §18624(f) 定义非居民外国人。SB 1435 §§30、46 将相关内容移至 (d) 并追溯至 2025 税年，§18537 原引的 (f) 在主快照已不存在。[加州 §18537](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18537.) · [SB 1435](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB1435) · [加州 §18624](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18624.)

### 上文已逐项解释的款号疑点

下列 25 个版本的办理口径、历史对应或仍待核的后果，见上文同条号的说明。按原句的位置可以回到被引用的段落。

- `US:6417#79` 里的 `subsection (c)(2)(A)`。[IRC §6417](https://uscode.house.gov/us/usc/t26/s6417/)
- `US:951#12` 里的 `subsection (a)(1)(A)(i)`。[IRC §951](https://uscode.house.gov/us/usc/t26/s951/)

- `US:1400Z–2#39` 里的 `subsection (b)(2)(C)(ii)`、`US:1400Z–2#59` 里的 `subsection (c)(1)`。[IRC §1400Z-2](https://uscode.house.gov/us/usc/t26/s1400Z-2/)
- `US:832#57` 里的 `subparagraph (c) of paragraph (4)`。[IRC §832](https://uscode.house.gov/us/usc/t26/s832/)

- `US:30C#35` 里的 `subsection (a)(2)`。[IRC §30C](https://uscode.house.gov/us/usc/t26/s30C/)
- `US:42#398` 里的 `subparagraph (B)(i)`。[IRC §42](https://uscode.house.gov/us/usc/t26/s42/)

- `US:48A#8` 里的 `subparagraph (D)`。[IRC §48A](https://uscode.house.gov/us/usc/t26/s48A/)
- `US:48B#5` 里的 `subparagraph (D)`。[IRC §48B](https://uscode.house.gov/us/usc/t26/s48B/)

- `US:139L#28` 里的 `subsection (b)(6)(A)(a)(ii)`。[IRC §139L](https://uscode.house.gov/us/usc/t26/s139L/)
- `CA:19164@RTC19164.20243429#6` 里的 `paragraph (4) or (6) of subdivision (a)`。[加州 §19164](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19164.)

- `CA:19182.5@RTC19182.5.199761161#1` 里的 `paragraph (1)`。[加州 §19182.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19182.5.)
- `CA:7284.12@RTC7284.12.2018611#7` 里的 `subdivision (g)`。[加州 §7284.12](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7284.12.)

- `CA:97.31@RTC97.31.200421120#16` 里的 `subdivision (e)`。[加州 §97.31](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.31.)
- `CA:97.71@RTC97.71.20046107#6` 里的 `subdivision (c)`、`CA:97.71@RTC97.71.20046107#7` 里的 `subdivision (c)`。[加州 §97.71](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=97.71.)

- `CA:17053.91@RTC17053.91.20265151#53` 里的 `paragraphs (4) and (5) of subdivision (g)`、`CA:17053.91@RTC17053.91.20265151#53` 里的 `paragraphs (4) and (5) of subdivision (g)`。[加州 §17053.91](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.91.)
- `CA:17053.95@RTC17053.95.20263443#104` 里的 `subparagraph (E) of paragraph (2) of subdivision (d)`。[加州 §17053.95](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.95.)

- `CA:17053.98.1@RTC17053.98.1.20263445#32` 里的 `clause (i) of subparagraph (A) of paragraph (21)`、`CA:17053.98.1@RTC17053.98.1.20263445#220` 里的 `clause (xiii) of subparagraph (A) of paragraph (2) of subdivision (g)`、`CA:17053.98.1@RTC17053.98.1.20263445#271` 里的 `paragraphs (1) to (6)`。[加州 §17053.98.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.1.)
- `CA:17053.98@RTC17053.98.20263444#182` 里的 `clause (xiii) of subparagraph (A) of paragraph (2) of subdivision (g)`。[加州 §17053.98](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.98.)

- `CA:23691@RTC23691.202523184#44` 里的 `paragraphs (4) and (5) of subdivision (g)`、`CA:23691@RTC23691.202523184#44` 里的 `paragraphs (4) and (5) of subdivision (g)`。[加州 §23691](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23691.)
- `CA:23695@RTC23695.20263448#113` 里的 `subparagraph (E) of paragraph (2) of subdivision (d)`。[加州 §23695](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23695.)

- `CA:23698.1@RTC23698.1.202634410#32` 里的 `clause (i) of subparagraph (A) of paragraph (21)`、`CA:23698.1@RTC23698.1.202634410#230` 里的 `clause (xiii) of subparagraph (A) of paragraph (2) of subdivision (g)`。[加州 §23698.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.1.)
- `CA:23698@RTC23698.20263449#191` 里的 `clause (xiii) of subparagraph (A) of paragraph (2) of subdivision (g)`。[加州 §23698](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23698.)

- `CA:24343.5@RTC24343.5.2000862123#8` 里的 `subdivision (c)`。[加州 §24343.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24343.5.)
- `CA:20507@RTC20507.19771242#1` 里的 `subdivision (c)`。[加州 §20507](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20507.)

- `CA:20621@RTC20621.201738725#6` 里的 `paragraph (1) of subdivision (b)`。[加州 §20621](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20621.)

### 已查到其他法规、旧版或分项的引文

这些原句涉及重用条号、废止、错写年份或括号识别。把产生权利的旧年度和 2025 年后果一并核对。

- `US:3132#14` 里的 `110`。美国《1993 年家庭与医疗休假法》 §110。见 29 USC §2620。本句前部印为 1994 年，法典编校注明疑为 1993 年。[IRC §3132](https://uscode.house.gov/us/usc/t26/s3132/) · [第 29 编 §2620](https://uscode.house.gov/us/usc/t29/s2620/)
- `CA:23809@RTC23809.202523187#4` 里的 `1374(b)(4)`。P.L.115-97 §13001(b)(2)(N) 删除协调 §1201(a) 的 §1374(b)(4)。州 (c) 限定旧排除期。2025 年采用日已无该联邦分项，内含利得税仍按其余规定算。[RTC §23809](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23809.) · [年版法典](https://www.govinfo.gov/content/pkg/USCODE-2016-title26/html/USCODE-2016-title26-subtitleA-chap1-subchapS-partIII-sec1374.htm) · [IRC §1374](https://uscode.house.gov/us/usc/119-149/t26/s1374/) · [RTC §23051.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23051.5.)

- `CA:24352@RTC24352.19591127#0` 里的 `24349(b)(2)`。RTC §24349 第 5 段为 (b)(2)，递减余额法比率最高为直线法的两倍。2025 年改用直线法须按规定选择，并查 §24351 有无相反约定。[RTC §24352](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24352.) · [RTC §24349](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24349.)
- `CA:23036.2@RTC23036.2.2009176#1` 里的 `23623`。这里是 2009 年的全职雇佣抵免。AB 93 §§31、32 处理同号两版，后者自 2014 年起算的税年停止实施，2014-12-01 废止。[RTC §23036.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23036.2.) · [颁布法 AB 93](https://www.leginfo.ca.gov/pub/13-14/bill/asm/ab_0051-0100/ab_93_bill_20130711_chaptered.html)

- `CA:24916@RTC24916.2000862200#15` 里的 `24356.4`。同号两次立法。洛杉矶重振区版 1998-12-01 废止。2005 年 AB 115 §62 另订小型炼油商版，2009-01-01 废止。核对产生扣除的原年度。[RTC §24916](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24916.) · [颁布法 AB 1040](https://www.leginfo.ca.gov/pub/97-98/bill/asm/ab_1001-1050/ab_1040_bill_19971003_chaptered.html) · [颁布法 AB 115](https://www.leginfo.ca.gov/pub/05-06/bill/asm/ab_0101-0150/ab_115_bill_20051007_chaptered.html)
- `CA:24990.6@RTC24990.6.20101483#0` 里的 `24356.4`。同号两次立法。洛杉矶重振区版 1998-12-01 废止。2005 年 AB 115 §62 另订小型炼油商版，2009-01-01 废止。核对产生扣除的原年度。[RTC §24990.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24990.6.) · [颁布法 AB 1040](https://www.leginfo.ca.gov/pub/97-98/bill/asm/ab_1001-1050/ab_1040_bill_19971003_chaptered.html) · [颁布法 AB 115](https://www.leginfo.ca.gov/pub/05-06/bill/asm/ab_0101-0150/ab_115_bill_20051007_chaptered.html)

## 加州援引联邦法后又排除特定条款

州法对整章或整条的援引和对其中一款的排除，常常针对同一件事。主清单中按税种和完整联邦条款地址配对，得到 31 个援引位置、113 组对应关系。个人所得税 91 组，公司税 22 组。只有在同一法律问题上，排除规则能否适用、是否另有更高优先级的规定仍不清楚，读者才需要比较两种结果。

`recorded_exclusions` 核实下列排除句本身都没有另加条件或例外。`listed_exclusion` 证明，程序作出排除判断，当且仅当目标地址与税种都相符、对本案排除条款有效，并且已确认没有更高优先级的规定。版本的采纳日、同条其他款的限制和错引仍需按案核对。§17087(c) 的铁路津贴是其中一例。每个州法地址最后的数字是正文位置，联邦地址最后几段是款项号。[全部配对](Incorporated.lean) · [优先级和例外证明](LawConflictExamples.lean)

Lean 证明　[general_cannot_exclude](LawConflictExamples.lean#L152) · [exclusion_of_adopted_provision](LawConflictExamples.lean#L159) · [recorded_exclusions](LawConflictExamples.lean#L178) · [listed_exclusion](LawConflictExamples.lean#L187)

### 个人所得税　RTC §17062.1 第 0 段

一般援引见 `CA:17062.1@RTC17062.1.20252316/0`。此段指明采用 2015 年 1 月 1 日的联邦规定。[加州 §17062.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17062.1.)

- `CA:17062.5@RTC17062.5.199832215/0` 排除 `US:55/b/3`。[加州 §17062.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17062.5.) · [IRC §55](https://uscode.house.gov/us/usc/t26/s55/)

### 个人所得税　RTC §17072 第 0 段

一般援引见 `CA:17072@RTC17072.2010149/0`。[加州 §17072](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17072.)

- `CA:17072@RTC17072.2010149/1` 排除 `US:62/a/2/D`。[加州 §17072](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17072.) · [IRC §62](https://uscode.house.gov/us/usc/t26/s62/)
- `CA:17072@RTC17072.2010149/2` 排除 `US:62/a/21`。[加州 §17072](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17072.) · [IRC §62](https://uscode.house.gov/us/usc/t26/s62/)

### 个人所得税　RTC §17076 第 0 段

一般援引见 `CA:17076@RTC17076.202523111/0`。[加州 §17076](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17076.)

- `CA:17076@RTC17076.202523111/2` 排除 `US:67/g`。[加州 §17076](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17076.) · [IRC §67](https://uscode.house.gov/us/usc/t26/s67/)

### 个人所得税　RTC §17078 第 0 段

一般援引见 `CA:17078@RTC17078.199387713/0`。[加州 §17078](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17078.)

- `CA:17078@RTC17078.199387713/1` 排除 `US:988/a/3`。[加州 §17078](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17078.) · [IRC §988](https://uscode.house.gov/us/usc/t26/s988/)

### 个人所得税　RTC §17081 第 0 段

一般援引见 `CA:17081@RTC17081.19938735/0`。[加州 §17081](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17081.)

- `CA:17083@RTC17083.199998714/0` 排除 `US:85`。[加州 §17083](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17083.) · [IRC §85](https://uscode.house.gov/us/usc/t26/s85/)
- `CA:17087@RTC17087.199998718/0` 排除 `US:86`。[加州 §17087](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17087.) · [IRC §86](https://uscode.house.gov/us/usc/t26/s86/)
- `CA:17087@RTC17087.199998718/1` 排除 `US:72/r`。[加州 §17087](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17087.) · [IRC §72](https://uscode.house.gov/us/usc/t26/s72/)

### 个人所得税　RTC §17088 第 0 段

一般援引见 `CA:17088@RTC17088.20153595/0`。[加州 §17088](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17088.)

- `CA:17088@RTC17088.20153595/2` 排除 `US:852/b/3/D`。[加州 §17088](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17088.) · [IRC §852](https://uscode.house.gov/us/usc/t26/s852/)

### 个人所得税　RTC §17131 第 0 段

一般援引见 `CA:17131@RTC17131.20056917/0`。[加州 §17131](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17131.)

- `CA:17087@RTC17087.199998718/2` 排除 `US:105/h`。[加州 §17087](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17087.) · [IRC §105](https://uscode.house.gov/us/usc/t26/s105/)
- `CA:17131.4@RTC17131.4.202523116/0` 排除 `US:106/d`。[加州 §17131.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17131.4.) · [IRC §106](https://uscode.house.gov/us/usc/t26/s106/)
- `CA:17131.4@RTC17131.4.202523116/1` 排除 `US:106/g`。[加州 §17131.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17131.4.) · [IRC §106](https://uscode.house.gov/us/usc/t26/s106/)
- `CA:17131.5@RTC17131.5.20056917.6/0` 排除 `US:125/d/2/D`。[加州 §17131.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17131.5.) · [IRC §125](https://uscode.house.gov/us/usc/t26/s125/)
- `CA:17139.6@RTC17139.6.200569112/0` 排除 `US:139A`。[加州 §17139.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17139.6.) · [IRC §139A](https://uscode.house.gov/us/usc/t26/s139A/)
- `CA:17144@RTC17144.201535910/1` 排除 `US:108/b/2/G`。[加州 §17144](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17144.) · [IRC §108](https://uscode.house.gov/us/usc/t26/s108/)
- `CA:17144@RTC17144.201535910/6` 排除 `US:108/i`。[加州 §17144](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17144.) · [IRC §108](https://uscode.house.gov/us/usc/t26/s108/)
- `CA:17149.2@RTC17149.2.202523123/0` 排除 `US:132/g/2`。[加州 §17149.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17149.2.) · [IRC §132](https://uscode.house.gov/us/usc/t26/s132/)
- `CA:17151@RTC17151.20001076/22` 排除 `US:127`。[加州 §17151](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17151.) · [IRC §127](https://uscode.house.gov/us/usc/t26/s127/)
- `CA:17152@RTC17152.20101415/9` 排除 `US:121/d/11`。[加州 §17152](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17152.) · [IRC §121](https://uscode.house.gov/us/usc/t26/s121/)

### 个人所得税　RTC §17140.3 第 0 段

一般援引见 `CA:17140.3@RTC17140.3.202523120/0`。[加州 §17140.3](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17140.3.)

- `CA:17140@RTC17140.202523119/29` 排除 `US:529/c/3/E`。[加州 §17140](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17140.) · [IRC §529](https://uscode.house.gov/us/usc/t26/s529/)
- `CA:17140.3@RTC17140.3.202523120/15` 排除 `US:529/c/3/E`。[加州 §17140.3](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17140.3.) · [IRC §529](https://uscode.house.gov/us/usc/t26/s529/)

### 个人所得税　RTC §17201 第 0 段

一般援引见 `CA:17201@RTC17201.199387312/0`。[加州 §17201](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.)

- `CA:17201.4@RTC17201.4.200569119/0` 排除 `US:179B`。[加州 §17201.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.4.) · [IRC §179B](https://uscode.house.gov/us/usc/t26/s179B/)
- `CA:17201.5@RTC17201.5.200569120/0` 排除 `US:181`。[加州 §17201.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.5.) · [IRC §181](https://uscode.house.gov/us/usc/t26/s181/)
- `CA:17201.6@RTC17201.6.202523129/0` 排除 `US:199A`。[加州 §17201.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.6.) · [IRC §199A](https://uscode.house.gov/us/usc/t26/s199A/)
- `CA:17204@RTC17204.202523130/0` 排除 `US:165/h/3`。[加州 §17204](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17204.) · [IRC §165](https://uscode.house.gov/us/usc/t26/s165/)
- `CA:17204@RTC17204.202523130/1` 排除 `US:165/h/5`。[加州 §17204](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17204.) · [IRC §165](https://uscode.house.gov/us/usc/t26/s165/)
- `CA:17220@RTC17220.202523133/0` 排除 `US:164/a/3`。[加州 §17220](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17220.) · [IRC §164](https://uscode.house.gov/us/usc/t26/s164/)
- `CA:17220@RTC17220.202523133/1` 排除 `US:164/b/5`。[加州 §17220](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17220.) · [IRC §164](https://uscode.house.gov/us/usc/t26/s164/)
- `CA:17220@RTC17220.202523133/2` 排除 `US:164/b/6`。[加州 §17220](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17220.) · [IRC §164](https://uscode.house.gov/us/usc/t26/s164/)
- `CA:17225@RTC17225.202623610/0` 排除 `US:163/h/3/E`。[加州 §17225](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17225.) · [IRC §163](https://uscode.house.gov/us/usc/t26/s163/)
- `CA:17225@RTC17225.202623610/1` 排除 `US:163/h/3/F`。[加州 §17225](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17225.) · [IRC §163](https://uscode.house.gov/us/usc/t26/s163/)
- `CA:17225@RTC17225.202623610/2` 排除 `US:163/j`。[加州 §17225](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17225.) · [IRC §163](https://uscode.house.gov/us/usc/t26/s163/)
- `CA:17250.1@RTC17250.1.202523137/0` 排除 `US:170/b/1/A/ix`。[加州 §17250.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.1.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17250.1@RTC17250.1.202523137/1` 排除 `US:170/b/1/G`。[加州 §17250.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.1.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17250.2@RTC17250.2.202523138/0` 排除 `US:170/p`。[加州 §17250.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.2.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17250@RTC17250.202623612/2` 排除 `US:168/b/3/G`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/6` 排除 `US:168/e/3/B/vii`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/8` 排除 `US:168/e/3/E/vii`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/9` 排除 `US:168/e/6`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/11` 排除 `US:168/g/1/F`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/12` 排除 `US:168/g/1/G`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/14` 排除 `US:168/g/8`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/16` 排除 `US:168/j`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/17` 排除 `US:168/k`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/18` 排除 `US:168/l`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250@RTC17250.202623612/19` 排除 `US:168/m`。[加州 §17250](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.) · [IRC §168](https://uscode.house.gov/us/usc/t26/s168/)
- `CA:17250.5@RTC17250.5.20101420/3` 排除 `US:167/g/5/E`。[加州 §17250.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.5.) · [IRC §167](https://uscode.house.gov/us/usc/t26/s167/)
- `CA:17250.5@RTC17250.5.20101420/4` 排除 `US:167/g/7`。[加州 §17250.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.5.) · [IRC §167](https://uscode.house.gov/us/usc/t26/s167/)
- `CA:17250.5@RTC17250.5.20101420/5` 排除 `US:167/h`。[加州 §17250.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17250.5.) · [IRC §167](https://uscode.house.gov/us/usc/t26/s167/)
- `CA:17255@RTC17255.202523139/3` 排除 `US:179/c/2`。[加州 §17255](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17255.) · [IRC §179](https://uscode.house.gov/us/usc/t26/s179/)
- `CA:17255@RTC17255.202523139/4` 排除 `US:179/d/1/A/ii`。[加州 §17255](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17255.) · [IRC §179](https://uscode.house.gov/us/usc/t26/s179/)
- `CA:17255@RTC17255.202523139/5` 排除 `US:179/e`。[加州 §17255](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17255.) · [IRC §179](https://uscode.house.gov/us/usc/t26/s179/)
- `CA:17257.2@RTC17257.2.20101423/0` 排除 `US:179D`。[加州 §17257.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17257.2.) · [IRC §179D](https://uscode.house.gov/us/usc/t26/s179D/)
- `CA:17257@RTC17257.20101422/0` 排除 `US:179C`。[加州 §17257](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17257.) · [IRC §179C](https://uscode.house.gov/us/usc/t26/s179C/)
- `CA:17257.4@RTC17257.4.20101424/0` 排除 `US:179E`。[加州 §17257.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17257.4.) · [IRC §179E](https://uscode.house.gov/us/usc/t26/s179E/)
- `CA:17271@RTC17271.202523141/1` 排除 `US:162/m/3/C`。[加州 §17271](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17271.) · [IRC §162](https://uscode.house.gov/us/usc/t26/s162/)
- `CA:17275.2@RTC17275.2.20101425/0` 排除 `US:170/e/3/C`。[加州 §17275.2](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17275.2.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17275.5@RTC17275.5.20243421/1` 排除 `US:170/f/10/F`。[加州 §17275.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17275.5.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17275.5@RTC17275.5.20243421/3` 排除 `US:170/f/13`。[加州 §17275.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17275.5.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17275.5@RTC17275.5.20243421/4` 排除 `US:170/f/18`。[加州 §17275.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17275.5.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17275.6@RTC17275.6.20243422/1` 排除 `US:170/h/7/G`。[加州 §17275.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17275.6.) · [IRC §170](https://uscode.house.gov/us/usc/t26/s170/)
- `CA:17276@RTC17276.202623614/9` 排除 `US:172/b/2/C`。[加州 §17276](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17276.) · [IRC §172](https://uscode.house.gov/us/usc/t26/s172/)
- `CA:17276@RTC17276.202623614/34` 排除 `US:172/b/1/A`。[加州 §17276](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17276.) · [IRC §172](https://uscode.house.gov/us/usc/t26/s172/)
- `CA:17276@RTC17276.202623614/35` 排除 `US:172/b/1/D`。[加州 §17276](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17276.) · [IRC §172](https://uscode.house.gov/us/usc/t26/s172/)
- `CA:17279.4@RTC17279.4.200569133/5` 排除 `US:198/h`。[加州 §17279.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17279.4.) · [IRC §198](https://uscode.house.gov/us/usc/t26/s198/)

### 个人所得税　RTC §17201 第 1 段

一般援引见 `CA:17201@RTC17201.199387312/1`。[加州 §17201](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.)

- `CA:17201.1@RTC17201.1.202523127/1` 排除 `US:217/k`。[加州 §17201.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17201.1.) · [IRC §217](https://uscode.house.gov/us/usc/t26/s217/)
- `CA:17215.1@RTC17215.1.200569126.5/0` 排除 `US:220/f/5`。[加州 §17215.1](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17215.1.) · [IRC §220](https://uscode.house.gov/us/usc/t26/s220/)
- `CA:17215.4@RTC17215.4.200569126.6/0` 排除 `US:223`。[加州 §17215.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17215.4.) · [IRC §223](https://uscode.house.gov/us/usc/t26/s223/)

### 个人所得税　RTC §17321 第 0 段

一般援引见 `CA:17321@RTC17321.199387316/0`。[加州 §17321](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17321.)

- `CA:17322.5@RTC17322.5.202523147/0` 排除 `US:381/c/20`。[加州 §17322.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17322.5.) · [IRC §381](https://uscode.house.gov/us/usc/t26/s381/)
- `CA:17323@RTC17323.202523148/0` 排除 `US:382/n`。[加州 §17323](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17323.) · [IRC §382](https://uscode.house.gov/us/usc/t26/s382/)
- `CA:17323@RTC17323.202523148/1` 排除 `US:382/d/3`。[加州 §17323](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17323.) · [IRC §382](https://uscode.house.gov/us/usc/t26/s382/)
- `CA:17324@RTC17324.202523149/0` 排除 `US:312/k/3/B/ii`。[加州 §17324](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17324.) · [IRC §312](https://uscode.house.gov/us/usc/t26/s312/)

### 个人所得税　RTC §17501 第 0 段

一般援引见 `CA:17501@RTC17501.202523150/0`。[加州 §17501](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17501.)

- `CA:17501@RTC17501.202523150/6` 排除 `US:408A/e/1/C`。[加州 §17501](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17501.) · [IRC §408A](https://uscode.house.gov/us/usc/t26/s408A/)

### 个人所得税　RTC §17551 第 0 段

一般援引见 `CA:17551@RTC17551.202623624/0`。[加州 §17551](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17551.)

- `CA:17551@RTC17551.202623624/1` 排除 `US:444/c/1`。[加州 §17551](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17551.) · [IRC §444](https://uscode.house.gov/us/usc/t26/s444/)
- `CA:17551@RTC17551.202623624/8` 排除 `US:451/k`。[加州 §17551](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17551.) · [IRC §451](https://uscode.house.gov/us/usc/t26/s451/)
- `CA:17551@RTC17551.202623624/9` 排除 `US:457A`。[加州 §17551](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17551.) · [IRC §457A](https://uscode.house.gov/us/usc/t26/s457A/)
- `CA:17553@RTC17553.199998740/0` 排除 `US:454/c`。[加州 §17553](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17553.) · [IRC §454](https://uscode.house.gov/us/usc/t26/s454/)
- `CA:17560.5@RTC17560.5.202623625/0` 排除 `US:461/j`。[加州 §17560.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17560.5.) · [IRC §461](https://uscode.house.gov/us/usc/t26/s461/)
- `CA:17561@RTC17561.201915925/0` 排除 `US:469/c/7`。[加州 §17561](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17561.) · [IRC §469](https://uscode.house.gov/us/usc/t26/s469/)

### 个人所得税　RTC §17731 第 0 段

一般援引见 `CA:17731@RTC17731.200569137/0`。[加州 §17731](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17731.)

- `CA:17731@RTC17731.200569137/1` 排除 `US:692/d/2`。[加州 §17731](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17731.) · [IRC §692](https://uscode.house.gov/us/usc/t26/s692/)
- `CA:17732@RTC17732.199998746/0` 排除 `US:642/b`。[加州 §17732](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17732.) · [IRC §642](https://uscode.house.gov/us/usc/t26/s642/)
- `CA:17734.6@RTC17734.6.200569137.6/0` 排除 `US:646`。[加州 §17734.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17734.6.) · [IRC §646](https://uscode.house.gov/us/usc/t26/s646/)
- `CA:17760@RTC17760.200569138/0` 排除 `US:684`。[加州 §17760](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17760.) · [IRC §684](https://uscode.house.gov/us/usc/t26/s684/)

### 个人所得税　RTC §17851 第 0 段

一般援引见 `CA:17851@RTC17851.199998747/0`。[加州 §17851](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17851.)

- `CA:17856@RTC17856.200318514/0` 排除 `US:751/d/3`。[加州 §17856](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17856.) · [IRC §751](https://uscode.house.gov/us/usc/t26/s751/)
- `CA:17857@RTC17857.199998750/0` 排除 `US:751/e`。[加州 §17857](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17857.) · [IRC §751](https://uscode.house.gov/us/usc/t26/s751/)

### 个人所得税　RTC §18031 第 0 段

一般援引见 `CA:18031@RTC18031.199387327/0`。[加州 §18031](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18031.)

- `CA:18038@RTC18038.200318520/0` 排除 `US:1040`。[加州 §18038](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18038.) · [IRC §1040](https://uscode.house.gov/us/usc/t26/s1040/)
- `CA:18038.4@RTC18038.4.199832240/0` 排除 `US:1045`。[加州 §18038.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18038.4.) · [IRC §1045](https://uscode.house.gov/us/usc/t26/s1045/)
- `CA:18039@RTC18039.200318521/1` 排除 `US:1052/c`。[加州 §18039](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18039.) · [IRC §1052](https://uscode.house.gov/us/usc/t26/s1052/)
- `CA:18042@RTC18042.202523160/3` 排除 `US:1042/g`。[加州 §18042](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18042.) · [IRC §1042](https://uscode.house.gov/us/usc/t26/s1042/)
- `CA:18045@RTC18045.202523161/0` 排除 `US:1061`。[加州 §18045](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18045.) · [IRC §1061](https://uscode.house.gov/us/usc/t26/s1061/)

### 个人所得税　RTC §18151 第 0 段

一般援引见 `CA:18151@RTC18151.199387329/0`。[加州 §18151](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18151.)

- `CA:18152@RTC18152.201892197/0` 排除 `US:1202`。[加州 §18152](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18152.) · [IRC §1202](https://uscode.house.gov/us/usc/t26/s1202/)

### 公司税　RTC §23711 第 0 段

一般援引见 `CA:23711@RTC23711.202523185/0`。[加州 §23711](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23711.)

- `CA:23711@RTC23711.202523185/13` 排除 `US:529/c/3/E`。[加州 §23711](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23711.) · [IRC §529](https://uscode.house.gov/us/usc/t26/s529/)

### 公司税　RTC §23734 第 0 段

一般援引见 `CA:23734@RTC23734.199387739/0`。[加州 §23734](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23734.)

- `CA:23734@RTC23734.199387739/1` 排除 `US:513/g`。[加州 §23734](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23734.) · [IRC §513](https://uscode.house.gov/us/usc/t26/s513/)

### 公司税　RTC §23740 第 0 段

一般援引见 `CA:23740@RTC23740.200025234/0`。[加州 §23740](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23740.)

- `CA:23740@RTC23740.200025234/1` 排除 `US:4911/a/1`。[加州 §23740](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23740.) · [IRC §4911](https://uscode.house.gov/us/usc/t26/s4911/)

### 公司税　RTC §23800 第 0 段

一般援引见 `CA:23800@RTC23800.20032684/0`。[加州 §23800](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23800.)

- `CA:23806@RTC23806.202523186/2` 排除 `US:1371/d`。[加州 §23806](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23806.) · [IRC §1371](https://uscode.house.gov/us/usc/t26/s1371/)
- `CA:23806@RTC23806.202523186/5` 排除 `US:1371/f`。[加州 §23806](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23806.) · [IRC §1371](https://uscode.house.gov/us/usc/t26/s1371/)

### 公司税　RTC §24307 第 0 段

一般援引见 `CA:24307@RTC24307.201535930/0`。[加州 §24307](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24307.)

- `CA:24307@RTC24307.201535930/2` 排除 `US:108/b/2/G`。[加州 §24307](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24307.) · [IRC §108](https://uscode.house.gov/us/usc/t26/s108/)
- `CA:24307@RTC24307.201535930/10` 排除 `US:108/i`。[加州 §24307](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24307.) · [IRC §108](https://uscode.house.gov/us/usc/t26/s108/)

### 公司税　RTC §24343 第 0 段

一般援引见 `CA:24343@RTC24343.20193922/0`。[加州 §24343](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24343.)

- `CA:24343.7@RTC24343.7.20023548/0` 排除 `US:162/k/2/A/ii`。[加州 §24343.7](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24343.7.) · [IRC §162](https://uscode.house.gov/us/usc/t26/s162/)

### 公司税　RTC §24344 第 0 段

一般援引见 `CA:24344@RTC24344.202523189/0`。[加州 §24344](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24344.)

- `CA:24344@RTC24344.202523189/5` 排除 `US:163/j`。[加州 §24344](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24344.) · [IRC §163](https://uscode.house.gov/us/usc/t26/s163/)

### 公司税　RTC §24369.4 第 0 段

一般援引见 `CA:24369.4@RTC24369.4.200569164/0`。[加州 §24369.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24369.4.)

- `CA:24369.4@RTC24369.4.200569164/7` 排除 `US:198/h`。[加州 §24369.4](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24369.4.) · [IRC §198](https://uscode.house.gov/us/usc/t26/s198/)

### 公司税　RTC §24451 第 0 段

一般援引见 `CA:24451@RTC24451.199387340/0`。[加州 §24451](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24451.)

- `CA:24456@RTC24456.199111782/0` 排除 `US:306/f`。[加州 §24456](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24456.) · [IRC §306](https://uscode.house.gov/us/usc/t26/s306/)
- `CA:24457@RTC24457.2025231104/0` 排除 `US:312/k/3/B/ii`。[加州 §24457](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24457.) · [IRC §312](https://uscode.house.gov/us/usc/t26/s312/)
- `CA:24459@RTC24459.2025231105/0` 排除 `US:382/n`。[加州 §24459](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24459.) · [IRC §382](https://uscode.house.gov/us/usc/t26/s382/)
- `CA:24459@RTC24459.2025231105/1` 排除 `US:382/d/3`。[加州 §24459](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24459.) · [IRC §382](https://uscode.house.gov/us/usc/t26/s382/)
- `CA:24471.5@RTC24471.5.2025231108/0` 排除 `US:381/c/20`。[加州 §24471.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24471.5.) · [IRC §381](https://uscode.house.gov/us/usc/t26/s381/)

### 公司税　RTC §24661 第 0 段

一般援引见 `CA:24661@RTC24661.1994124366/0`。[加州 §24661](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24661.)

- `CA:24661.6@RTC24661.6.2025231112/0` 排除 `US:451/k`。[加州 §24661.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24661.6.) · [IRC §451](https://uscode.house.gov/us/usc/t26/s451/)

### 公司税　RTC §24692 第 0 段

一般援引见 `CA:24692@RTC24692.201915927/0`。[加州 §24692](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24692.)

- `CA:24692@RTC24692.201915927/1` 排除 `US:469/c/7`。[加州 §24692](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24692.) · [IRC §469](https://uscode.house.gov/us/usc/t26/s469/)

### 公司税　RTC §24721 第 0 段

一般援引见 `CA:24721@RTC24721.2025231115/0`。[加州 §24721](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24721.)

- `CA:24721@RTC24721.2025231115/1` 排除 `US:481/d`。[加州 §24721](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24721.) · [IRC §481](https://uscode.house.gov/us/usc/t26/s481/)

### 公司税　RTC §24905 第 0 段

一般援引见 `CA:24905@RTC24905.199387779/0`。[加州 §24905](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24905.)

- `CA:24905@RTC24905.199387779/1` 排除 `US:988/a/3`。[加州 §24905](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24905.) · [IRC §988](https://uscode.house.gov/us/usc/t26/s988/)

### 公司税　RTC §24990 第 0 段

一般援引见 `CA:24990@RTC24990.199387347/0`。[加州 §24990](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24990.)

- `CA:24402@RTC24402.2000862154/16` 排除 `US:1223/4`。[加州 §24402](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24402.) · [IRC §1223](https://uscode.house.gov/us/usc/t26/s1223/)
- `CA:24990.5@RTC24990.5.2025231118/1` 排除 `US:1212/a/1/A`。[加州 §24990.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24990.5.) · [IRC §1212](https://uscode.house.gov/us/usc/t26/s1212/)
- `CA:24990.5@RTC24990.5.2025231118/2` 排除 `US:1212/a/4`。[加州 §24990.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=24990.5.) · [IRC §1212](https://uscode.house.gov/us/usc/t26/s1212/)
