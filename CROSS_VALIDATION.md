# 和其他税法项目的交叉验证

**我们正在用同一套 Lean 4 模型和五个开源项目交叉验证。** 对同一事项，先固定代码、年度、申报身份和合成事实，比较中间数及最终结果。出现差异后，查当年法条、施行日期、规章和报税表。下表的计数单位各不相同。一个条文可能对应许多金额，一个金额也可能同时用到几条法律。[逐条法律复核](SECTION_REVIEWS.md) · [法律冲突笔记](LAW_CONFLICTS.md)

| 对照项目 | 实际比较 | 差异和处理 |
|---|---|---|
| [us-tax-model](#emmilco) | 557 份 2025 申报，逐份对照 16 行 | 改正贷款利息和可退子女抵免的取整。[16 份总税不同](#totals-16)，各按其精度复算均相符。 |
| [PolicyEngine US](#pe) | 五种身份的联邦、加州及附加税，共 1,529,670 个金额 | 按 IRS 和 FTB 原表复算全部吻合。与模拟值的 716,514 处整美元差异来自税表、运算次序和浮点精度。照护福利另有 3 例，请见[联邦专项对照](#federal)。 |
| [us-tax-code-lean](#kavanagh) | 11 个联邦条文，111 组事实 | 76 组不同，其中 57 组集中在 §1 的税阶。追查 §1012 暴露了本项目的计划股票日期问题。 |
| [CraneQ](#craneq) | 7 个联邦入口，共 9,738 次，外部适用 2024 年 | 49 次差额均能由年度调额解释。另按券商规章补上了负处置收入。 |
| [RuleSpec US](#federal) | 联邦 29 组同年度输出、[加州](#california) 12 个条号的 25 项推导 | 联邦 29 组和加州 124 个可比输出均相符。另列了输入不足、适用期、结论冲突和临时适配后的税额。 |

每一节给出复跑命令、固定版本和原始法源。脚本在 Linux devbox 使用本项目的 Lean 4.35.0。先在源码根目录运行 `lake build taxlaw`。对照仓库各用自己的依赖与编译器。对外部文件的临时适配、运行失败和仅核对计算函数的情形均在对应章节标明。[脚本目录](validation/) · [安装 Lean](https://github.com/leanprover/lean4/releases/tag/v4.35.0)

<a id="emmilco"></a>

## 与 emmilco/us-tax-model 对照 2025 年美国个人所得税

在 devbox 上，557 份合成申报全部经本项目的 `Personal.calculate` 和外部项目的 `taxeval` 计算。外部项目固定在 `8f258a317d13d49d87bf7bce0a396355e24b9250`，其 Lean 与 TypeScript 解释器共用税表规则，逐份在工资和下列 16 行得到完全相同的结果。[外部 Lean 入口](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/lean/Main.lean#L189) · [TypeScript 入口](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/engine/src/eval.ts#L81) · [默认事实与输入处理](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/engine/src/fixture-inputs.ts#L209)

### 查表与申报

- 查表时，对每档首尾两个整美元输入，直接比较本项目查表函数与对方的 2025 数据。普通所得税 2,062 档 × 5 种申报身份 × 2 个端点，共 20,620 个。劳动所得抵免（EIC）1,376 档 × 2 类申报身份 × 4 种子女人数 × 2 个端点，共 22,016 个。**42,636 个全部相同**。查表端点检验仅覆盖金额函数。[固定版查表数据](https://github.com/emmilco/us-tax-model/tree/8f258a317d13d49d87bf7bce0a396355e24b9250/tables/2025) · [IRS 税表及计算表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=68) · [IRS EIC 表](https://www.irs.gov/pub/irs-prior/p596--2025.pdf#page=29)
- 家庭案例涵盖单身、夫妻合报、夫妻分报、户主、合格遗属。输入含工资、自雇、利息、股息、资本损益、社保、HSA、学生贷款、逐项扣除及 Schedule 1-A 四项扣除。案例预设申报身份、费用和子女关系等基础资格，有效的社保号码，合报家庭由一人取得工资，且本批替代最低税均为零。子女税收抵免采用 Schedule 8812。比较 1040 第 6b、11b、12e、13a、13b、14、15、16、19、21、22、23、24、27a、28、32 行，共 **8,912 对**。单独校验第 1z 行等于输入工资。[外部 1040 规则](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/forms/2025/f1040.yaml#L829) · [IRS 1040](https://www.irs.gov/pub/irs-prior/f1040--2025.pdf)

| 比较结果 | 修订前 | 修订后 |
| --- | ---: | ---: |
| 金额精确相同 | 8,142 | 8,153 |
| 外部金额取整美元后相同 | 717 | 719 |
| 取整后仍有差额 | 53 | 40 |
| 至少一行取整后有差额的申报 | 26 | 21 |
| 第 24 行总税取整后有差额的申报 | 17 | 16 |
| 第 32 行合计取整后有差额的申报 | 1 | 0 |

两项修订共改变 5 份申报。一份总税下降 11 美元，一份可退抵免增加 1 美元，另三份仅 AGI 与应税额各下降 1 美元。修订后仍有 21 份存在逐行差异，其中 16 份影响总税，其余 5 份的差额发生在学生贷款、老年人扣除与自雇营业所得的计算过程中。

所有被比较的行均有数值。本项目按整美元申报，外部模型保留美分。表中第二、三行按外部每个结果单独取最近整美元，恰半美元向上。先取整再计算下一行可能跨越税档。IRS 允许全表采用整美元，要求同一行合并多笔金额时先合计后取整。合成输入集中在门槛附近，统计范围限于给定事实与所列报表行。[1040 说明第 23 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=23) · [26 CFR §301.6102-1(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6102-1.pdf#page=2)

<a id="totals-16"></a>

### 16 份总税差异，哪一边算对了

**这 16 份都能按各自的填表规则复算。** 在所列事实下，未发现一方违反税额公式。第 24 行是第 22 行与第 23 行之和。若整份申报用整美元，分别填在各表的金额可先取整。同一行合计多笔原始金额时，先保留美分相加。保留美分申报时，直接对比外部项目的原数。只在最后取整只能衡量差额，不能模拟一份逐行取整的申报。[IRC §6102](https://uscode.house.gov/us/usc/t26/s6102/) · [26 CFR §301.6102-1(b)–(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6102-1.pdf#page=2) · [1040 说明第 23 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=23) · [1040 第 2 页](https://www.irs.gov/pub/irs-prior/f1040--2025.pdf#page=2)

[独立复算脚本](validation/verify_1040.py) 从合成事实出发，用分数按 IRS 公式和表格对应行计算。两个项目各 16 行 × 16 份，**512 个金额逐项相符**。表内为美元，末列是本项目减去外部总税取整值。结论限于这 16 份申报的对照行。

| 申报编号 | 身份 | 本项目第 24 行 | 外部第 24 行 | 整美元差 |
|---|---|---:|---:|---:|
| `student-edge.485` | 单身 | 9,605 | 9,594.00 | +11 |
| `senior-edge.487` | 合报 | 11,828 | 11,823.00 | +5 |
| `business.474` | 单身 | 33,480 | 33,480.53 | −1 |
| `surtax.61` | 单身 | 37,473 | 37,472.07 | +1 |
| `surtax.124` | 合报 | 38,540 | 38,539.07 | +1 |
| `surtax.125` | 合报 | 75,854 | 75,853.46 | +1 |
| `surtax.187` | 分报 | 19,473 | 19,472.07 | +1 |
| `surtax.250` | 户主 | 31,744 | 31,743.07 | +1 |
| `surtax.310` | 合格遗属 | 38,722 | 38,721.07 | +1 |
| `surtax.313` | 合格遗属 | 38,990 | 38,989.07 | +1 |
| `surtax.314` | 合格遗属 | 76,304 | 76,303.46 | +1 |
| `gain.499` | 单身 | 53,021 | 53,020.08 | +1 |
| `gain.511` | 合报 | 38,682 | 38,681.08 | +1 |
| `gain.523` | 分报 | 53,696 | 53,695.08 | +1 |
| `gain.535` | 户主 | 48,762 | 48,761.08 | +1 |
| `gain.547` | 合格遗属 | 39,132 | 39,131.08 | +1 |

**逐份查的项目。** 按申报身份选标准或逐项扣除，重算普通税、优惠税率所得、子女抵免及其他税。在这些特定事实下，AMT 所得不高于 AGI，豁免额未递减。即使将扣除豁免后的全部正额按 28% 计，也低于普通税。16 份没有新增 AMT。[§3 查表规则](https://uscode.house.gov/us/usc/t26/s3/) · [1040 查表与计算表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=80) · [Schedule 8812 第 5–14 行](https://www.irs.gov/pub/irs-prior/f1040s8--2025.pdf) · [Form 6251 第 1–11 行](https://www.irs.gov/pub/irs-prior/f6251--2025.pdf)

### §221 两个 11 美元边界

单身，35 岁，可独立申报，工资是唯一收入，2025 年支付合格学生贷款利息 2,500 美元。无 §529 免税收益、境外收入或其他调整。逐项扣除只有当年实付州所得税，可含往年欠税。表内单位为美元，税款是 1040 第 24 行。[IRS 州税扣除](https://www.irs.gov/pub/irs-prior/i1040sca--2025.pdf#page=3)

| 案例 | 工资／MAGI | 实付州税 | 本项目修订前税款 | 本项目修订后税款 | 外部项目税款 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `student-edge.484` | 85,003 | 15,754 | 9,605 | 9,594 | 9,594 |
| `student-edge.485` | 85,005 | 15,756 | 9,605 | 9,605 | 9,594 |

- **85,003 美元的旧错误已修正。** 削减额为 2,500 × 3 / 15,000 = 0.50。旧算法先把削减额取为 1，得出扣除 2,499、AGI 82,504、应税额 66,750。现在将实际保留的 2,499.50 取为 2,500，AGI 为 82,503，应税额 66,749。税表从 9,605 降至 9,594。对方将比率取为 0.000，最后也扣除 2,500。[税表第 76 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=76)
- **85,005 美元的差额受比率精度和填表取整共同影响。** 工作表规定保留至少三位小数。本项目使用精确的 5 / 15,000，扣除 2,499⅙ 取为 2,499，AGI 为 82,506，应税额 66,750。对方保留三位，比率为 0.000，扣除 2,500，AGI 为 82,505，应税额 66,749。两种比率精度均达到工作表要求。[§221(b)](https://uscode.house.gov/us/usc/t26/s221/) · [IRS 工作表第 7–9 行](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=99) · [Pub. 970 工作表 4-1](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=35) · [外部三位小数规则](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/forms/2025/sli.yaml#L557)

这份申报只改变第 7 行的比率精度和报表金额精度，四种复算如下。每格依次为第 15 行应税所得和第 24 行税额。第 7 行至少保留三位小数。以精确比率计算时，保留美分也会使应税所得落回低一档。没有证据表明必须把本项目调成 9,594 美元。

| 第 7 行比率 | 整美元申报 | 保留美分申报 |
|---|---:|---:|
| 精确的 5 / 15,000 | 66,750 → 9,605 | 66,749.83 → 9,594 |
| 三位小数 0.000 | 66,749 → 9,594 | 66,749.00 → 9,594 |

### §24 可退子女抵免

户主，35 岁，全年与三名 3 岁的合格子女同住。一份普通 W-2 工资 1,000 美元，第 4 栏 62、第 6 栏 14.50。除银行利息外无其他收入。银行利息为 11,950 时，EIC 为 461，可退子女抵免为零。增加到 11,951 时，EIC 因投资收入超额归零。三子女替代算法取工资税 76.50。旧程序把两项分别截去小数，只给 76。修订后合并取整为 **77**，与外部 76.50 取整后的结果相同。联邦总税两例均为零。实际申报须依据 W-2 和调整后的扣缴金额，工资税估算限于与实际扣缴相符的情况。[IRS Schedule 8812 第 21–27 行](https://www.irs.gov/pub/irs-prior/f1040s8--2025.pdf#page=2) · [IRS 投资收入限额](https://www.irs.gov/pub/irs-prior/p596--2025.pdf#page=6) · [EIC 取值](https://www.irs.gov/pub/irs-prior/p596--2025.pdf#page=29) · [外部 Schedule 8812](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/forms/2025/s8812.yaml#L856)

按年工资估算与逐次扣缴还可能相差一美分。同样的 1,000 美元若分四次支付 245、245、245、265，逐次算雇员 Medicare 并取至美分，合计为 3 × 3.55 + 3.84 = 14.49。加上社保税 62 后是 76.49，这时第 21 行取 76。仅给年工资或工资税基时，程序估算为 76.50。实际扣缴额须从 W-2 核实。[IRS 工资税取整](https://www.irs.gov/pub/irs-prior/p15--2025.pdf#page=39) · [Form 941 第 7 行](https://www.irs.gov/pub/irs-prior/i941--2025.pdf#page=10)

### 其他总税差额

- **一份差 5 美元。** 夫妻合报，双方年满 65 岁，工资 150,009，逐项扣除州所得税 38,011。老年人扣除每人减少 0.54。本项目 Schedule 1-A 第 34 行先把 0.54 填为 1，第 35 行每人 5,999，总计 11,998，应税额恰达 100,000，转用计算公式，税为 11,828。外部每人 5,999.46，应税额 99,999.08，查表得税 11,823。[Schedule 1-A 第 31–38 行](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf#page=2) · [1040 税表末档及下一页计算表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=79) · [外部老年人扣除](https://github.com/emmilco/us-tax-model/blob/8f258a317d13d49d87bf7bce0a396355e24b9250/forms/2025/s1a.yaml#L2543)
- **13 份多 1 美元。** 8 份有工资、利息及合格股息，5 份有工资、资本利得及合格股息。例如单身工资 200,500、利息 333、合格股息 1,000，附加 Medicare 税 4.50，净投资所得税 50.654。按两张附表分别报 5、51，联邦总税 37,473。外部保留美分，总税 37,472.07。[Form 8959](https://www.irs.gov/pub/irs-prior/f8959--2025.pdf) · [Form 8960](https://www.irs.gov/pub/irs-prior/f8960--2025.pdf) · [股息与资本利得工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=38)
- **一份少 1 美元。** 单身工资 176,000，自雇利润 10,001，适用合格营业收入扣除。本项目普通税 33,200、自雇税 280，总计 33,480。对方两项为 33,200.29 和 280.24，总计 33,480.53。[Schedule SE](https://www.irs.gov/pub/irs-prior/f1040sse--2025.pdf) · [Form 8995](https://www.irs.gov/pub/irs-prior/f8995--2025.pdf)

**附加税的两个门槛。** 8 份 `surtax` 都有 $333 利息和 $1,000 合格股息。5 份 `gain` 都有 $500 合格股息、$2,510 长期利得、$100 短期亏损，故优惠税率部分为 $2,910，按 15% 算得 $436.50。先核对普通税和优惠税的较小值，再分别把 8959 第 18 行及 8960 第 17 行转入 Schedule 2 第 11、12 行。例如合格遗属 `surtax.310` 的工资 $249,500，附加 Medicare 门槛是 $200,000，税 $445.50。净投资所得税门槛是 $250,000，超出 $833，税 $31.654。整美元申报为 $446 + $32，保留美分为 $445.50 + $31.65。把两个门槛写成同一个会错。[§1(h)](https://uscode.house.gov/us/usc/t26/s1/) · [§3101(b)(2)](https://uscode.house.gov/us/usc/t26/s3101/) · [§1411(a)–(b)](https://uscode.house.gov/us/usc/t26/s1411/) · [Schedule 2](https://www.irs.gov/pub/irs-prior/f1040s2--2025.pdf)

**自雇的每一步。** `business.474` 的社保税基只剩 $100。$10,001 乘 92.35% 得 $9,235.9235。按两种精度填 Schedule SE，第 10、11 行分别是 $12 + $268 和 $12.40 + $267.84。第 13 行可扣一半为 $140 和 $140.12。Form 8995 的营业收入扣除为 $1,972 和 $1,972.18，应税所得为 $168,139 和 $168,138.70。用 24% 减 $7,153 得到上列普通税。[§1401](https://uscode.house.gov/us/usc/t26/s1401/) · [§1402](https://uscode.house.gov/us/usc/t26/s1402/) · [§164(f)](https://uscode.house.gov/us/usc/t26/s164/) · [§199A](https://uscode.house.gov/us/usc/t26/s199A/) · [Form 8995 说明第 2 页](https://www.irs.gov/pub/irs-prior/i8995--2025.pdf#page=2)

### 复跑申报对照

外部项目使用固定提交指定的 Lean 4.29.1。本项目使用 Lean 4.35.0。用固定提交的干净副本重新生成表格并编译。`EMMILCO`、`TAX_PROJECT` 分别是外部项目和本项目的绝对路径，`RESULTS` 指向单独的临时输出目录，`LEAN429` 和 `LEAN435` 分别指向编译器的安装目录。复跑使用 Python 3.10 或更高版本。脚本核对外部提交、已跟踪文件以及 94 份生成表格的合并摘要。[脚本](validation/compare_emmilco.py) · [本项目算例](validation/CompareEmmilco.lean) · [外部输入转换](validation/compare_emmilco.mjs)

```sh
ADAPTERS="$TAX_PROJECT/validation"
cd "$EMMILCO"
npm ci --ignore-scripts --no-audit --no-fund
node_modules/.bin/tsc -p engine
node engine/dist/main.js build --year 2025
cd lean
"$LEAN429/bin/lake" build taxeval
cd "$TAX_PROJECT"
"$LEAN435/bin/lake" build +TaxLaw.Households
python3 "$ADAPTERS/compare_emmilco.py" "$TAX_PROJECT" "$EMMILCO" "$RESULTS" --lean "$LEAN435/bin/lean"
python3 "$ADAPTERS/verify_1040.py" "$RESULTS/comparison.json"
```

`comparison.json` 含每份事实、双方金额、逐行差额分类和查表差额。`upstream-inputs.jsonl` 保留实际传给对方的事实。另有三条 Lean 回归证明，经 `Personal.calculate` 的默认工资及显式工资税基验证两组贷款案例与两组利息收入案例。[联算回归证明](TaxLaw/ReturnRounding.lean) · [贷款金额证明](TaxLaw/IndependentLoan.lean)


要复现修订前数字，用本页脚本，将传给它的第一个目录换为旧版本，先在旧目录执行 `lake build +TaxLaw.Households`。修订前计算所引用的 76 份源码已与该提交逐份核对。两次使用同一份上游输入，结果文件 `comparison.json` 的 SHA-256 分别为 `11178812f29ccd68b00001c8e589292a64e7e301b84ae4855f9fee4f2bae01b6` 和 `71531f0678a129077b7798427139bfe95d41e42ac2dd708276012e8d348db36c`。[修订前版本](https://github.com/Trinkle23897/lean-us-ca-tax/tree/28757f981d21749785059ac210a52e8194612bf1)

<a id="pe"></a>

## PolicyEngine US 的普通所得税与加州附加税

2025 年，已知整美元应税所得，普通全年个人申报，无资本利得优惠、§911 境外所得排除及特殊算法。分别核对单身、合报、分报、户主、合资格生存配偶。对照版本为 PolicyEngine US 2.162.1 和 core 3.37.2。[固定源码](https://github.com/PolicyEngine/policyengine-us/tree/50af7fba6908a17bff784c297440acd179252136) · [复跑脚本](validation/cross_policyengine.py)

单身、应税所得恰好 **$100,000** 时，联邦转用工作表，双方税额均为 **$16,914**。加州在这一美元仍用税表，Form 540 第 31 行为 **$5,736**。PolicyEngine 按边际税率连续计算，整美元金额为 **$5,739**。这是同一税年、同一收入下，州和联邦各自的查表边界。[IRS 第 16 行](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=36) · [FTB 第 31 行](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html) · [加州税表末行](https://www.ftb.ca.gov/forms/2025/2025-540-taxtable.pdf#page=5)

每种身份测了 101,978 个收入水平。$0 到 $100,000 逐美元检查，再取至 $2,000,000 的样本，包括每个税档的起点及前后各一美元。表中比较 PolicyEngine 模拟结果四舍五入为整美元后的数值和项目实际算出的整美元税额。列出的差异类别互不重复。

| 比较事项 | 比较数 | 相同 | 使用税表与连续税率的差异 | 按加州计算步骤取整的差异 | 浮点精度差异 | 最大绝对差 |
|---|---:|---:|---:|---:|---:|---:|
| 联邦普通所得税 | 509,890 | 93,084 | 416,703 | 0 | 103 | $6 |
| 加州抵免前普通所得税 | 509,890 | 210,182 | 299,646 | 53 | 9 | $5 |
| 加州超过 $1,000,000 部分的 1% 附加税 | 509,890 | 509,890 | 0 | 0 | 0 | $0 |

### 差异的依据

- **税表。** 独立读取 IRS 的 2,062 行、FTB 的 1,001 行原表，按区间与身份逐美元核对。联邦查表区间的右端不计入，加州两端均计入。单身应税所得 $48,500 时，联邦表列 $5,590，按税率连续计算得 $5,584。[IRC §3](https://uscode.house.gov/us/usc/t26/s3/) · [IRS 原表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=68) · [加州 RTC §17048](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17048.) · [FTB 原表](https://www.ftb.ca.gov/forms/2025/2025-540-taxtable.pdf)
- **加州超过 $100,000。** FTB 示例先把当档增量算到分，加上表列税额，再取整美元。单身 $107,977 时，连续结果 $6,480.499。按 FTB 的步骤得 $6,480.50，报 $6,481。直接取整会得 $6,480。[FTB 税率表及计算示例](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)
- **浮点精度。** 单身应税所得 $880,652 时，联邦精确税额为 $282,861.49。PolicyEngine 输出的 `float32` 是 $282,861.50，取整后多一美元。脚本用千分之一美元保存连续分档金额，逐笔校验浮点差额。[IRS 2025 年税档](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=5) · [IRS 工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=80)

按官方税表、分档与申报步骤另算，三个项目的 **1,529,670 个行值**均与本项目相同。附加税单独核算。抵免、非居民分摊和最终应付或可退税额需要更多事实。[加州 RTC §17043](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17043.)

### 在开发机上复跑

在本项目根目录运行。先从上面的 IRS、FTB 链接下载对应年度的两份 PDF 和 540 手册 HTML 到 `../forms`。脚本核对 PDF 的 SHA-256 摘要、软件版本和计算相关文件的摘要。`--diff-csv` 可写出每一处差异。

```sh
lake build +TaxLaw.CheckFederalOrdinary +TaxLaw.CheckStateSchedule
python3.12 -m venv ../pe2025
../pe2025/bin/pip install 'policyengine-us @ git+https://github.com/PolicyEngine/policyengine-us.git@50af7fba6908a17bff784c297440acd179252136' \
  policyengine-core==3.37.2 pymupdf==1.26.3 beautifulsoup4
../pe2025/bin/python validation/cross_policyengine.py \
  --irs ../forms/i1040gi--2025.pdf --ftb ../forms/2025-540-taxtable.pdf \
  --booklet ../forms/2025-540-booklet.html --diff-csv ../ordinary-differences.csv
```

<a id="kavanagh"></a>

## 与 us-tax-code-lean 核对 2025 年联邦税

固定版本为 `kavanaghpatrick/us-tax-code-lean` 的 `c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1`。给双方的程序输入同一批合成事实，比较 **11 条、111 组**，35 组相同、76 组不同。57 组差异集中在同一个年度税阶问题。所比金额包括应纳税、可退抵免、扣除、税基和实现损益。不同金额各有适用前提，不能把它们相加成税额差。[对照版本](https://github.com/kavanaghpatrick/us-tax-code-lean/tree/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1)

| IRC | 组数 | 结果不同 | 本次比较的项目 |
|---|---:|---:|---|
| §1 | 64 | 57 | 七类申报身份的普通所得税 |
| §11 | 5 | 1 | 美国境内普通 C 公司税 |
| §24 | 3 | 3 | 一名子女的抵免总额与可退部分 |
| §63 | 5 | 5 | 可报基本标准扣除的个人 |
| §164 | 5 | 4 | 个人州所得税分项扣除 |
| §1001 | 9 | 0 | 实现额、可用税基和确认损益 |
| §1011 | 2 | 0 | 慈善低价转让及一般转让 |
| §1012 | 6 | 2 | 再投资计划股票的平均成本 |
| §1015 | 4 | 2 | 赠与财产的利得和损失税基 |
| §1031 | 4 | 1 | 同类房地产交换的实现额、确认额和新税基 |
| §1221 | 4 | 1 | 资产性质及音乐作品选择 |

### 会影响申报的差异

- **§§1、63 的年度。** 单身，工资及 AGI 均为 $65,750，无其他调整、抵免、优惠税率所得或附加税。2025 年基本标准扣除 $15,750，应税所得 $50,000，Form 1040 税表普通所得税 $5,920。对照版仅为 2024 年实现标准扣除，2025 年返回 $0。它的 §1 函数直接用 (a)–(e) 的原始档位，按 $65,750 得 $15,904.50。即使同算 $50,000，也得 $11,127。另取同为 $100,000 的应税所得，本项目得 $16,914，对照版得 $26,522。2025 年按 §1(j)、当年通胀调整和税表或计算表核算。[对照 §1](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1.lean#L117) · [对照 §63](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section63.lean#L1047) · [§1(j)](https://uscode.house.gov/us/usc/t26/s1/) · [2025 档位](https://www.irs.gov/irb/2024-45_IRB#REV-PROC-2024-40) · [2025 税表](https://www.irs.gov/instructions/i1040tt) · [2025 标准扣除](https://www.irs.gov/publications/p501)
- **§11 的负数输入。** 非负测试金额均按 21% 一致。扣除后为 −$1,000，直接把该数交给接口，本项目本年普通税 $0，对照版返回 −$210。负数体现亏损，另核 §172，不能直接据此要求 $210 退税。[对照 §11](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section11.lean#L86) · [§11](https://uscode.house.gov/us/usc/t26/s11/) · [Form 1120 Schedule J](https://www.irs.gov/instructions/i1120)
- **§24 的年度与退款顺序。** 单身，劳动所得和 AGI 均为 $42,000，一名 16 岁合格子女，满足号码和申领条件。可抵普通税分别为 $0、$1,000、$2,500。本项目的（总额，可退额）分别为（$1,700，$1,700）、（$2,200，$1,200）、（$2,200，$0）。对照版三组均为（$2,000，$2,000）。对照版采用旧金额，退款函数没有实施它声明的退款上限，也未先扣除已抵的普通税。[对照 §24](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section24.lean#L118) · [§24](https://uscode.house.gov/us/usc/t26/s24/) · [2025 Schedule 8812](https://www.irs.gov/pub/irs-prior/f1040s8--2025.pdf)
- **§164 的扣除限额。** 单身，MAGI $550,000，选所得税，已付个人州税 $50,000，本项目扣除 $25,000。对照函数只累加可扣税种，缺少 MAGI、申报身份和上限字段，输出 $50,000。联邦已婚分报、MAGI $270,000、州税 $42,000 时，适用限额为 `(40000 − 30% × 20000) / 2`，本项目 $17,000，对照 $42,000。[对照 §164](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section164.lean#L211) · [§164(b)(6)、(7)](https://uscode.house.gov/us/usc/t26/s164/) · [2025 Schedule A 说明](https://www.irs.gov/instructions/i1040sca)
- **§1012 的取得日期和账户。** 同一普通公司计划股两批各一股，成本 $10 和 $30，计划内买入，无单一账户选择，2025 年出售较早的一股。两批均在 2011 年取得时，按追溯修法和本项目新增 `IndependentBasis.reviewedRun` 主结果，税基 $10。原入口和对照版都得 $20。若分别在 2011、2013 年取得，原入口和新主结果均 $10，对照版仍 $20。对照版有区分账户的辅助函数，`determine_basis` 未调用它，直接平均传入的全部持仓。有效单一账户选择下两边均得 $20。按规章旧日期计算的差异详见本项目的争议说明。[对照 §1012](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1012.lean#L175) · [§1012(d) 及修法注](https://uscode.house.gov/us/usc/t26/s1012/) · [2025 Publication 550](https://www.irs.gov/publications/p550)
- **§1015 的赠与税比例。** 2025 年普通赠与，原税基 $69,000，市价 $119,000，减去年度排除后计税赠与 $100,000，归属本笔的已付赠与税 $40,000。增值占 50%，可加 $20,000，本项目税基 $89,000。对照版直接加赠与税得 $109,000。另复算 Publication 551 的 $50,000 赠与例。本项目用完整比例 30,000/31,000，末步舍入至美分，得 $26,019.35。IRS 算例先将比例舍为 0.97，列 $26,033。对照版得 $26,220。税法写明比例，IRS 算例的提前舍入是否适用于其他交易仍需另核。[对照 §1015](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1015.lean#L125) · [§1015(d)(6)](https://uscode.house.gov/us/usc/t26/s1015/) · [IRS 赠与税算例](https://www.irs.gov/publications/p551)
- **§1031 的补付现金。** 合格境内投资房地产交换，同期交割，无债务、其他费用或折旧追回。旧税基 $500，另付 $100，取得市价 $750 的新资产。Form 8824 第 18 行应计 $600，本项目实现利得 $150，对照版得 $250。两边当期确认利得均 $0，新税基均 $600。脚本另用同一 Lean 编译器导入双方原始模块，证明在给定换算下，任意输入的对照实现额减本项目实现额恒等于另付款。税表应传已核的净付或净收数。[对照 §1031](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1031.lean#L51) · [2025 Form 8824 第 15–25 行](https://www.irs.gov/pub/irs-prior/f8824--2025.pdf#page=2)
- **§1221 的作者选择。** 音乐作者出售亲自创作的作品，无其他排除。未选择时两边均作非资本资产。有效选择按 §1221(b)(3) 处理时，本项目作资本资产。对照版未接收该选择，仍按作者持有的创作物排除。[对照 §1221](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1221.lean#L58) · [§1221(b)(3)](https://uscode.house.gov/us/usc/t26/s1221/)

§1001 的出售有全额确认，比较一般财产和含有继承税基的终身权益，另区分是否在同一交易中转移全部权益。§1011 比较税基 $6,000、市价 $30,000、售价 $10,000，准用 §170 时分配 $2,000 税基，一般出售保留 $6,000。两条共 11 组相同。[对照 §1001](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1001.lean#L99) · [对照 §1011](https://github.com/kavanaghpatrick/us-tax-code-lean/blob/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode/Section1011.lean#L90) · [§1001](https://uscode.house.gov/us/usc/t26/s1001/) · [§1011](https://uscode.house.gov/us/usc/t26/s1011/)

### 执行范围与复跑

对照仓库 `src/TaxCode` 里有 750 个按条号命名的主文件。剔除注释、字符串和 `Currency` 单一定义后，51 个文件还能找到 `def`，其中也包括辅助函数。§§1091、1202、1211、1212、1222、1411 的主文件未提供可直接对算的对应税务函数。此比较限表列条文和观察项，全年原始交易账簿和家庭申报资料均未使用。[主文件目录](https://github.com/kavanaghpatrick/us-tax-code-lean/tree/c666da3ccd0ce0e6c00cb0a3dc77f9984066f3d1/src/TaxCode)

在 devbox 独立抓取固定提交并逐字节核对源文件与归档。分别使用本项目的 Lean 4.35 和对照版的 4.27.0-rc1。对照版 §§63、1031、1221 原文件可编译，其中 §63 的两项其他命题仍有 `sorry`，计算基本标准扣除的函数没有这一依赖。Mathlib 的两处二进制缓存均无法通过 TLS 下载。另八条按 SHA-256 校验后取出原始类型和计算函数，在原工具链运行。脚本列出行号，并为 §§24、1015 补标准整数运算和可判定实例。保留原始计税表达式。执行范围限这些计算，未重建对照仓库的整套证明。§24 按其参数的美元数输入，输出统一为美分。§1221 用 0、1 表示否、是。

以下的 `project` 指已构建的本项目，`external` 指所列提交的对照目录。在 devbox 上指定 Lean 4.35.0 和 4.27.0-rc1 的可执行文件路径及临时目录，使用 Python 3.10 或更高版本。[复算脚本](validation/kavanagh_compare.py)脚本核验所用外部源码摘要，输出逐例 JSON。新 §1012 的主结果存入 `local`，原结果另列 `local_prior`。本次输出 SHA-256 为 `882c5f084b23f78f4612c8e6878bf7503deb2c573fa61665106454e25ce42ff6`。

```sh
python3 "$project/validation/kavanagh_compare.py" "$project" "$external" "$lean435" "$lean427" "$scratch" > results.json
```

<a id="craneq"></a>

## CraneQ 的七个联邦税入口

CraneQ 用 Lean 实现了七个联邦税入口。核对版本为 `craneq-io/engine@59fa4f59fd331b738f4eca1cff2b6bed1e6dd592`。它的七个入口都限定美国联邦 2024 日历年。分别传入完整的 2025 年事实，七个都返回 `outsideScope`。改回 2024 年并各去掉一项必要事实，七个都返回 `unresolved`。[入口及年度清单](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/coverage/rules.json) · [年度和辖区检查](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/Framework.lean#L39-L50)

两边各用自身支持的税年，保持对应的身份、资格、事件相对于税年的时点和金额一致。合成事实在 devbox 上经 Lean 4.35.0 实际计算 **9,738 次**，按入口计数，同一笔交易可用于多个检查。**9,689 次直接一致，49 次相差法定年度调额。** 以下数量不含另做的范围、缺项及计价精度检查。

| CraneQ 入口 | 次数 | 本项目比较的结果 |
|---|---:|---|
| [Section7703.evaluate2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/IRC/Section7703.lean#L46-L81) | 20 | `CheckFederalMarriage.marriage` 的认定时点与 §7703(a) 婚姻身份 |
| [Section63.basic2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/IRC/Section63.lean#L23-L43) | 5 | `CheckFederalStandard.taxable` 的五种申报身份基本额 |
| [Section63.standard2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/IRC/Section63.lean#L45-L55) | 44 | 同一入口的 `standardCents`，涵盖本人及合格配偶的年龄、失明组合 |
| [Section1001.realized2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/IRC/Section1001.lean#L12-L30) | 225 | `CheckFederalSale.sale` 采用同一税基算出的有符号损益 |
| [PropertyBasis.adjusted2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/IRC/PropertyBasis.lean#L21-L50) | 450 | 购入价加资本支出，或经 `Disposition.giftBasis` 算出的受赠资产两种税基 |
| [PropertyBasis.realized2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/IRC/PropertyBasis.lean#L52-L67) | 7,788 | 两种取得方式下的现金出售，含各税基、相邻一美分和区间中点 |
| [Form8949.columnH2024](https://github.com/craneq-io/engine/blob/59fa4f59fd331b738f4eca1cff2b6bed1e6dd592/CraneQ/US/Forms/Form8949.lean#L14-L23) | 1,206 | `CheckFederalCapital.capital` 汇总前的单笔损益，持有至周年当日及次日分别记入短期和长期 |

### 年度、身份和金额口径

- **§63。** 单身或夫妻分报的基本额从 14,600 增至 15,750 美元，户主从 21,900 增至 23,625 美元，合报或合格生存配偶从 29,200 增至 31,500 美元。65 岁或失明各计一次，每项从 1,550 增至 1,600 美元，未婚且非合格生存配偶者从 1,950 增至 2,000 美元。合报夫妻两人均满 65 岁且失明，标准扣除从 35,400 增至 37,900 美元。CraneQ 要求事先认定可用普通标准扣除，并由调用者填入全部附加额。分报样例的配偶无收入、无独立申报、具备税号且他人不能申报其为受扶养人。受扶养人限额、列举扣除、灾害损失和 §151 的老年人额外扣除均在此次比较范围以外。[2024 年金额 §3.15](https://www.irs.gov/pub/irs-drop/rp-23-34.pdf#page=12) · [2025 年附加额 §2.15(3)](https://www.irs.gov/irb/2024-45_IRB) · [P.L. 119-21 §70102](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [IRS 更新 2025 年基本额 §3.01](https://www.irs.gov/irb/2025-45_IRB)
- **§7703。** 年内丧偶取死亡时点，其他取年末。合法离婚或符合条件的分居扶养令使该关系按未婚处理。CraneQ 只计算 (a)。本项目另验分报、本人承担过半家计、合格子女同住过半且仅因 §152(e) 让出受扶养人申报权、配偶最后六个月未同户的例子。(a) 仍已婚，援引 (b) 时按未婚处理。申报身份还需核对具体援引条款。[§7703](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap79-sec7703.pdf) · [IRS Pub. 501 第 8 页](https://www.irs.gov/pub/irs-prior/p501--2025.pdf#page=8)
- **§§1001、1011。** 本项目的 `realizedCents` 表示取得的对价。CraneQ 的 `realized2024` 给出已实现损益，所以对照取利得减损失。赠与人税基 100,000 美元、赠与时市价 90,000 美元，无赠与税增加额或后续调整。售价分别为 89,999.99、95,000 和 100,000.01 美元时，两边均得 −1、0、+1 美分。直接把两种税基送进 CraneQ 的 §1001 入口会返回超出范围，须用其 `PropertyBasis` 入口。比较到已实现损益为止，未涉及分期、税法递延、慈善低价出售或定期权益。[§1001](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapO-partI-sec1001.pdf) · [§1011](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapO-partII-sec1011.pdf) · [§1012](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapO-partII-sec1012.pdf) · [§1015](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapO-partII-sec1015.pdf) · [§1016](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapO-partII-sec1016.pdf) · [26 CFR §1.1015-1(a)(2) 原例](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/pdf/CFR-2025-title26-vol13-sec1-1015-1.pdf)
- **Form 8949。** 两年的 (h) 都按 (d) − (e) + (g) 计算。CraneQ 接收整美元，本项目使用美分。例如收入 1.50 美元、税基 1.49 美元、无调整，精确差额为 1 美分。先把两栏分别取整为 2 和 1 美元再计算，差额为 1 美元。IRS 允许统一采用整美元。表中 1,206 次对照直接将整数美元乘 100，避免取整顺序影响结果。CraneQ 留给调用者决定持有期、调整代码、填表资格和取整方式。2025 年新增的数字资产选框、全年损益抵销和税额均未作跨库验证。[2024 表](https://www.irs.gov/pub/irs-prior/f8949--2024.pdf) · [2025 表](https://www.irs.gov/pub/irs-prior/f8949--2025.pdf) · [2024 说明第 3 页](https://www.irs.gov/pub/irs-prior/i8949--2024.pdf#page=3) · [2025 说明第 3 页](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf#page=3)

### 券商列报的处置收入为负数

双方原来的 8949 逐栏输入把 (d) 限为非负数。规章中的投资人签出股票期权收 100 美元，付 110 美元现金平仓。券商在 1099-B 第 1d 栏列 **−10 美元**，税基为零。8949 的 (d) 应照录负数，平仓款已经扣过。该案产生 10 美元短期资本损失。2024 和 2025 均有此申报要求。[26 CFR §1.6045-1(m)(4)(ii)、(iv) 例 1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/pdf/CFR-2025-title26-vol15-sec1-6045-1.pdf#page=65) · [IRC §1234(b)](https://uscode.house.gov/us/usc/t26/s1234) · [2024 1099-B 第 8 页](https://www.irs.gov/pub/irs-prior/i1099b--2024.pdf#page=8) · [2025 1099-B 第 9 页](https://www.irs.gov/pub/irs-prior/i1099b--2025.pdf#page=9) · [8949 第 6 页](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf#page=6)

本项目原先可将已定性的损失作为 `shortEntry` 入账。新入口 `TaxLaw.Signed8949.capital` 支持在 (d) 栏直接填写负数。用规章金额，将平仓日移至 2025 年，即使签出至平仓超过一年，结果仍为短期损失 1,000 美分。单身、全年仅此一笔，可抵其他收入 1,000 美分。若另有长期利得 2,000 美分，净资本利得为 1,000 美分。CraneQ 不能直接接收这个负数，此例仅在本项目复验。[新入口和证明](TaxLaw/Signed8949.lean)

`period` 取 `ordinary` 时按普通连续持有期计算。`closedWrittenStockOption` 限非交易商签出、依 §1234(b) 适用短期规则且由券商申报的独立股票期权现金平仓，须先排除跨式组合、逐日按市价和 §1256 等优先规则。签出早于 2014 年、税基非零、日期无效或处置不在 2025 年时该入口要求复核。其他已确认的资本项目可放入 `entries`，每宗交易只计一次。

```sh
lake exe taxlaw assess US:1222 |
  jq -c '.statutoryReading.template | .facts = {
    recipient:{individual:{status:"single"}}, entries:[],
    rows:[{period:"closedWrittenStockOption",
           opened:{year:2025,month:1,day:15},disposed:{year:2025,month:12,day:16},
           proceedsCents:-1000,basisCents:0,adjustmentCents:0}]
  }' | lake exe taxlaw calc
```

### 复跑 CraneQ 对照

在本项目已构建、外部代码位于 `../engine` 时执行下列命令。脚本核对六份外部 Lean 源码和入口清单的 SHA-256，在临时目录编译，输出各入口的对照次数。另有五项全称证明，涵盖普通标准扣除年度差、给定一致税基的现金出售、购入与受赠税基及损益、8949 两种币值单位的等式。运行时逐项列出公理依赖。可加 `--lean /path/to/lean` 指定编译器。[脚本](validation/cross_craneq.py) · [对照算例与证明](validation/CraneQCompare.lean)

```sh
python3 validation/cross_craneq.py --project . --craneq ../engine --work /tmp/craneq-compare
```

<a id="federal"></a>

## RuleSpec US 和 PolicyEngine 的联邦专项对照

按 2025 年实际运行期，RuleSpec US 与本项目的 29 组结果全部吻合。PolicyEngine US 的 14 组中 11 组吻合，3 组存在金额差异，都涉及夫妻分报的照护费用。每组按一份合成事实计数。RuleSpec 公开的三项法源争议均列 PolicyEngine 为执行程序，各项目的可用年份和输入不同。[RuleSpec 争议表](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/known-source-conflicts.yaml)

| 2025 年外部程序 | 比较内容 | 吻合 / 总组数 |
|---|---|---:|
| RuleSpec | §§1211、1222 允许的资本损失与 11 项资本损益金额 | 24 / 24 |
| RuleSpec | §1411 五种申报身份的门槛 | 5 / 5 |
| PolicyEngine | §199A 独资业务扣除 | 4 / 4 |
| PolicyEngine | §1411 净投资所得、调整后的 MAGI 和税额 | 5 / 5 |
| PolicyEngine | §§21、129 分居例外、免税和应税福利、照护抵免及 AGI | 2 / 5 |

### 夫妻分报的托儿福利和抵免

两名合格子女全年住在纳税人家中。雇员薪酬 $57,000，其中 $5,000 用于合格照护计划，合格费用 $8,000。配偶收入另填，双方均无视同劳动收入。全年家庭维持费用 $30,000，可用抵免税额 $1,000。没有法院分居令。表内为**福利免税额 / 照护抵免**，单位美元。

| 事实 | 本项目按 2025 Form 2441 | PolicyEngine |
|---|---:|---:|
| 本人付 $15,001，配偶最后六个月均未同住，配偶赚 $1,000 | 5,000 / 200 | 5,000 / 200 |
| 本人仅付 $15,000，其余同上 | 1,000 / 0 | 5,000 / 200 |
| 本人付 $15,001，配偶 8 月才搬离，赚 $1,000 | 1,000 / 0 | 5,000 / 200 |
| 仍同住，配偶赚 $1,000 | 1,000 / 0 | 2,500 / 0 |
| 仍同住，配偶赚 $3,000 | 2,500 / 0 | 2,500 / 0 |

§21(e)(4) 要求合格人的主要居所超过半年、本人负担超过一半家庭费用、配偶在最后六个月均非该户成员。本项目先用 `SeparateCare.apart` 核三项事实，再把照护专用身份交给 `CheckFederalPlacement2025.wages`。PolicyEngine 用分居标志及家中有合格人推断例外，省去了时间和费用测试。第二、三行因此将 AGI 从 $56,000 算成 $52,000。[§21(e)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapA-partIV-subpartA-sec21.pdf#page=2) · [PolicyEngine 分居判定](https://github.com/PolicyEngine/policyengine-us/blob/50af7fba6908a17bff784c297440acd179252136/policyengine_us/variables/gov/irs/credits/cdcc/cdcc_treated_as_unmarried.py)

第四行涉及另一处计算。即使显式填写 `spouse_earned = 1000`，PolicyEngine 对分报仍一律取本人收入 $52,000。Form 2441 第 19 行要求此情形填配偶收入。$2,500 的分报上限还受较低收入 $1,000 限制，两边 AGI 相差 $1,500。第一行则满足分居例外，IRS 指示重复填本人收入。§129(a)(2)(C) 对婚姻状态的转引措辞限于该段，§129(b) 收入上限能否同样适用此例外仍有文本解释问题。本项目和 PolicyEngine 在第一行都按 IRS 填表口径处理。第五行两边最终免税额相同，原因是 2,500 美元的上限先起作用。配偶劳动所得限制仍分别为 3,000 和 52,000 美元。[§129](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec129.pdf#page=1) · [Form 2441](https://www.irs.gov/pub/irs-prior/f2441--2025.pdf#page=2) · [第 19 行说明](https://www.irs.gov/pub/irs-prior/i2441--2025.pdf#page=5) · [PolicyEngine 收入上限](https://github.com/PolicyEngine/policyengine-us/blob/50af7fba6908a17bff784c297440acd179252136/policyengine_us/variables/gov/irs/credits/cdcc/min_head_spouse_earned.py) · [免税额](https://github.com/PolicyEngine/policyengine-us/blob/50af7fba6908a17bff784c297440acd179252136/policyengine_us/variables/gov/irs/credits/cdcc/dependent_care_assistance_exclusion.py)

RuleSpec 在该版本缺少单独的 §129 程序，§21 从 2026 年起才有公式。用 2026 年程序单测的五组分居判定均与本项目吻合。2026 年福利上限和照护抵免比例均有修法，故仅附该程序对身份及劳动收入的判断。[RuleSpec §21](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/statutes/26/21.yaml) · [P.L. 119-21 §§70404–70405](https://www.govinfo.gov/content/pkg/PLAW-119publ21/pdf/PLAW-119publ21.pdf#page=144)

### §199A 与投资利息选择

合报，单一业务合格收入 $80,000，扣 §199A 前应税所得 $100,000。长期净收益 $50,000，其中 $10,000 已选作投资收入。PolicyEngine 算优惠税率基数 $40,000，算 §199A 上限时仍取 $50,000。本项目 `CheckFederalTipAndPayroll.trade` 接受后者作为输入，两边均扣 $10,000。财政部明确将作出该选择的资本收益和合格股息计入 §199A 的净资本收益。[财政部 T.D. 9847](https://www.govinfo.gov/content/pkg/FR-2019-02-08/pdf/2019-01025.pdf#page=3) · [Form 8995 第 12 行](https://www.irs.gov/pub/irs-prior/i8995--2025.pdf#page=4) · [PolicyEngine §199A](https://github.com/PolicyEngine/policyengine-us/blob/50af7fba6908a17bff784c297440acd179252136/policyengine_us/variables/gov/irs/income/taxable_income/deductions/qualified_business_income_deduction/section_199a_net_capital_gain.py)

RuleSpec 从 §1(h) 导入已减去该选择的金额，**在 2026 年公式的兼容运行中**给出 $12,000。四组中两组多扣 $2,000。无投资收入选择或扣除额已达业务收入上限的两组金额相同。四组均固定已扣其他费用后的应税所得，远低于两年合报门槛，2026 年的新最低扣除额不影响结果。[RuleSpec §199A](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/statutes/26/199A.yaml) · [其 §1(h) 定义](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/statutes/26/1/h.yaml)

### §1411 与信托 K-1 第 14 栏代码 H

单身，基础投资所得 $10,000。AGI $195,000、H 为 +$8,000 时，本项目 `IndependentNIIT.individualK1` 和 PolicyEngine 均得 MAGI $203,000、净投资所得 $18,000、税 $114。AGI $205,000、H 为 −$5,000 时，信托若分别指明 MAGI 调整为 $0、−$3,000、−$5,000，税依次为 $190、$76、$0。对尚未取得负数明细的单独试算，本项目要求补资料，PolicyEngine 默认调整为零，得 $190。[2025 Form 8960 第 7 行](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=13) · [26 CFR §1.1411-10(e)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/pdf/CFR-2025-title26-vol14-sec1-1411-10.pdf#page=6) · [PolicyEngine 默认调整额](https://github.com/PolicyEngine/policyengine-us/blob/50af7fba6908a17bff784c297440acd179252136/policyengine_us/variables/household/income/person/estate/estate_income_niit_magi_adjustment.py)

RuleSpec 的 2025 年税额查询被所依赖的 §911(d)(6) 缺少当年公式阻断。其 MAGI 公式只加 §911 净排除额，输入没有代码 H。脚本在 2026 年将已核定的净投资所得合并输入，分别代入原 AGI 与外部调整后的数额。上述正数例税为 $0 和 $114。五组补入 MAGI 调整后均吻合。这一步只检验金额公式。[§1411(b)、(d)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap2A-sec1411.pdf) · [RuleSpec §1411](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/statutes/26/1411.yaml) · [§911(d)(6) 依赖](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/statutes/26/911/d/6.yaml)

### 资本损失

五种个人身份和普通公司各测扣损上限前后 $1 及界点，另有六组混合损益、零额及公司结转。24 组共核 288 个金额。例如公司有本年收益 $1,000、损失 $7,000，另有前期损失 $3,000 转入。两边均允许扣 $1,000，本年 §1222(10) 净资本损失为 $6,000。前期损失计入短期栏，计算本年净资本损失时剔除。样例使用依法确认的损益及结转额。[§1211](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapP-partII-sec1211.pdf) · [§1222](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapP-partIII-sec1222.pdf) · [RuleSpec §1222](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/statutes/26/1222.yaml)

### 复跑联邦专项对照

使用已构建的 Lean 工程、PyYAML、PolicyEngine US 2.162.1（`50af7fba`）、policyengine-core 3.37.2、RuleSpec US（`1aaae575`）和 Linux x86-64 的 `axiom-rules-engine` v0.2.2。脚本按 SHA-256 检查 17 个 RuleSpec 文件、PolicyEngine 的变量及参数文件和引擎。在临时目录编译本项目的 `LawConflictExamples.lean`，通过 Lean `--trust=0` 执行上述入口。联邦脚本从对照仓库取出 17 份已校验的文件，在临时目录运行。命令使用上面安装的 PolicyEngine 环境。[联邦复算脚本](validation/cross_rulespec_us.py) · [共用引擎接口](validation/cross_rulespec.py) · [引擎下载](https://github.com/TheAxiomFoundation/axiom-rules-engine/releases/tag/v0.2.2)

```sh
../pe2025/bin/python -m pip install PyYAML
../pe2025/bin/python validation/cross_rulespec_us.py --project . --rulespec ../rulespec-us \
  --engine ../axiom-rules-engine --work /tmp/rs-us --lean lean > federal-results.json
sha256sum federal-results.json
```

输出摘要为 `cc6f4306ba9ef1fc079e283485ab1bdd3bb0930e344cf853c293bb77b7d333f8`。脚本先复现 §199A 编译错误，再从临时副本移除引擎不识别的 `module.source_verification.values`，逐字段核对其余内容。兼容处理后该公式仍始于 2026 年。JSON 中的 `summary_2025` 仅统计上表同年度比较，跨年度试算列在 `rulespec_2026_*`。[受影响的导入文件](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us/policies/irs/rev-proc-2025-32/capital-gains.yaml)

<a id="california"></a>

## Axiom RuleSpec US 的加州个人所得税

**88 组可比事实的 124 项输出一致。** 范围是 12 个加州税法条号的全部 25 项可执行推导。另一个 RuleSpec 条号 §17062.1 的 `rules` 为空，替代性最低税待实现。另有 **62 组**居民税额按 2025 年 Form 540 两个税项分别取整后相符，其中 31 组需要补齐外部文件缺失的索引。测试共调用本项目 `taxlaw calc` **202 次**，部分样例需要分别算普通税和附加税。[RuleSpec 1aaae57](https://github.com/TheAxiomFoundation/rulespec-us/tree/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca) · [Axiom 引擎 v0.2.2](https://github.com/TheAxiomFoundation/axiom-rules-engine/releases/tag/v0.2.2) · [§17062.1](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17062/1.yaml)

### 同一条文下结论不同的情形

- **§17029 废法前的责任。** 假定某个人所得税规定于 2025-01-01 废止，且已另证一笔责任依该规定于 2024-12-31 发生。条文后半句保留权利与责任的执行。本项目返回可继续执行。RuleSpec 还要求证明废法前的行为、权利产生或民事诉讼程序至少一项，三项都为假时返回 `not_holds`。它缺少独立的责任发生时间。改为 2025-01-02，本项目返回尚未证明有旧事项，废止当日且先后不明则要求补证。[§17029](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17029.) · [RuleSpec 条件](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17029.yaml#L23-L32)
- **§17014 跨年受雇。** 加州为住所地，同一合同连续离州 546 天，各年返州最多 45 天，无避税主目的。本人无形财产收入 2025 年为 $200,000，2024 年为 $200,000.01。RuleSpec 只接收一个金额，若只传当年收入便通过。本项目检查合同生效的每个税年，上一年超额即排除安全港。把本人历年最大值传给 RuleSpec 后结论一致。夫妻分别计算无形财产收入，安全港外仍须依据其他居住事实判定。[§17014(d)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17014.) · [FTB 1031，第 4 页](https://www.ftb.ca.gov/forms/2025/2025-1031-publication.pdf#page=4) · [RuleSpec 收入与天数](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17014.yaml#L109-L169)
- **§17014(b) 与 (d) 同时满足。** 加州为夫妻住所地，一方任联邦民选公职，另一方在同段时间因受雇离州并符合安全港。RuleSpec 对后者同时判定“临时离州”和“非临时离州”成立。本项目返回 `needs`，待核两款对该人、该时段的适用顺序。该争议影响居民全球所得计税范围。[条文](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17014.) · [RuleSpec 两项判断](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17014.yaml#L85-L149)
- **§17061 既有保险退费权。** 假定已依据失业保险法 §1176 确认 $500、其他抵免后尚欠税 $300。获准时，本项目抵税 $300、退现金 $200。RuleSpec 列总抵免 $500、超额 $200。FTB 拒绝时，RuleSpec 金额仍显示 $500、$200，本项目只给拒绝与救济后果。双方均要求依 §1176.5 向就业发展局（EDD）局长提出异议才能避免终局。FTB 拒绝后，个人所得税法本编的救济途径全部排除。州伤残保险（SDI）缴费工资上限自 2024 年起取消，多雇主超上限退费仅涉及 2023 年及更早的供款。[§17061](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17061.) · [EDD DE 1964，第 1 页](https://edd.ca.gov/siteassets/files/pdf_pub_ctr/de1964.pdf#page=1) · [RuleSpec 金额与救济](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17061.yaml#L28-L92)

### 哪些金额要按申报年度调整

| 核对项目 | RuleSpec 条文基数 | 2024 税年 | 2025 税年 |
|---|---:|---:|---:|
| §17041 单身第一档上限 | $3,650 | $10,756 | $11,079 |
| §17052 CalEITC 投资收入上限 | $3,400 | $4,674 | $4,814 |
| §17054 单身个人／每名受扶养人抵免 | $52／$227 | $149／$461 | $153／$475 |
| §17054.7 老年户主抵免的 AGI 上限 | $37,500 | $95,779 | $98,652 |

这四个 RuleSpec 条文文件把最终税额或抵免额列为待实现。表中逐年值取自 FTB。双方都算出 §17054.7 的 $95,779 × 1.03 取整为 $98,652。按 §17054(h) 和 540 第 6 行，只要他人有权把本人列为受扶养人，`claimedForThatCalendarYear` 就应填真，包括他人放弃申领的情形。[2024 年 Form 540](https://www.ftb.ca.gov/forms/2024/2024-540.pdf) · [2025 年 Form 540](https://www.ftb.ca.gov/forms/2025/2025-540.pdf) · [2024 年说明](https://www.ftb.ca.gov/forms/2024/2024-540-booklet.html) · [2025 年说明](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)

2025 年合成例中，纳税人为 30 岁单亲，有一名 5 岁合格子女，工资与联邦 AGI 各 $7,000，投资收入来自免税利息。其余资格成立时，本项目在 $4,814 算得 CalEITC $2,016、幼儿抵免 $1,189，再多 $1 即超限。与 RuleSpec 比较的两项义务适用于按 §17052(p) 使用 ITIN 的合格申领人、配偶或合格子女。FTB 要求时应提交身份证明和用于申报劳动所得的证件，取得有效 SSN 后应通知 FTB。[2024 年 FTB 3514](https://www.ftb.ca.gov/forms/2024/2024-3514-booklet.html) · [2025 年 FTB 3514](https://www.ftb.ca.gov/forms/2025/2025-3514-booklet.html) · [RuleSpec §17052(q)](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17052.yaml#L412-L453)

§17016 核了恰好九个月、略超九个月与反证成立。把一年内居州时间写成 14 个月，RuleSpec 仍给居民推定，本项目要求更正。RuleSpec 缺反证字段会报缺输入。§17017 核了州、华盛顿特区、美国属地及外国。§17034 的默认规则在有明定日期时让位，本项目另算该明定期间。§17038 依据税年起日选 CPI 序列，1984 年起改用租金等价法。RuleSpec 的两项日期条件可同时填真或同时填假，本项目按税年起始年份二选一。另核了 §17054 失明标准的两个等号边界，以及 §17053.6 合格监狱合营项目工资的 10% 抵免，含协议缺失和小数金额。[§17016](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17016.) · [§17034](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17034.) · [§17038](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17038.) · [§17053.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17053.6.) · [§17054](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17054.)

### 普通税和行为健康服务附加税

双方对 §17041(f) 的普通税性质判断一致。§17041(a)(2) 的临时加税 0.25 个百分点仅涉及 2009、2010 年开始的税年。外部 2026 年预估税程序按 Form 540-ES 的指引使用 **2025 年**税表。共同事实限全年居民、已确定的应税所得，普通税和附加税分别对应 2025 年 540 第 31、62 行。单身应税所得 $100,100 时，两边的 2025 年普通税取整为 $5,748。用 2024 年表独立计算得 $5,852。完整申报还需抵免、其他税和预缴税等资料。[§17041](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17041.) · [2026 年 540-ES 工作表第 4、17 行](https://www.ftb.ca.gov/forms/2026/2026-540-es-instructions.html) · [2024 年税率表](https://www.ftb.ca.gov/forms/2024/2024-540-tax-rate-schedules.pdf) · [2025 年税率表](https://www.ftb.ca.gov/forms/2025/2025-540-tax-rate-schedules.pdf)

- 应税所得恰为 $100,000 时，外部预估税程序将税率表分支标为停用、金额填零。普通居民应查税额表，Lean 得出单身 $5,736、合报 $3,068、户主 $3,708。[FTB 税额表末行](https://www.ftb.ca.gov/forms/2025/2025-540-taxtable.pdf#page=5)
- 在 $100,000 以上按 X/Y/Z 的各档边界上下 $1、附加税起点及五种申报身份取样。62 例中有 5 例因取整顺序差 $1。单身应税所得 $1,000,050 时，普通税 $103,842.77，附加税 $0.50。按两行各自取整合计 $103,844，先相加再取整得 $103,843。[540 第 31、62 行](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html) · [外部合计公式](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/policies/income_tax/pilot_liability_pipeline.yaml#L684-L729)
- 同时指定合报与户主，外部预估税程序优先选 Y 表。另一份 2026 年居民规则要求恰好一种身份，并明确暂缓计算各项年度金额。本项目用单一申报身份选表。[外部选表顺序](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/policies/income_tax/pilot_liability_pipeline.yaml#L672-L683) · [身份有效性](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/policies/income_tax/2026_resident_liability_source_hold.yaml#L115-L168)

### 复算与外部程序的运行限制

1. RuleSpec 的 RTC 条文文件自带 41 例，2024 年 36 例、2026 年 3 例均按原年重放成功。§17038 的 1983、1984 年各一例报错，原因是外部公式最早可调用年份为 2009 年。另用当前公式核对了新旧序列的分界。[两项公式](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/statutes/rtc/17038.yaml#L30-L56)
2. v0.2.2 拒绝编译两份政策文件中的复数字段 `corpus_citation_paths`。脚本在临时副本中以首条来源改成单数字段，并逐字检查规则及输入段。仅作此改动后，居民规则通过 7/7 例，预估税通过 23/44 例。[原始引文格式](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/policies/income_tax/pilot_liability_pipeline.yaml#L1-L13)
3. 余下 21 例报缺少税档索引。引擎在未选用的分支也会查表。脚本从各表最高一档的起算税额公式读出 X[3] $72,219.84、Y[5] $144,439.65、Z[3] $97,472.91，补入第二份临时副本后通过 44/44 例。共同税额中有 31 组在只改引文时就算得出，另 31 组需要补索引。[最高档起算额与选档公式](https://github.com/TheAxiomFoundation/rulespec-us/blob/1aaae575b7455f77a6ec082ad1e12d46fd774344/us-ca/policies/income_tax/pilot_liability_pipeline.yaml#L481-L648)

固定版引擎要求根目录名为 `rulespec-us`，且拒绝仓库根部的 `programs/`。脚本把 30 份加州 YAML 文件放到临时目录，校验合并摘要及 Linux x86-64 引擎的 SHA-256。准备好已构建的本项目、固定提交的 RuleSpec US、引擎及 Python 的 PyYAML 后，可运行下列命令。[加州复算脚本](validation/cross_rulespec.py)

```sh
python3 validation/cross_rulespec.py --project . --rulespec ../rulespec-us \
  --engine ../axiom-rules-engine --work /tmp/rulespec-check
```
