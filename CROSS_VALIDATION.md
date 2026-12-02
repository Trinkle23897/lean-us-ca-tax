# 和其他税法项目的交叉验证

**正在交叉验证联邦和加州税法。** 这个项目用一套 Lean 4 模型。我们给同一事项输入相同的合成事实，把能对齐的结果逐项比较。出现差异时，先看税年、适用条件、计算精度和法规版本，再回查官方原文和报税表。

已固定 CraneQ、us-tax-code-lean、us-tax-model、PolicyEngine US 和 RuleSpec US 的版本。这里按实际核对的事项记录结论。整条法律是否解释完整，还取决于当年修法、例外和交叉引用，需逐条审定。[项目进度](README.md) · [法律冲突与疑点](LAW_CONFLICTS.md)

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
