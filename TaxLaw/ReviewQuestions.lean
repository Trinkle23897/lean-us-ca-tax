import TaxLaw.StatutoryCases
import TaxLaw.CaliforniaRecordPeriods
import TaxLaw.IndependentFederalAlternatives
import TaxLaw.IndependentResidualWash
import TaxLaw.IndependentSYearCarry
import TaxLaw.StandardFilingDifferences
import TaxLaw.WorkplaceReports

namespace TaxLaw.ReviewQuestions
open Lean StatutoryCheck

/-- Extra facts for one issue in a section review. Retain the original
    anchor, year and omissions. The module and name identify the exact
    rule when replaying a generated witness. -/
private def question (base : Site) (r : Rule) (proof : Name) (scope : String) : Site :=
  { base with
    rule := r, lemma := proof.toString, assumptions := [scope]
    sourceModule := `TaxLaw.ReviewQuestions }

def «US:63» : Site :=
  question StatutoryCases.«US:63» StandardFilingDifferences.standardReadings
    ``StandardFilingDifferences.agrees
    "普通标准扣除按美分。另核 §152 可否被申领、美印税约与合法申报身份。§7703 仍已婚的户主须确认非居民配偶及居民选择。两列不同时仅作比较。"

def «US:110» : Site :=
  question StatutoryCases.«US:110» WorkplaceReports.attachments
    ``WorkplaceReports.attachments_agree
    "一份符合条件的零售租约，2025 年支付和收取，金额为美分。核实订约日及支出时点，分别读取承租人和出租人的附表金额。出租人的 needs 仍须另查。"

def «US:119» : Site :=
  question StatutoryCases.«US:119» WorkplaceReports.fixedCharges
    ``WorkplaceReports.charges_agree
    "只核餐食，单位为美分。确认供餐地点、雇主便利、固定收费及拒餐仍须缴付等事实。场外强制餐费单独提示。"

def «US:151» : Site :=
  question StatutoryCases.«US:151» IndependentFederalAlternatives.seniorReadings
    ``IndependentFederalAlternatives.agreeSenior
    "以整美元输入 1040 第 11b 行、波多黎各排除额、2555 第 43、44、50 行和 4563 第 15 行。合报汇总双方。法条金额为美分，Schedule 1-A 为整美元。"

def «US:221» : Site :=
  question StatutoryCases.«US:221» IndependentFederalAlternatives.loanReadings
    ``IndependentFederalAlternatives.agreeLoan
    "按借款明细顺序逐笔填入用于偿还本金的 §529 免税收益，单位为美元。混合还款须核实分摊，两列差额不代表可自由选择。"

def «US:1091» : Site :=
  question StatutoryCases.«US:1091» IndependentResidualWash.wash
    ``IndependentResidualWash.agrees
    "本人应税账户一批 REMIC 剩余权益亏售及一次独立买入。单位相同，单价用美分。已核明权益种类、同一性及无其他匹配。旧持期单列。"

def «US:1212» : Site :=
  question StatutoryCases.«US:1212» IndependentSYearCarry.carry
    ``IndependentSYearCarry.agrees
    "历年制，一笔 C 年资本损失、一次连续的 S 选择、一个资产组。金额为整美元，无其他损失或 NOL。按性质拆开第 16 行。其他法定限额为 null 表示确认没有其他限制。"

def «CA:5768@RTC5768.1972665» : Site :=
  question StatutoryCases.«CA:5768@RTC5768.1972665» CaliforniaRecordPeriods.multiYearRecords
    ``CaliforniaRecordPeriods.records_agree
    "同一记录与马主，历年普通税逐年核实。往年税款清单 [] 表示已核无关联，null 表示未知。须同时检查已知义务和完整期限，周年日不授权销毁。"

def «CA:17016@RTC17016.1955939» : Site :=
  question StatutoryCases.«CA:17016@RTC17016.1955939» CaliforniaRecordPeriods.weeklyResidence
    ``CaliforniaRecordPeriods.weekly_agrees
    "名义起始年为 2025 的正常周税年。确认联邦选择、州内沿用及无过渡短期。累计整月和零头依实际行程核定，达到十二个月时另填多出的整天。"

def sites : List Site := [
  «US:63»,
  «US:110»,
  «US:119»,
  «US:151»,
  «US:221»,
  «US:1091»,
  «US:1212»,
  «CA:5768@RTC5768.1972665»,
  «CA:17016@RTC17016.1955939»]

def lookup (key : String) := sites.find? (·.anchor.key == key)

def describe (s : Site) : Json := Json.mkObj [
  ("assumptions", toJson s.assumptions), ("lemma", toJson s.lemma),
  ("template", s.input s.rule.sample), ("result", s.calculate s.rule.sample false)]

end TaxLaw.ReviewQuestions
