import TaxLaw.IndependentWorkplace
import TaxLaw.IndependentTables
import TaxLaw.ReturnRounding
import TaxLaw.LoanRounding
import TaxLaw.Signed8949
import TaxLaw.IndependentCaliforniaTerms
import TaxLaw.FilingDisputes
import TaxLaw.ReviewedStandard
import TaxLaw.ReviewedFiling
import TaxLaw.IndependentDeadlines
import TaxLaw.IndependentLoan
import TaxLaw.IndependentSenior
import TaxLaw.IndependentCarry
import TaxLaw.IndependentBasis
import TaxLaw.IndependentWash
import TaxLaw.CheckFederalUniformBasis
import TaxLaw.ReviewedAssetsFamily
import TaxLaw.IndependentStock
import TaxLaw.IndependentNIIT
import TaxLaw.IndependentGiftExpenses
import TaxLaw.IndependentCompanyEstate
import TaxLaw.ReviewedTexts
import TaxLaw.IndependentCapital
import TaxLaw.WholeRacing
import TaxLaw.CheckWirelineService
import TaxLaw.ReviewQuestions

namespace TaxLaw.SectionReviews
open Lean StatutoryCheck Evidence

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

/-- The text and the decision relation in a source-first review. The
    correctness of the interpretation remains a judgment of the reader. -/
def Agrees (s : Site) (id : Anchor) (words : List String)
    (interpretation : s.rule.Facts → Outcome s.rule.Effect → Prop) : Prop :=
  s.anchor = id ∧ s.paragraphs.map Paragraph.text = words ∧
    ∀ x y, s.rule.run x = y ↔ interpretation x y

structure Opinion where
  analyst : String
  reading : String
  comparison : String
  outstanding : List String
  lemmas : List String
  deriving ToJson

structure Record where
  site : Site
  id : Anchor
  text : List String
  interpretation : site.rule.Facts → Outcome site.rule.Effect → Prop
  agrees : Agrees site id text interpretation
  opinion : Opinion
  digest : String

def record {s : Site} {id : Anchor} {text : List String}
    {meaning : s.rule.Facts → Outcome s.rule.Effect → Prop}
    (proof : Agrees s id text meaning) (opinion : Opinion) (digest : String) : Record :=
  ⟨s, id, text, meaning, proof, opinion, digest⟩

def ofText {s : Site} {id : Anchor} {r : TextReading.Reading s.rule.Facts s.rule.Effect}
    (h : TextReading.Confirms s id r) (opinion : Opinion) (digest : String) : Record :=
  ⟨s, id, r.words, fun x y => TextReading.conclude (r.answer x) = y,
   ⟨h.1, h.2.1, fun x y => by rw [h.2.2 x]⟩, opinion, digest⟩

/-- More detailed facts use the same statutory text and retain the old JSON
    form as a separate, conditional question. The public witness names the
    module defining the actual rule used. -/
def detailed (base : Site) (r : Rule) (lemma : Lean.Name) (assumptions : List String) : Site :=
  {base with rule := r, lemma := lemma.toString, assumptions, sourceModule := `TaxLaw.SectionReviews}

def replaceFacts {s : Site} {id : Anchor} {r : TextReading.Reading s.rule.Facts s.rule.Effect}
    (old : TextReading.Confirms s id r) (updated : Site)
    (same : updated.anchor = s.anchor ∧ updated.paragraphs = s.paragraphs)
    (opinion : Opinion) (digest : String) : Record :=
  ⟨updated, id, r.words, updated.rule.law,
   ⟨same.1.trans old.1, by rw [same.2]; exact old.2.1, updated.rule.agrees⟩,
   opinion, digest⟩

/-- A finished source comparison covers the direct effects of the section
    on the stated facts. Entity, transaction and income classification may
    require other law. -/
def Record.finished (r : Record) : Bool :=
  r.site.documented && r.site.omissions.isEmpty && r.opinion.outstanding.isEmpty

/-- A public record of a separately obtained, attributable external opinion.
    Authenticating the statement and the person who made it is a real-world
    responsibility. The recorded digest binds the scope and interpretation. -/
structure Endorsement where
  version : Anchor
  year : Nat
  reviewDigest : String
  reviewer : String
  date : String
  statement : String
  deriving ToJson

def Endorsement.matches (e : Endorsement) (r : Record) : Bool :=
  r.finished && e.version == r.id && e.year == 2025 &&
    e.reviewDigest == r.digest && !e.reviewer.trimAscii.isEmpty &&
    !e.date.trimAscii.isEmpty && e.statement.startsWith "https://"

def Accepted (external : List Endorsement) : Whole.Approval :=
  fun k y spec => ∃ r : Record, r.id = k ∧ y = 2025 ∧ spec = r.site.rule.spec ∧
    ∃ e ∈ external, e.matches r = true

def certify (external : List Endorsement) (r : Record) :
    Option (Whole.Certificate (Accepted external)) :=
  if h : external.any (·.matches r) then
    some (Whole.attest r.site.draft
      ⟨r, r.agrees.1.symm, rfl, rfl, List.any_eq_true.mp h⟩)
  else none

theorem signature_required (external : List Endorsement) (r : Record) :
    (certify external r).isSome = true ↔ ∃ e ∈ external, e.matches r = true := by
  have eqn : external.any (·.matches r) = true ↔ ∃ e ∈ external, e.matches r = true :=
    List.any_eq_true
  rw [← eqn]
  unfold certify
  split <;> simp_all

theorem cannot_transfer (e : Endorsement) (r : Record) (h : e.matches r = true) :
    r.finished = true ∧ e.version = r.id ∧ e.year = 2025 ∧ e.reviewDigest = r.digest := by
  simp only [Endorsement.matches, Bool.and_eq_true, beq_iff_eq] at h
  grind

/-- Add an endorsement only from the reviewer's own dated statement identifying
    the version, year, scope, digest and disposition. -/
def endorsements : List Endorsement := []

def Record.describe (r : Record) : Json :=
  let s := r.site
  Json.mkObj [
    ("anchor", toJson r.id), ("year", toJson 2025), ("yearBasis", toJson s.yearBasis),
    ("assumptions", toJson s.assumptions), ("sources", toJson s.sources),
    ("opinion", toJson r.opinion), ("digest", toJson r.digest),
    ("directEffectsReviewed", toJson r.finished),
    ("endorsement", toJson (endorsements.find? (·.matches r))),
    ("template", s.input s.rule.sample), ("result", s.calculate s.rule.sample false),
    ("lemma", toJson s.lemma),
    ("followUp", toJson ((ReviewQuestions.lookup r.id.key).map ReviewQuestions.describe))]

def «US:1211» : Site :=
  detailed StatutoryCases.«US:1211»
    Signed8949.capital ``Signed8949.agrees
    ["输入为联邦纳税人本人 2025 年资本项目明细。以联邦申报身份或纳税实体种类判定限额。穿透实体的项目先分给各纳税人。",
     "确认所得归属、§§1011、1221、1231 等定性和准予计入的金额依相关条文。逐笔从 8949 表 (d)−(e)+(g) 计算，成文法另定持有期或损益属性的金额经专门的短期、长期科目输入。",
     "§1212(a)(1) 带入的公司短期损失单列，其他带入项目按其属性计一次。这里计算的净资本损失不同于 §1212(b) 调整负应税收入后的可结转金额。",
     "每笔仅录入 rows 或 entries 之一。核实普通资产可按日期分类。签出股票期权特例限非交易商现金平仓、券商按规定列报税基为零，并已排除跨式、盯市和 §1256 等优先规则。"]

theorem us1211 : Agrees «US:1211»
    ⟨"US:1211", "cbc21a18bc10861dfe257656f519f8c952617cdc37389831357860d1064d2650"⟩
    ["In the case of a corporation, losses from sales or exchanges of capital assets shall be allowed only to the extent of gains from such sales or exchanges.",
     "In the case of a taxpayer other than a corporation, losses from sales or exchanges of capital assets shall be allowed only to the extent of the gains from such sales or exchanges, plus (if such losses exceed such gains) the lower of—",
     "$3,000 ($1,500 in the case of a married individual filing a separate return), or",
     "the excess of such losses over such gains."]
    (fun x y => Signed8949.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (Signed8949.annual_agrees x).symm.trans h, fun h => (Signed8949.annual_agrees x).trans h⟩⟩

def «US:1222» : Site :=
  detailed StatutoryCases.«US:1222»
    Signed8949.capital ``Signed8949.agrees
    ["输入为联邦纳税人本人 2025 年资本项目明细。以联邦申报身份或纳税实体种类判定限额。穿透实体的项目先分给各纳税人。",
     "确认所得归属、§§1011、1221、1231 等定性和准予计入的金额依相关条文。逐笔从 8949 表 (d)−(e)+(g) 计算，成文法另定持有期或损益属性的金额经专门的短期、长期科目输入。",
     "§1212(a)(1) 带入的公司短期损失单列，其他带入项目按其属性计一次。这里计算的净资本损失不同于 §1212(b) 调整负应税收入后的可结转金额。",
     "每笔仅录入 rows 或 entries 之一。核实普通资产可按日期分类。签出股票期权特例限非交易商现金平仓、券商按规定列报税基为零，并已排除跨式、盯市和 §1256 等优先规则。"]

theorem us1222 : Agrees «US:1222»
    ⟨"US:1222", "ddbdd5f16621496ea46760a7de60310782df90e35a73e186304a8525051eb1f7"⟩
    ["For purposes of this subtitle—",
     "The term “short-term capital gain” means gain from the sale or exchange of a capital asset held for not more than 1 year, if and to the extent such gain is taken into account in computing gross income.",
     "The term “short-term capital loss” means loss from the sale or exchange of a capital asset held for not more than 1 year, if and to the extent that such loss is taken into account in computing taxable income.",
     "The term “long-term capital gain” means gain from the sale or exchange of a capital asset held for more than 1 year, if and to the extent such gain is taken into account in computing gross income.",
     "The term “long-term capital loss” means loss from the sale or exchange of a capital asset held for more than 1 year, if and to the extent that such loss is taken into account in computing taxable income.",
     "The term “net short-term capital gain” means the excess of short-term capital gains for the taxable year over the short-term capital losses for such year.",
     "The term “net short-term capital loss” means the excess of short-term capital losses for the taxable year over the short-term capital gains for such year.",
     "The term “net long-term capital gain” means the excess of long-term capital gains for the taxable year over the long-term capital losses for such year.",
     "The term “net long-term capital loss” means the excess of long-term capital losses for the taxable year over the long-term capital gains for such year.",
     "The term “capital gain net income” means the excess of the gains from sales or exchanges of capital assets over the losses from such sales or exchanges.",
     "The term “net capital loss” means the excess of the losses from sales or exchanges of capital assets over the sum allowed under section 1211. In the case of a corporation, for the purpose of determining losses under this paragraph, amounts which are short-term capital losses under section 1212(a)(1) shall be excluded.",
     "The term “net capital gain” means the excess of the net long-term capital gain for the taxable year over the net short-term capital loss for such year."]
    (fun x y => Signed8949.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (Signed8949.annual_agrees x).symm.trans h, fun h => (Signed8949.annual_agrees x).trans h⟩⟩

def «CA:5720.6@RTC5720.6.1972665» : Site :=
  detailed StatutoryCases.«CA:5720.6@RTC5720.6.1972665»
    WholeRacing.addressRule ``WholeRacing.location_agrees
    ["每个已知地点提供可识别的场址、地址或地块号及其归属县或州外标记。未查明是否有常驻地时填写未知。"]

def «CA:5761@RTC5761.1972665» : Site :=
  detailed StatutoryCases.«CA:5761@RTC5761.1972665»
    WholeRacing.annualDueRule ``WholeRacing.annual_due_agrees
    ["查明元旦 00:01 的持有情况、住所、登记资格、用途、竞赛或配种活动及幼驹免税事实。未知或影响资格的矛盾出生年份转为待核。"]

def «CA:5768@RTC5768.1972665» : Site :=
  detailed StatutoryCases.«CA:5768@RTC5768.1972665»
    WholeRacing.ownersRecordsRule ``WholeRacing.owners_records_agree
    ["清册须涵盖同一马主与这些记录有关的所有马。输出周年日仅对应 2025 年的税。名单、应税种类或涉及期次不明时另核。"]

def «CA:41007.2@RTC41007.2.202351119» : Site :=
  detailed StatutoryCases.«CA:41007.2@RTC41007.2.202351119»
    CheckWirelineService.statutory ``CheckWirelineService.agrees
    ["分别确认服务类型、服务地点、能否对外联系 911 和 988、现场的并发 911 通道数量及该号码或分机的接入能力。10 月起的单通服务同时列明法规分歧。"]

theorem us11 : Agrees StatutoryCases.«US:11»
    ⟨"US:11", "b1ea53f200e3452b2de68b75a67ade9974b52f56a6aeb9b2fff4719c87d483ef"⟩
    ["A tax is hereby imposed for each taxable year on the taxable income of every corporation.",
     "The amount of the tax imposed by subsection (a) shall be 21 percent of taxable income.",
     "Subsection (a) shall not apply to a corporation subject to a tax imposed by—",
     "section 594 (relating to mutual savings banks conducting life insurance business),",
     "subchapter L (sec. 801 and following, relating to insurance companies), or",
     "subchapter M (sec. 851 and following, relating to regulated investment companies and real estate investment trusts).",
     "In the case of a foreign corporation, the taxes imposed by subsection (a) and section 55 shall apply only as provided by section 882."]
    (fun x y => IndependentCompanyEstate.predictCompany x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCompanyEstate.company_agrees x).symm.trans h, fun h => (IndependentCompanyEstate.company_agrees x).trans h⟩⟩

theorem us2002 : Agrees StatutoryCases.«US:2002»
    ⟨"US:2002", "d37431fd24a6af9eccb3a33978b70bbe293d2b0dd6c97a5ab8a970e46a2c7203"⟩
    ["The tax imposed by this chapter shall be paid by the executor."]
    (fun x y => IndependentCompanyEstate.predictEstate x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCompanyEstate.estate_agrees x).symm.trans h, fun h => (IndependentCompanyEstate.estate_agrees x).trans h⟩⟩

theorem us2203 : Agrees StatutoryCases.«US:2203»
    ⟨"US:2203", "0e6b17635974b65560a2ff6cb0b3e1620b5caaa54405f2b3617e5cd95af9129d"⟩
    ["The term “executor” wherever it is used in this title in connection with the estate tax imposed by this chapter means the executor or administrator of the decedent, or, if there is no executor or administrator appointed, qualified, and acting within the United States, then any person in actual or constructive possession of any property of the decedent."]
    (fun x y => IndependentCompanyEstate.predictEstate x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCompanyEstate.estate_agrees x).symm.trans h, fun h => (IndependentCompanyEstate.estate_agrees x).trans h⟩⟩

theorem us102 : Agrees StatutoryCases.«US:102»
    ⟨"US:102", "e5b8b0fab216f59ba408cce48851afeead451e5403814f59ed7604f1efb96a2d"⟩
    ["Gross income does not include the value of property acquired by gift, bequest, devise, or inheritance.",
     "Subsection (a) shall not exclude from gross income—",
     "the income from any property referred to in subsection (a); or",
     "where the gift, bequest, devise, or inheritance is of income from property, the amount of such income.",
     "Where, under the terms of the gift, bequest, devise, or inheritance, the payment, crediting, or distribution thereof is to be made at intervals, then, to the extent that it is paid or credited or to be distributed out of income from property, it shall be treated for purposes of paragraph (2) as a gift, bequest, devise, or inheritance of income from property. Any amount included in the gross income of a beneficiary under subchapter J shall be treated for purposes of paragraph (2) as a gift, bequest, devise, or inheritance of income from property.",
     "Subsection (a) shall not exclude from gross income any amount transferred by or for an employer to, or for the benefit of, an employee.",
     "For provisions excluding certain employee achievement awards from gross income, see section 74(c). For provisions excluding certain de minimis fringes from gross income, see section 132(e)."]
    (fun x y => IndependentGiftExpenses.predictGift x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentGiftExpenses.gift_agrees x).symm.trans h, fun h => (IndependentGiftExpenses.gift_agrees x).trans h⟩⟩

theorem us280e : Agrees StatutoryCases.«US:280E»
    ⟨"US:280E", "f0a5d68323cba5b73f93e38c4c421cdddfe93d6eb4584063e17f55299d9d28ab"⟩
    ["No deduction or credit shall be allowed for any amount paid or incurred during the taxable year in carrying on any trade or business if such trade or business (or the activities which comprise such trade or business) consists of trafficking in controlled substances (within the meaning of schedule I and II of the Controlled Substances Act) which is prohibited by Federal law or the law of any State in which such trade or business is conducted."]
    (fun x y => IndependentGiftExpenses.predictExpense x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentGiftExpenses.expense_agrees x).symm.trans h, fun h => (IndependentGiftExpenses.expense_agrees x).trans h⟩⟩

theorem us1411 : Agrees StatutoryCases.«US:1411»
    ⟨"US:1411", "7a9f2be6f654dae013964945530cee2089816c3ffd1b1e39330e83c964600d1f"⟩
    ["Except as provided in subsection (e)—",
     "In the case of an individual, there is hereby imposed (in addition to any other tax imposed by this subtitle) for each taxable year a tax equal to 3.8 percent of the lesser of—",
     "net investment income for such taxable year, or",
     "the excess (if any) of—",
     "the modified adjusted gross income for such taxable year, over",
     "the threshold amount.",
     "In the case of an estate or trust, there is hereby imposed (in addition to any other tax imposed by this subtitle) for each taxable year a tax of 3.8 percent of the lesser of—",
     "the undistributed net investment income for such taxable year, or",
     "the excess (if any) of—",
     "the adjusted gross income (as defined in section 67(e)) for such taxable year, over",
     "the dollar amount at which the highest tax bracket in section 1(e) begins for such taxable year.",
     "For purposes of this chapter, the term “threshold amount” means—",
     "in the case of a taxpayer making a joint return under section 6013 or a surviving spouse (as defined in section 2(a)), $250,000,",
     "in the case of a married taxpayer (as defined in section 7703) filing a separate return, ½ of the dollar amount determined under paragraph (1), and",
     "in any other case, $200,000.",
     "For purposes of this chapter—",
     "The term “net investment income” means the excess (if any) of—",
     "the sum of—",
     "gross income from interest, dividends, annuities, royalties, and rents, other than such income which is derived in the ordinary course of a trade or business not described in paragraph (2),",
     "other gross income derived from a trade or business described in paragraph (2), and",
     "net gain (to the extent taken into account in computing taxable income) attributable to the disposition of property other than property held in a trade or business not described in paragraph (2), over",
     "the deductions allowed by this subtitle which are properly allocable to such gross income or net gain.",
     "A trade or business is described in this paragraph if such trade or business is—",
     "a passive activity (within the meaning of section 469) with respect to the taxpayer, or",
     "a trade or business of trading in financial instruments or commodities (as defined in section 475(e)(2)).",
     "A rule similar to the rule of section 469(e)(1)(B) shall apply for purposes of this subsection.",
     "In the case of a disposition of an interest in a partnership or S corporation—",
     "gain from such disposition shall be taken into account under clause (iii) of paragraph (1)(A) only to the extent of the net gain which would be so taken into account by the transferor if all property of the partnership or S corporation were sold for fair market value immediately before the disposition of such interest, and",
     "a rule similar to the rule of subparagraph (A) shall apply to a loss from such disposition.",
     "The term “net investment income” shall not include any distribution from a plan or arrangement described in section 401(a), 403(a), 403(b), 408, 408A, or 457(b).",
     "Net investment income shall not include any item taken into account in determining self-employment income for such taxable year on which a tax is imposed by section 1401(b).",
     "For purposes of this chapter, the term “modified adjusted gross income” means adjusted gross income increased by the excess of—",
     "the amount excluded from gross income under section 911(a)(1), over",
     "the amount of any deductions (taken into account in computing adjusted gross income) or exclusions disallowed under section 911(d)(6) with respect to the amounts described in paragraph (1).",
     "This section shall not apply to—",
     "a nonresident alien, or",
     "a trust all of the unexpired interests in which are devoted to one or more of the purposes described in section 170(c)(2)(B)."]
    (fun x y => IndependentNIIT.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentNIIT.all_years x).symm.trans h, fun h => (IndependentNIIT.all_years x).trans h⟩⟩

theorem us1202 : Agrees StatutoryCases.«US:1202»
    ⟨"US:1202", "18e863da020087e37ecfc8e9fe9784ff5118d989cb259b11b9971eecc33c4558"⟩
    ["In the case of a taxpayer other than a corporation, gross income shall not include—",
     "except as provided in paragraphs (3) and (4), 50 percent of any gain from the sale or exchange of qualified small business stock acquired on or before the applicable date and held for more than 5 years, and",
     "the applicable percentage of any gain from the sale or exchange of qualified small business stock acquired after the applicable date and held for at least 3 years.",
     "In the case of qualified small business stock acquired after the date of the enactment of this paragraph in a corporation which is a qualified business entity (as defined in section 1397C(b)) during substantially all of the taxpayer’s holding period for such stock, paragraph (1) shall be applied by substituting “60 percent” for “50 percent”.",
     "Rules similar to the rules of paragraphs (5) and (7) of section 1400B(b) (as in effect before its repeal) shall apply for purposes of this paragraph.",
     "Subparagraph (A) shall not apply to gain attributable to periods after December 31, 2018 .",
     "The District of Columbia Enterprise Zone shall not be treated as an empowerment zone for purposes of this paragraph.",
     "In the case of qualified small business stock acquired after the date of the enactment of this paragraph and on or before the date of the enactment of the Creating Small Business Jobs Act of 2010—",
     "paragraph (1)(A) shall be applied by substituting “75 percent” for “50 percent”, and",
     "paragraph (2) shall not apply.",
     "In the case of any stock which would be described in the preceding sentence (but for this sentence), the acquisition date for purposes of this subsection shall be the first day on which such stock was held by the taxpayer determined after the application of section 1223.",
     "In the case of qualified small business stock acquired after the date of the enactment of the Creating Small Business Jobs Act of 2010 and on or before the applicable date—",
     "paragraph (1)(A) shall be applied by substituting “100 percent” for “50 percent”, 1 1 So in original. The comma probably should be followed by “and”.",
     "paragraph (2) shall not apply.",
     "In the case of any stock which would be described in the preceding sentence (but for this sentence), the acquisition date for purposes of this subsection shall be the first day on which such stock was held by the taxpayer determined after the application of section 1223.",
     "The applicable percentage under paragraph (1) shall be determined under the following table: Years stock held: Applicable percentage: 3 years 50% 4 years 75% 5 years or more 100%",
     "For purposes of this section—",
     "The term “applicable date” means the date of the enactment of this paragraph.",
     "In the case of any stock which would (but for this paragraph) be treated as having been acquired before, on, or after the applicable date, whichever is applicable, the acquisition date for purposes of this section shall be the first day on which such stock was held by the taxpayer determined after the application of section 1223.",
     "If the taxpayer has eligible gain for the taxable year from 1 or more dispositions of stock issued by any corporation, the aggregate amount of such gain from dispositions of stock issued by such corporation which may be taken into account under subsection (a) for the taxable year shall not exceed the greater of—",
     "the applicable dollar limit for the taxable year, or",
     "10 times the aggregate adjusted bases of qualified small business stock issued by such corporation and disposed of by the taxpayer during the taxable year.",
     "For purposes of subparagraph (B), the adjusted basis of any stock shall be determined without regard to any addition to basis after the date on which such stock was originally issued.",
     "For purposes of this subsection, the term “eligible gain” means any gain from the sale or exchange of qualified small business stock held for at least 3 years (more than 5 years in the case of stock acquired on or before the applicable date).",
     "In the case of a separate return by a married individual for any taxable year—",
     "paragraph (4)(A) shall be applied by substituting “$5,000,000” for “$10,000,000”, and",
     "paragraph (4)(B) shall be applied by substituting one-half of the dollar amount in effect under such paragraph for the taxable year for the amount so in effect.",
     "In the case of any joint return, the amount of gain taken into account under subsection (a) shall be allocated equally between the spouses for purposes of applying this subsection to subsequent taxable years.",
     "For purposes of this subsection, marital status shall be determined under section 7703.",
     "For purposes of paragraph (1)(A), the applicable dollar limit for any taxable year with respect to eligible gain from 1 or more dispositions by a taxpayer of qualified business stock of a corporation is—",
     "if such stock was acquired by the taxpayer on or before the applicable date, $10,000,000, reduced by the aggregate amount of eligible gain taken into account by the taxpayer under subsection (a) for prior taxable years and attributable to dispositions of stock issued by such corporation and acquired by the taxpayer before, on, or after the applicable date, and",
     "if such stock was acquired by the taxpayer after the applicable date, $15,000,000, reduced by the sum of—",
     "the aggregate amount of eligible gain taken into account by the taxpayer under subsection (a) for prior taxable years and attributable to dispositions of stock issued by such corporation and acquired by the taxpayer before, on, or after the applicable date, plus",
     "the aggregate amount of eligible gain taken into account by the taxpayer under subsection (a) for the taxable year and attributable to dispositions of stock issued by such corporation and acquired by the taxpayer on or before the applicable date.",
     "In the case of any taxable year beginning after 2026, the $15,000,000 amount in paragraph (4)(B) shall be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2025” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any increase under this subparagraph is not a multiple of $10,000, such increase shall be rounded to the nearest multiple of $10,000.",
     "If, for any taxable year, the eligible gain attributable to dispositions of stock issued by a corporation and acquired by the taxpayer after the applicable date exceeds the applicable dollar limit, then notwithstanding any increase under subparagraph (A) for any subsequent taxable year, the applicable dollar limit for such subsequent taxable year shall be zero.",
     "In the case of any taxable year beginning after 2026, the $75,000,000 amounts in paragraphs (1)(A) and (1)(B) shall each be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2025” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any increase under this paragraph is not a multiple of $10,000, such increase shall be rounded to the nearest multiple of $10,000.",
     "For purposes of this section—",
     "Except as otherwise provided in this section, the term “qualified small business stock” means any stock in a C corporation which is originally issued after the date of the enactment of the Revenue Reconciliation Act of 1993, if—",
     "as of the date of issuance, such corporation is a qualified small business, and",
     "except as provided in subsections (f) and (h), such stock is acquired by the taxpayer at its original issue (directly or through an underwriter)—",
     "in exchange for money or other property (not including stock), or",
     "as compensation for services provided to such corporation (other than services performed as an underwriter of such stock).",
     "Stock in a corporation shall not be treated as qualified small business stock unless, during substantially all of the taxpayer’s holding period for such stock, such corporation meets the active business requirements of subsection (e) and such corporation is a C corporation.",
     "Notwithstanding any provision of subsection (e), a corporation shall be treated as meeting the active business requirements of such subsection for any period during which such corporation qualifies as a specialized small business investment company.",
     "For purposes of clause (i), the term “specialized small business investment company” means any eligible corporation (as defined in subsection (e)(4)) which is licensed to operate under section 301(d) of the Small Business Investment Act of 1958 (as in effect on May 13, 1993 ).",
     "Stock acquired by the taxpayer shall not be treated as qualified small business stock if, at any time during the 4-year period beginning on the date 2 years before the issuance of such stock, the corporation issuing such stock purchased (directly or indirectly) any of its stock from the taxpayer or from a person related (within the meaning of section 267(b) or 707(b)) to the taxpayer.",
     "Stock issued by a corporation shall not be treated as qualified business stock if, during the 2-year period beginning on the date 1 year before the issuance of such stock, such corporation made 1 or more purchases of its stock with an aggregate value (as of the time of the respective purchases) exceeding 5 percent of the aggregate value of all of its stock as of the beginning of such 2-year period.",
     "If any transaction is treated under section 304(a) as a distribution in redemption of the stock of any corporation, for purposes of subparagraphs (A) and (B), such corporation shall be treated as purchasing an amount of its stock equal to the amount treated as such a distribution under section 304(a).",
     "For purposes of this section—",
     "The term “qualified small business” means any domestic corporation which is a C corporation if—",
     "the aggregate gross assets of such corporation (or any predecessor thereof) at all times on or after the date of the enactment of the Revenue Reconciliation Act of 1993 and before the issuance did not exceed $75,000,000,",
     "the aggregate gross assets of such corporation immediately after the issuance (determined by taking into account amounts received in the issuance) do not exceed $75,000,000, and",
     "such corporation agrees to submit such reports to the Secretary and to shareholders as the Secretary may require to carry out the purposes of this section.",
     "For purposes of paragraph (1), the term “aggregate gross assets” means the amount of cash and the aggregate adjusted bases of other property held by the corporation.",
     "For purposes of subparagraph (A), the adjusted basis of any property contributed to the corporation (or other property with a basis determined in whole or in part by reference to the adjusted basis of property so contributed) shall be determined as if the basis of the property contributed to the corporation (immediately after such contribution) were equal to its fair market value as of the time of such contribution.",
     "All corporations which are members of the same parent-subsidiary controlled group shall be treated as 1 corporation for purposes of this subsection.",
     "For purposes of subparagraph (A), the term “parent-subsidiary controlled group” means any controlled group of corporations as defined in section 1563(a)(1), except that—",
     "“more than 50 percent” shall be substituted for “at least 80 percent” each place it appears in section 1563(a)(1), and",
     "section 1563(a)(4) shall not apply.",
     "For purposes of subsection (c)(2), the requirements of this subsection are met by a corporation for any period if during such period—",
     "at least 80 percent (by value) of the assets of such corporation are used by such corporation in the active conduct of 1 or more qualified trades or businesses, and",
     "such corporation is an eligible corporation.",
     "For purposes of paragraph (1), if, in connection with any future qualified trade or business, a corporation is engaged in—",
     "start-up activities described in section 195(c)(1)(A),",
     "activities resulting in the payment or incurring of expenditures which are treated as foreign research or experimental expenditures under section 174 or domestic research or experimental expenditures under section 174A, or",
     "activities with respect to in-house research expenses described in section 41(b)(4),",
     "assets used in such activities shall be treated as used in the active conduct of a qualified trade or business. Any determination under this paragraph shall be made without regard to whether a corporation has any gross income from such activities at the time of the determination.",
     "For purposes of this subsection, the term “qualified trade or business” means any trade or business other than—",
     "any trade or business involving the performance of services in the fields of health, law, engineering, architecture, accounting, actuarial science, performing arts, consulting, athletics, financial services, brokerage services, or any trade or business where the principal asset of such trade or business is the reputation or skill of 1 or more of its employees,",
     "any banking, insurance, financing, leasing, investing, or similar business,",
     "any farming business (including the business of raising or harvesting trees),",
     "any business involving the production or extraction of products of a character with respect to which a deduction is allowable under section 613 or 613A, and",
     "any business of operating a hotel, motel, restaurant, or similar business.",
     "For purposes of this subsection, the term “eligible corporation” means any domestic corporation; except that such term shall not include—",
     "a DISC or former DISC,",
     "a regulated investment company, real estate investment trust, or REMIC, and",
     "a cooperative.",
     "For purposes of this subsection, stock and debt in any subsidiary corporation shall be disregarded and the parent corporation shall be deemed to own its ratable share of the subsidiary’s assets, and to conduct its ratable share of the subsidiary’s activities.",
     "A corporation shall be treated as failing to meet the requirements of paragraph (1) for any period during which more than 10 percent of the value of its assets (in excess of liabilities) consists of stock or securities in other corporations which are not subsidiaries of such corporation (other than assets described in paragraph (6)).",
     "For purposes of this paragraph, a corporation shall be considered a subsidiary if the parent owns more than 50 percent of the combined voting power of all classes of stock entitled to vote, or more than 50 percent in value of all outstanding stock, of such corporation.",
     "For purposes of paragraph (1)(A), any assets which—",
     "are held as a part of the reasonably required working capital needs of a qualified trade or business of the corporation, or",
     "are held for investment and are reasonably expected to be used within 2 years to finance research and experimentation in a qualified trade or business or increases in working capital needs of a qualified trade or business,",
     "shall be treated as used in the active conduct of a qualified trade or business. For periods after the corporation has been in existence for at least 2 years, in no event may more than 50 percent of the assets of the corporation qualify as used in the active conduct of a qualified trade or business by reason of this paragraph.",
     "A corporation shall not be treated as meeting the requirements of paragraph (1) for any period during which more than 10 percent of the total value of its assets consists of real property which is not used in the active conduct of a qualified trade or business. For purposes of the preceding sentence, the ownership of, dealing in, or renting of real property shall not be treated as the active conduct of a qualified trade or business.",
     "For purposes of paragraph (1), rights to computer software which produces active business computer software royalties (within the meaning of section 543(d)(1)) shall be treated as an asset used in the active conduct of a trade or business.",
     "If any stock in a corporation is acquired solely through the conversion of other stock in such corporation which is qualified small business stock in the hands of the taxpayer—",
     "the stock so acquired shall be treated as qualified small business stock in the hands of the taxpayer, and",
     "the stock so acquired shall be treated as having been held during the period during which the converted stock was held.",
     "If any amount included in gross income by reason of holding an interest in a pass-thru entity meets the requirements of paragraph (2)—",
     "such amount shall be treated as gain described in subsection (a), and",
     "for purposes of applying subsection (b), such amount shall be treated as gain from a disposition of stock in the corporation issuing the stock disposed of by the pass-thru entity and the taxpayer’s proportionate share of the adjusted basis of the pass-thru entity in such stock shall be taken into account.",
     "An amount meets the requirements of this paragraph if—",
     "such amount is attributable to gain on the sale or exchange by the pass-thru entity of stock which is qualified small business stock in the hands of such entity (determined by treating such entity as an individual) and which was held by such entity for at least 3 years (more than 5 years in the case of stock acquired on or before the applicable date), and",
     "such amount is includible in the gross income of the taxpayer by reason of the holding of an interest in such entity which was held by the taxpayer on the date on which such pass-thru entity acquired such stock and at all times thereafter before the disposition of such stock by such pass-thru entity.",
     "Paragraph (1) shall not apply to any amount to the extent such amount exceeds the amount to which paragraph (1) would have applied if such amount were determined by reference to the interest the taxpayer held in the pass-thru entity on the date the qualified small business stock was acquired.",
     "For purposes of this subsection, the term “pass-thru entity” means—",
     "any partnership,",
     "any S corporation,",
     "any regulated investment company, and",
     "any common trust fund.",
     "For purposes of this section—",
     "In the case of a transfer described in paragraph (2), the transferee shall be treated as—",
     "having acquired such stock in the same manner as the transferor, and",
     "having held such stock during any continuous period immediately preceding the transfer during which it was held (or treated as held under this subsection) by the transferor.",
     "A transfer is described in this subsection if such transfer is—",
     "by gift,",
     "at death, or",
     "from a partnership to a partner of stock with respect to which requirements similar to the requirements of subsection (g) are met at the time of the transfer (without regard to the 5-year holding period requirement).",
     "Rules similar to the rules of section 1244(d)(2) shall apply for purposes of this section.",
     "In the case of a transaction described in section 351 or a reorganization described in section 368, if qualified small business stock is exchanged for other stock which would not qualify as qualified small business stock but for this subparagraph, such other stock shall be treated as qualified small business stock acquired on the date on which the exchanged stock was acquired.",
     "This section shall apply to gain from the sale or exchange of stock treated as qualified small business stock by reason of subparagraph (A) only to the extent of the gain which would have been recognized at the time of the transfer described in subparagraph (A) if section 351 or 368 had not applied at such time. The preceding sentence shall not apply if the stock which is treated as qualified small business stock by reason of subparagraph (A) is issued by a corporation which (as of the time of the transfer described in subparagraph (A)) is a qualified small business.",
     "For purposes of this paragraph, stock treated as qualified small business stock under subparagraph (A) shall be so treated for subsequent transactions or reorganizations, except that the limitation of subparagraph (B) shall be applied as of the time of the first transfer to which such limitation applied (determined after the application of the second sentence of subparagraph (B)).",
     "In the case of a transaction described in section 351, this paragraph shall apply only if, immediately after the transaction, the corporation issuing the stock owns directly or indirectly stock representing control (within the meaning of section 368(c)) of the corporation whose stock was exchanged.",
     "For purposes of this section—",
     "In the case where the taxpayer transfers property (other than money or stock) to a corporation in exchange for stock in such corporation—",
     "such stock shall be treated as having been acquired by the taxpayer on the date of such exchange, and",
     "the basis of such stock in the hands of the taxpayer shall in no event be less than the fair market value of the property exchanged.",
     "If the adjusted basis of any qualified small business stock is adjusted by reason of any contribution to capital after the date on which such stock was originally issued, in determining the amount of the adjustment by reason of such contribution, the basis of the contributed property shall in no event be treated as less than its fair market value on the date of the contribution.",
     "If the taxpayer has an offsetting short position with respect to any qualified small business stock, subsection (a) shall not apply to any gain from the sale or exchange of such stock unless—",
     "such stock was held by the taxpayer for at least 3 years (more than 5 years in the case of stock acquired on or before the applicable date) as of the first day on which there was such a short position, and",
     "the taxpayer elects to recognize gain as if such stock were sold on such first day for its fair market value.",
     "For purposes of paragraph (1), the taxpayer shall be treated as having an offsetting short position with respect to any qualified small business stock if—",
     "the taxpayer has made a short sale of substantially identical property,",
     "the taxpayer has acquired an option to sell substantially identical property at a fixed price, or",
     "to the extent provided in regulations, the taxpayer has entered into any other transaction which substantially reduces the risk of loss from holding such qualified small business stock.",
     "For purposes of the preceding sentence, any reference to the taxpayer shall be treated as including a reference to any person who is related (within the meaning of section 267(b) or 707(b)) to the taxpayer.",
     "The Secretary shall prescribe such regulations as may be appropriate to carry out the purposes of this section, including regulations to prevent the avoidance of the purposes of this section through split-ups, shell corporations, partnerships, or otherwise."]
    (fun x y => IndependentStock.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentStock.all_facts x).symm.trans h, fun h => (IndependentStock.all_facts x).trans h⟩⟩

theorem us7703 : Agrees StatutoryCases.«US:7703»
    ⟨"US:7703", "6915e2177407b4902d5a63234614ef3aaaedbe666b89d280a79c9ed2827a2c4b"⟩
    ["For purposes of part V of subchapter B of chapter 1 and those provisions of this title which refer to this subsection—",
     "the determination of whether an individual is married shall be made as of the close of his taxable year; except that if his spouse dies during his taxable year such determination shall be made as of the time of such death; and",
     "an individual legally separated from his spouse under a decree of divorce or of separate maintenance shall not be considered as married.",
     "For purposes of those provisions of this title which refer to this subsection, if—",
     "an individual who is married (within the meaning of subsection (a)) and who files a separate return maintains as his home a household which constitutes for more than one-half of the taxable year the principal place of abode of a child (within the meaning of section 152(f)(1)) with respect to whom such individual is entitled to a deduction for the taxable year under section 151 (or would be so entitled but for section 152(e)),",
     "such individual furnishes over one-half of the cost of maintaining such household during the taxable year, and",
     "during the last 6 months of the taxable year, such individual’s spouse is not a member of such household,",
     "such individual shall not be considered as married."]
    (fun x y => ReviewedAssetsFamily.Marriage.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (ReviewedAssetsFamily.Marriage.proved x).symm.trans h, fun h => (ReviewedAssetsFamily.Marriage.proved x).trans h⟩⟩

def «US:1001» : Site :=
  detailed StatutoryCases.«US:1001»
    CheckFederalUniformBasis.estateSale ``CheckFederalUniformBasis.agrees
    ["以本年度的财产权变化、对价、费用、债务解除和基础凭证为事实。分别输入 §164(d) 分摊的双方税金、§266 资本化额、§61(a)(12) 单独计的债务消灭额。数字资产的价值和交易费先按 26 CFR 1.1001-7 归属。Reg. §1.1001-1(b)(3) 例 3 保留原所有人在以前年度已按 §266 资本化的税金。",
     "依法确定取得时的特殊税基与 §1016 的增减记录。确定 §170 减除、可结转或延期的金额，以及从 §§1014、1015、1041 整体税基中分得的部分。个人用途等损失的可抵扣性另按 §165。",
     "非确认额、分期资格、合同价、今年含视同支付的本金及出售年度立即确认的追回额按各授权条款确定。附条件付款或年金等特别重算先取得该条当年可推迟的余额。otherDisposition 只给实现损益，§1001(c) 的默认全额确认作用于销售与交换。比例保留分子和分母。",
     "在原有事实外，查明调整后税基中有多少来自 2010 年死亡者的有效 §1022 选择，和已列明的 §§1014、1015、1041 分额去重。核实证券是否在既定市场交易、分期收款的出售年度及此前已确认额。"]

theorem us1001 : Agrees «US:1001»
    ⟨"US:1001", "2304ea1a46daa808972f66f063c3ddccda84fa7bcc6004c324e52297ca688dad"⟩
    ["The gain from the sale or other disposition of property shall be the excess of the amount realized therefrom over the adjusted basis provided in section 1011 for determining gain, and the loss shall be the excess of the adjusted basis provided in such section for determining loss over the amount realized.",
     "The amount realized from the sale or other disposition of property shall be the sum of any money received plus the fair market value of the property (other than money) received. In determining the amount realized—",
     "there shall not be taken into account any amount received as reimbursement for real property taxes which are treated under section 164(d) as imposed on the purchaser, and",
     "there shall be taken into account amounts representing real property taxes which are treated under section 164(d) as imposed on the taxpayer if such taxes are to be paid by the purchaser.",
     "Except as otherwise provided in this subtitle, the entire amount of the gain or loss, determined under this section, on the sale or exchange of property shall be recognized.",
     "Nothing in this section shall be construed to prevent (in the case of property sold under contract providing for payment in installments) the taxation of that portion of any installment payment representing gain or profit in the year in which such payment is received.",
     "In determining gain or loss from the sale or other disposition of a term interest in property, that portion of the adjusted basis of such interest which is determined pursuant to section 1014, 1015, or 1041 (to the extent that such adjusted basis is a portion of the entire adjusted basis of the property) shall be disregarded.",
     "For purposes of paragraph (1), the term “term interest in property” means—",
     "a life interest in property,",
     "an interest in property for a term of years, or",
     "an income interest in a trust.",
     "Paragraph (1) shall not apply to a sale or other disposition which is a part of a transaction in which the entire interest in property is transferred to any person or persons."]
    (fun x y => CheckFederalUniformBasis.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (CheckFederalUniformBasis.supplemental_agrees x).symm.trans h, fun h => (CheckFederalUniformBasis.supplemental_agrees x).trans h⟩⟩

theorem us1011 : Agrees StatutoryCases.«US:1011»
    ⟨"US:1011", "03c692effdb7395c846f16407c4c8a10ac331913937a712732a4dc878f1a0f22"⟩
    ["The adjusted basis for determining the gain or loss from the sale or other disposition of property, whenever acquired, shall be the basis (determined under section 1012 or other applicable sections of this subchapter and subchapters C (relating to corporate distributions and adjustments), K (relating to partners and partnerships), and P (relating to capital gains and losses)), adjusted as provided in section 1016.",
     "If a deduction is allowable under section 170 (relating to charitable contributions) by reason of a sale, then the adjusted basis for determining the gain from such sale shall be that portion of the adjusted basis which bears the same ratio to the adjusted basis as the amount realized bears to the fair market value of the property."]
    (fun x y => ReviewedAssetsFamily.Sale.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (ReviewedAssetsFamily.Sale.proved x).symm.trans h, fun h => (ReviewedAssetsFamily.Sale.proved x).trans h⟩⟩

theorem us1091 : Agrees StatutoryCases.«US:1091»
    ⟨"US:1091", "5652c4043e960363c8396242cd256ebd46dde0ed4644e6e46eb7cbe978e53575"⟩
    ["In the case of any loss claimed to have been sustained from any sale or other disposition of shares of stock or securities where it appears that, within a period beginning 30 days before the date of such sale or disposition and ending 30 days after such date, the taxpayer has acquired (by purchase or by an exchange on which the entire amount of gain or loss was recognized by law), or has entered into a contract or option so to acquire, substantially identical stock or securities, then no deduction shall be allowed under section 165 unless the taxpayer is a dealer in stock or securities and the loss is sustained in a transaction made in the ordinary course of such business. For purposes of this section, the term “stock or securities” shall, except as provided in regulations, include contracts or options to acquire or sell stock or securities.",
     "If the amount of stock or securities acquired (or covered by the contract or option to acquire) is less than the amount of stock or securities sold or otherwise disposed of, then the particular shares of stock or securities the loss from the sale or other disposition of which is not deductible shall be determined under regulations prescribed by the Secretary.",
     "If the amount of stock or securities acquired (or covered by the contract or option to acquire) is not less than the amount of stock or securities sold or otherwise disposed of, then the particular shares of stock or securities the acquisition of which (or the contract or option to acquire which) resulted in the nondeductibility of the loss shall be determined under regulations prescribed by the Secretary.",
     "If the property consists of stock or securities the acquisition of which (or the contract or option to acquire which) resulted in the nondeductibility (under this section or corresponding provisions of prior internal revenue laws) of the loss from the sale or other disposition of substantially identical stock or securities, then the basis shall be the basis of the stock or securities so sold or disposed of, increased or decreased, as the case may be, by the difference, if any, between the price at which the property was acquired and the price at which such substantially identical stock or securities were sold or otherwise disposed of.",
     "Rules similar to the rules of subsection (a) shall apply to any loss realized on the closing of a short sale of (or the sale, exchange, or termination of a securities futures contract to sell) stock or securities if, within a period beginning 30 days before the date of such closing and ending 30 days after such date—",
     "substantially identical stock or securities were sold, or",
     "another short sale of (or securities futures contracts to sell) substantially identical stock or securities was entered into.",
     "For purposes of this subsection, the term “securities futures contract” has the meaning provided by section 1234B(c).",
     "This section shall not fail to apply to a contract or option to acquire or sell stock or securities solely by reason of the fact that the contract or option settles in (or could be settled in) cash or property other than such stock or securities."]
    (fun x y => IndependentWash.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentWash.all_facts x).symm.trans h, fun h => (IndependentWash.all_facts x).trans h⟩⟩

def «US:1012» : Site :=
  detailed StatutoryCases.«US:1012»
    IndependentBasis.methodRule ``IndependentBasis.methods_agree
    ["初始成本按实际交易支付额列，含依法资本化的购入费用、公允市价和有关债务的发行价或现值。法定例外依 O、C、K、P 分章先独立核定双基础，如金额缺失则待核。房产税按 §164(d) 每个税期分别申报，另付或承担的税金须已从卖方收款剔除。",
     "一次计算一个证券、一个有效成本账户和一种成交价格。匿名整数标识对应持有人、托管人、账户、CUSIP 或等价识别号，数量用统一份额刻度。各批次填处置前已应用 §1016、§1091 和之前交易调整的双基础，包括方法更改前应保留的历史平均额。交易盈亏为 §1001 的实现额。",
     "股票分类、§851(b) 及基金登记、§6045(g) 的实际 covered 身份、指定证券适用日、§316 股息、再投资计划、持有与书面选择和按期撤回均需有记录。aggregateTrade 只适用于一个指令同日分次成交、出一张总价或均价确认书且未及时书面选择逐笔价。亏损赠与股市价选择须符合书面期限和持续性。",
     "托管方式、证券交付、经纪商书面确认、联储记账建议、Rule 15c6-1 时限和交易时间顺序按实际凭证。退回一般法之后的基础在 leaveAverage 给出。数字资产按个别钱包或账户提供全库存，余额须先按可用的 Rev. Proc. 2024-28 等确定归属。2025 临时识别只针对纳税人的成本及持有期，券商申报的口径另按 §6045。",
     "分别核实每笔的购入日、计划生效日、covered 状态、有效选择及所用计价方法。金额按明列的不同依据复算。"]

theorem us1012 : Agrees «US:1012»
    ⟨"US:1012", "67568214c1559fbc7eab96955f35e5bd37c855291ae61f29302f336328a3f6af"⟩
    ["The basis of property shall be the cost of such property, except as otherwise provided in this subchapter and subchapters C (relating to corporate distributions and adjustments), K (relating to partners and partnerships), and P (relating to capital gains and losses).",
     "The cost of real property shall not include any amount in respect of real property taxes which are treated under section 164(d) as imposed on the taxpayer.",
     "In the case of the sale, exchange, or other disposition of a specified security on or after the applicable date, the conventions prescribed by regulations under this section shall be applied on an account by account basis.",
     "Except as provided in subparagraph (B), any stock for which an average basis method is permissible under this section which is acquired before January 1, 2012 , shall be treated as a separate account from any such stock acquired on or after such date.",
     "If a regulated investment company described in subparagraph (A) elects to have this subparagraph apply with respect to one or more of its stockholders—",
     "subparagraph (A) shall not apply with respect to any stock in such regulated investment company held by such stockholders, and",
     "all stock in such regulated investment company which is held by such stockholders shall be treated as covered securities described in section 6045(g)(3) without regard to the date of the acquisition of such stock.",
     "A rule similar to the rule of the preceding sentence shall apply with respect to a broker holding such stock as a nominee.",
     "For purposes of this section, the terms “specified security” and “applicable date” shall have the meaning given such terms in section 6045(g).",
     "In the case of any stock acquired after December 31, 2011 , in connection with a dividend reinvestment plan, the basis of such stock while held as part of such plan shall be determined using one of the methods which may be used for determining the basis of stock in a regulated investment company.",
     "In the case of the transfer to another account of stock to which paragraph (1) applies, such stock shall have a cost basis in such other account equal to its basis in the dividend reinvestment plan immediately before such transfer (properly adjusted for any fees or other charges taken into account in connection with such transfer).",
     "Rules similar to the rules of subsection (c)(2) shall apply for purposes of this subsection.",
     "Notwithstanding paragraph (1), in the case of an election under rules similar to the rules of subsection (c)(2)(B) with respect to stock held in connection with a dividend reinvestment plan, the average basis method is permissible with respect to all such stock without regard to the date of the acquisition of such stock.",
     "For purposes of this subsection—",
     "The term “dividend reinvestment plan” means any arrangement under which dividends on any stock are reinvested in stock identical to the stock with respect to which the dividends are paid.",
     "Stock shall be treated as acquired in connection with a dividend reinvestment plan if such stock is acquired pursuant to such plan or if the dividends paid on such stock are subject to such plan."]
    (fun x y => IndependentBasis.predictMethods x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentBasis.all_methods x).symm.trans h, fun h => (IndependentBasis.all_methods x).trans h⟩⟩

theorem us1212 : Agrees StatutoryCases.«US:1212»
    ⟨"US:1212", "c7d894bf5368e9723d1913e4d28359602b41d1a105769aac0102ba7522d857e3"⟩
    ["If a corporation has a net capital loss for any taxable year (hereinafter in this paragraph referred to as the “loss year”), the amount thereof shall be—",
     "a capital loss carryback to each of the 3 taxable years preceding the loss year, but only to the extent—",
     "such loss is not attributable to a foreign expropriation capital loss, and",
     "the carryback of such loss does not increase or produce a net operating loss (as defined in section 172(c)) for the taxable year to which it is being carried back;",
     "except as provided in subparagraph (C), a capital loss carryover to each of the 5 taxable years succeeding the loss year; and",
     "a capital loss carryover to each of the 10 taxable years succeeding the loss year, but only to the extent such loss is attributable to a foreign expropriation loss,",
     "and shall be treated as a short-term capital loss in each such taxable year. The entire amount of the net capital loss for any taxable year shall be carried to the earliest of the taxable years to which such loss may be carried, and the portion of such loss which shall be carried to each of the other taxable years to which such loss may be carried shall be the excess, if any, of such loss over the total of the capital gain net income for each of the prior taxable years to which such loss may be carried. For purposes of the preceding sentence, the capital gain net income for any such prior taxable year shall be computed without regard to the net capital loss for the loss year or for any taxable year thereafter. In the case of any net capital loss which cannot be carried back in full to a preceding taxable year by reason of clause (ii) of subparagraph (A), the capital gain net income for such prior taxable year shall in no case be treated as greater than the amount of such loss which can be carried back to such preceding taxable year upon the application of such clause (ii).",
     "For purposes of this subsection, the term “foreign expropriation capital loss” means, for any taxable year, the sum of the losses taken into account in computing the net capital loss for such year which are—",
     "losses sustained directly by reason of the expropriation, intervention, seizure, or similar taking of property by the government of any foreign country, any political subdivision thereof, or any agency or instrumentality of the foregoing, or",
     "losses (treated under section 165(g)(1) as losses from the sale or exchange of capital assets) from securities which become worthless by reason of the expropriation, intervention, seizure, or similar taking of property by the government of any foreign country, any political subdivision thereof, or any agency or instrumentality of the foregoing.",
     "For purposes of paragraph (1), the portion of any net capital loss for any taxable year attributable to a foreign expropriation capital loss is the amount of the foreign expropriation capital loss for such year (but not in excess of the net capital loss for such year).",
     "For purposes of paragraph (1), if a portion of a net capital loss for any taxable year is attributable to a foreign expropriation capital loss, such portion shall be considered to be a separate net capital loss for such year to be applied after the other portion of such net capital loss.",
     "If a regulated investment company has a net capital loss for any taxable year—",
     "paragraph (1) shall not apply to such loss,",
     "the excess of the net short-term capital loss over the net long-term capital gain for such year shall be a short-term capital loss arising on the first day of the next taxable year, and",
     "the excess of the net long-term capital loss over the net short-term capital gain for such year shall be a long-term capital loss arising on the first day of the next taxable year.",
     "If a net capital loss to which paragraph (1) applies is carried over to a taxable year of a regulated investment company—",
     "Clauses (ii) and (iii) of subparagraph (A) shall be applied without regard to any amount treated as a short-term capital loss under paragraph (1).",
     "Paragraph (1) shall be applied by substituting “net capital loss for the loss year or any taxable year thereafter (other than a net capital loss to which paragraph (3)(A) applies)” for “net capital loss for the loss year or any taxable year thereafter”.",
     "A net capital loss of a corporation shall not be carried back under paragraph (1)(A) to a taxable year—",
     "for which it is a regulated investment company (as defined in section 851), or",
     "for which it is a real estate investment trust (as defined in section 856).",
     "If a taxpayer other than a corporation has a net capital loss for any taxable year—",
     "the excess of the net short-term capital loss over the net long-term capital gain for such year shall be a short-term capital loss in the succeeding taxable year, and",
     "the excess of the net long-term capital loss over the net short-term capital gain for such year shall be a long-term capital loss in the succeeding taxable year.",
     "For purposes of determining the excess referred to in subparagraph (A) or (B) of paragraph (1), there shall be treated as a short-term capital gain in the taxable year an amount equal to the lesser of—",
     "the amount allowed for the taxable year under paragraph (1) or (2) of section 1211(b), or",
     "the adjusted taxable income for such taxable year.",
     "For purposes of subparagraph (A), the term “adjusted taxable income” means taxable income increased by the sum of—",
     "the amount allowed for the taxable year under paragraph (1) or (2) of section 1211(b), and",
     "the deduction allowed for such year under section 151 or any deduction in lieu thereof.",
     "For purposes of the preceding sentence, any excess of the deductions allowed for the taxable year over the gross income for such year shall be taken into account as negative taxable income.",
     "If a taxpayer (other than a corporation) has a net section 1256 contracts loss for the taxable year and elects to have this subsection apply to such taxable year, the amount of such net section 1256 contracts loss—",
     "shall be a carryback to each of the 3 taxable years preceding the loss year, and",
     "to the extent that, after the application of paragraphs (2) and (3), such loss is allowed as a carryback to any such preceding taxable year—",
     "40 percent of the amount so allowed shall be treated as a short-term capital loss from section 1256 contracts, and",
     "60 percent of the amount so allowed shall be treated as a long-term capital loss from section 1256 contracts.",
     "The entire amount of the net section 1256 contracts loss for any taxable year shall be carried to the earliest of the taxable years to which such loss may be carried back under paragraph (1). The portion of such loss which shall be carried to each of the 2 other taxable years to which such loss may be carried back shall be the excess (if any) of such loss over the portion of such loss which, after the application of paragraph (3), was allowed as a carryback for any prior taxable year.",
     "An amount shall be allowed as a carryback under paragraph (1) to any prior taxable year only to the extent—",
     "such amount does not exceed the net section 1256 contract gain for such year, and",
     "the allowance of such carryback does not increase or produce a net operating loss (as defined in section 172(c)) for such year.",
     "For purposes of paragraph (1), the term “net section 1256 contracts loss” means the lesser of—",
     "the net capital loss for the taxable year determined by taking into account only gains and losses from section 1256 contracts, or",
     "the sum of the amounts which, but for paragraph (6)(A), would be treated as capital losses in the succeeding taxable year under subparagraphs (A) and (B) of subsection (b)(1).",
     "For purposes of paragraph (1)—",
     "The term “net section 1256 contract gain” means the lesser of—",
     "the capital gain net income for the taxable year determined by taking into account only gains and losses from section 1256 contracts, or",
     "the capital gain net income for the taxable year.",
     "The net section 1256 contract gain for any taxable year before the loss year shall be computed without regard to the net section 1256 contracts loss for the loss year or for any taxable year thereafter.",
     "For purposes of applying subsection (b)(1), if any portion of the net section 1256 contracts loss for any taxable year is allowed as a carryback under paragraph (1) to any preceding taxable year—",
     "40 percent of the amount allowed as a carryback shall be treated as a short-term capital gain for the loss year, and",
     "60 percent of the amount allowed as a carryback shall be treated as a long-term capital gain for the loss year.",
     "Any amount carried forward as a short-term or long-term capital loss to any taxable year under subsection (b)(1) (after the application of subparagraph (A)) shall, to the extent attributable to losses from section 1256 contracts, be treated as loss from section 1256 contracts for such taxable year.",
     "For purposes of this subsection—",
     "The term “section 1256 contract” means any section 1256 contract (as defined in section 1256(b)) to which section 1256 applies.",
     "This subsection shall not apply to any estate or trust."]
    (fun x y => IndependentCarry.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCarry.all_books x).symm.trans h, fun h => (IndependentCarry.all_books x).trans h⟩⟩

theorem us151 : Agrees StatutoryCases.«US:151»
    ⟨"US:151", "6fc86e46e48a1b47b732d0ef2f368785f2a191ebef8940d6b0f8d5ac5422f3df"⟩
    ["In the case of an individual, the exemptions provided by this section shall be allowed as deductions in computing taxable income.",
     "An exemption of the exemption amount for the taxpayer; and an additional exemption of the exemption amount for the spouse of the taxpayer if a joint return is not made by the taxpayer and his spouse, and if the spouse, for the calendar year in which the taxable year of the taxpayer begins, has no gross income and is not the dependent of another taxpayer.",
     "An exemption of the exemption amount for each individual who is a dependent (as defined in section 152) of the taxpayer for the taxable year.",
     "For purposes of this section—",
     "Except as otherwise provided in this subsection, the term “exemption amount” means $2,000.",
     "In the case of an individual with respect to whom a deduction under this section is allowable to another taxpayer for a taxable year beginning in the calendar year in which the individual’s taxable year begins, the exemption amount applicable to such individual for such individual’s taxable year shall be zero.",
     "In the case of any taxpayer whose adjusted gross income for the taxable year exceeds the applicable amount in effect under section 68(b), 1 1 See References in Text note below. the exemption amount shall be reduced by the applicable percentage.",
     "For purposes of subparagraph (A), the term “applicable percentage” means 2 percentage points for each $2,500 (or fraction thereof) by which the taxpayer’s adjusted gross income for the taxable year exceeds the applicable amount in effect under section 68(b). 1 In the case of a married individual filing a separate return, the preceding sentence shall be applied by substituting “$1,250” for “$2,500”. In no event shall the applicable percentage exceed 100 percent.",
     "The provisions of this paragraph shall not apply for purposes of determining whether a deduction under this section with respect to any individual is allowable to another taxpayer for any taxable year.",
     "Except as provided in paragraph (5), in the case of any taxable year beginning in a calendar year after 1989, the dollar amount contained in paragraph (1) shall be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, by substituting “calendar year 1988” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "In the case of a taxable year beginning after December 31, 2017 —",
     "The term “exemption amount” means zero.",
     "For purposes of any other provision of this title, the reduction of the exemption amount to zero under subparagraph (A) shall not be taken into account in determining whether a deduction is allowed or allowable, or whether a taxpayer is entitled to a deduction, under this section.",
     "In the case of a taxable year beginning before January 1, 2029 , there shall be allowed a deduction in an amount equal to $6,000 for each qualified individual with respect to the taxpayer.",
     "For purposes of clause (i), the term “qualified individual” means—",
     "the taxpayer, if the taxpayer has attained age 65 before the close of the taxable year, and",
     "in the case of a joint return, the taxpayer’s spouse, if such spouse has attained age 65 before the close of the taxable year.",
     "In the case of any taxpayer for any taxable year, the $6,000 amount in clause (i) shall be reduced (but not below zero) by 6 percent of so much of the taxpayer’s modified adjusted gross income as exceeds $75,000 ($150,000 in the case of a joint return).",
     "For purposes of this clause, the term “modified adjusted gross income” means the adjusted gross income of the taxpayer for the taxable year increased by any amount excluded from gross income under section 911, 931, or 933.",
     "Clause (i) shall not apply with respect to a qualified individual unless the taxpayer includes such qualified individual’s social security number on the return of tax for the taxable year.",
     "For purposes of subclause (I), the term “social security number” has the meaning given such term in section 24(h)(7).",
     "If the taxpayer is a married individual (within the meaning of section 7703), this subparagraph shall apply only if the taxpayer and the taxpayer’s spouse file a joint return for the taxable year.",
     "No exemption shall be allowed under this section with respect to any individual unless the TIN of such individual is included on the return claiming the exemption."]
    (fun x y => IndependentSenior.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentSenior.all_people x).symm.trans h, fun h => (IndependentSenior.all_people x).trans h⟩⟩

def «US:221» : Site :=
  detailed StatutoryCases.«US:221»
    IndependentLoan.educationInterest ``IndependentLoan.interest_agrees
    ["按 2025 年个人申报。依 §7703 的认定日录婚姻，按 §6013 和其他身份规则先核定 filing。claimedByAnother 指本人或联报配偶被他人实际合法申报。若被申报资格或分居身份有争议，须先核实。",
     "每一贷款列全借款时的用途及再融资来源，原费用在不同贷款之间分配且只记一次。先按法律和院校材料核实 §25A、§152、§267(b)、§707(b)(1)、§72(p) 的身份和类别，按 1997 年适用版本认定就学成本。用同一单位填修读量与全日制量。",
     "代付、发行折价、资本化利息、债务本金及利息的付款分摊先依适用规则核定。金额为美元。§529 只填依法获排除的还款收益，核对每人累计还贷分配限额。逐账户核对 §127、其他扣除及资助，重合金额去重。",
     "beforeIRAAndForeignExclusions 填已适用 §§86、135、137、469，但尚未扣除 §§219、221 或实施有关境外排除的数额。各人的传统 IRA 供款和限额计算所需事实须同年、同身份并彼此一致。",
     "采用 IRS 公布的指数化门槛，输入整美元。按全精度比例计算，保留不足一美分的部分，扣除额转列 Schedule 1 第 21 行时取最近整美元，恰好半美元向上。工作表选择三位小数比例时应另核边界。",
     "dependentUnder221d3 表示现行 §221(d)(4) 所指资格。计入本人全部合格债务及 §529(c)(9) 偿还本金或利息而免税的收益，含全程免息债务。早期规则只计有付息义务的账户。新计算器按同一输入另查无付息义务的账户。",
     "只列本申报单位负有偿还义务的贷款。核实 §529 免税收益与所还合格债务的对应关系，纳入符合条件的免息贷款本金还款。"]

theorem us221 : Agrees «US:221»
    ⟨"US:221", "9574681d98852dad5a093e3c4c74b04f13f427bb350759cdeb6913da8707eb29"⟩
    ["In the case of an individual, there shall be allowed as a deduction for the taxable year an amount equal to the interest paid by the taxpayer during the taxable year on any qualified education loan.",
     "Except as provided in paragraph (2), the deduction allowed by subsection (a) for the taxable year shall not exceed $2,500.",
     "The amount which would (but for this paragraph) be allowable as a deduction under this section shall be reduced (but not below zero) by the amount determined under subparagraph (B).",
     "The amount determined under this subparagraph is the amount which bears the same ratio to the amount which would be so taken into account as—",
     "the excess of—",
     "the taxpayer’s modified adjusted gross income for such taxable year, over",
     "$50,000 ($100,000 in the case of a joint return), bears to",
     "$15,000 ($30,000 in the case of a joint return).",
     "The term “modified adjusted gross income” means adjusted gross income determined—",
     "without regard to this section and sections 85(c) 1 1 So in original. Probably should be followed by a comma. 911, 931, and 933, and",
     "after application of sections 86, 135, 137, 219, and 469.",
     "No deduction shall be allowed by this section to an individual for the taxable year if a deduction under section 151 with respect to such individual is allowed to another taxpayer for the taxable year beginning in the calendar year in which such individual’s taxable year begins.",
     "For purposes of this section—",
     "The term “qualified education loan” means any indebtedness incurred by the taxpayer solely to pay qualified higher education expenses—",
     "which are incurred on behalf of the taxpayer, the taxpayer’s spouse, or any dependent of the taxpayer as of the time the indebtedness was incurred,",
     "which are paid or incurred within a reasonable period of time before or after the indebtedness is incurred, and",
     "which are attributable to education furnished during a period during which the recipient was an eligible student.",
     "Such term includes indebtedness used to refinance indebtedness which qualifies as a qualified education loan. The term “qualified education loan” shall not include any indebtedness owed to a person who is related (within the meaning of section 267(b) or 707(b)(1)) to the taxpayer or to any person by reason of a loan under any qualified employer plan (as defined in section 72(p)(4)) or under any contract referred to in section 72(p)(5).",
     "The term “qualified higher education expenses” means the cost of attendance (as defined in section 472 of the Higher Education Act of 1965, 20 U.S.C. 1087 ll , as in effect on the day before the date of the enactment of the Taxpayer Relief Act of 1997) at an eligible educational institution, reduced by the sum of—",
     "the amount excluded from gross income under section 127, 135, 529, or 530 by reason of such expenses, and",
     "the amount of any scholarship, allowance, or payment described in section 25A(g)(2).",
     "For purposes of the preceding sentence, the term “eligible educational institution” has the same meaning given such term by section 25A(f)(2), except that such term shall also include an institution conducting an internship or residency program leading to a degree or certificate awarded by an institution of higher education, a hospital, or a health care facility which offers postgraduate training.",
     "The term “eligible student” has the meaning given such term by section 25A(b)(3).",
     "The term “dependent” has the meaning given such term by section 152 (determined without regard to subsections (b)(1), (b)(2), and (d)(1)(B) thereof).",
     "No deduction shall be allowed under this section for any amount for which a deduction is allowable under any other provision of this chapter, or for which an exclusion is allowable under section 127 to the taxpayer by reason of the payment by the taxpayer’s employer of any indebtedness on a qualified education loan of the taxpayer. The deduction otherwise allowable under subsection (a) (prior to the application of subsection (b)) to the taxpayer for any taxable year shall be reduced (but not below zero) by so much of the distributions treated as a qualified higher education expense under section 529(c)(9) with respect to loans of the taxpayer as would be includible in gross income under section 529(c)(3)(A) for such taxable year but for such treatment.",
     "If the taxpayer is married at the close of the taxable year, the deduction shall be allowed under subsection (a) only if the taxpayer and the taxpayer’s spouse file a joint return for the taxable year.",
     "Marital status shall be determined in accordance with section 7703.",
     "In the case of a taxable year beginning after 2002, the $50,000 and $100,000 amounts in subsection (b)(2) shall each be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2001” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any amount as adjusted under paragraph (1) is not a multiple of $5,000, such amount shall be rounded to the next lowest multiple of $5,000."]
    (fun x y => IndependentLoan.predictInterest x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentLoan.new_rule_agrees x).symm.trans h, fun h => (IndependentLoan.new_rule_agrees x).trans h⟩⟩

theorem us7503 : Agrees StatutoryCases.«US:7503»
    ⟨"US:7503", "b1446a1ab9185b2651e5f69a71b8f184916f148040282ecc41999743b76043a7"⟩
    ["When the last day prescribed under authority of the internal revenue laws for performing any act falls on Saturday, Sunday, or a legal holiday, the performance of such act shall be considered timely if it is performed on the next succeeding day which is not a Saturday, Sunday, or a legal holiday. For purposes of this section, the last day for the performance of any act shall be determined by including any authorized extension of time; the term “legal holiday” means a legal holiday in the District of Columbia; and in the case of any return, statement, or other document required to be filed, or any other act required under authority of the internal revenue laws to be performed, at any office of the Secretary or at any other office of the United States or any agency thereof, located outside the District of Columbia but within an internal revenue district, the term “legal holiday” also means a Statewide legal holiday in the State where such office is located."]
    (fun x y => IndependentDeadlines.predictDeadline x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentDeadlines.deadline_agrees x).symm.trans h, fun h => (IndependentDeadlines.deadline_agrees x).trans h⟩⟩

theorem us7806 : Agrees StatutoryCases.«US:7806»
    ⟨"US:7806", "2991545b7bb2e95290842e4c620ff2738387d8934f90b734e31390ecd747ab52"⟩
    ["The cross references in this title to other portions of the title, or other provisions of law, where the word “see” is used, are made only for convenience, and shall be given no legal effect.",
     "No inference, implication, or presumption of legislative construction shall be drawn or made by reason of the location or grouping of any particular section or provision or portion of this title, nor shall any table of contents, table of cross references, or similar outline, analysis, or descriptive matter relating to the contents of this title be given any legal effect. The preceding sentence also applies to the sidenotes and ancillary tables contained in the various prints of this Act before its enactment into law."]
    (fun x y => IndependentDeadlines.predictWeight x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentDeadlines.construction_agrees x).symm.trans h, fun h => (IndependentDeadlines.construction_agrees x).trans h⟩⟩

theorem us2 : Agrees StatutoryCases.«US:2»
    ⟨"US:2", "500c1cfa45ccef25daf2e1a2fa45836f11a2d53a94e7db6db90a127cf4fd8bc6"⟩
    ["For purposes of section 1, the term “surviving spouse” means a taxpayer—",
     "whose spouse died during either of his two taxable years immediately preceding the taxable year, and",
     "who maintains as his home a household which constitutes for the taxable year the principal place of abode (as a member of such household) of a dependent (i) who (within the meaning of section 152, determined without regard to subsections (b)(1), (b)(2), and (d)(1)(B) thereof) is a son, stepson, daughter, or stepdaughter of the taxpayer, and (ii) with respect to whom the taxpayer is entitled to a deduction for the taxable year under section 151.",
     "For purposes of this paragraph, an individual shall be considered as maintaining a household only if over half of the cost of maintaining the household during the taxable year is furnished by such individual.",
     "Notwithstanding paragraph (1), for purposes of section 1 a taxpayer shall not be considered to be a surviving spouse—",
     "if the taxpayer has remarried at any time before the close of the taxable year, or",
     "unless, for the taxpayer’s taxable year during which his spouse died, a joint return could have been made under the provisions of section 6013 (without regard to subsection (a)(3) thereof).",
     "If an individual was in a missing status (within the meaning of section 6013(f)(3)) as a result of service in a combat zone (as determined for purposes of section 112) and if such individual remains in such status until the date referred to in subparagraph (A) or (B), then, for purposes of paragraph (1)(A), the date on which such individual died shall be treated as the earlier of the date determined under subparagraph (A) or the date determined under subparagraph (B):",
     "the date on which the determination is made under section 556 of title 37 of the United States Code or under section 5566 of title 5 of such Code (whichever is applicable) that such individual died while in such missing status, or",
     "except in the case of the combat zone designated for purposes of the Vietnam conflict, the date which is 2 years after the date designated under section 112 as the date of termination of combatant activities in that zone.",
     "For purposes of this subtitle, an individual shall be considered a head of a household if, and only if, such individual is not married at the close of his taxable year, is not a surviving spouse (as defined in subsection (a)), and either—",
     "maintains as his home a household which constitutes for more than one-half of such taxable year the principal place of abode, as a member of such household, of—",
     "a qualifying child of the individual (as defined in section 152(c), determined without regard to section 152(e)), but not if such child—",
     "is married at the close of the taxpayer’s taxable year, and",
     "is not a dependent of such individual by reason of section 152(b)(2) or 152(b)(3), or both, or",
     "any other person who is a dependent of the taxpayer, if the taxpayer is entitled to a deduction for the taxable year for such person under section 151, or",
     "maintains a household which constitutes for such taxable year the principal place of abode of the father or mother of the taxpayer, if the taxpayer is entitled to a deduction for the taxable year for such father or mother under section 151.",
     "For purposes of this paragraph, an individual shall be considered as maintaining a household only if over half of the cost of maintaining the household during the taxable year is furnished by such individual.",
     "For purposes of this subsection—",
     "an individual who is legally separated from his spouse under a decree of divorce or of separate maintenance shall not be considered as married;",
     "a taxpayer shall be considered as not married at the close of his taxable year if at any time during the taxable year his spouse is a nonresident alien; and",
     "a taxpayer shall be considered as married at the close of his taxable year if his spouse (other than a spouse described in subparagraph (B)) died during the taxable year.",
     "Notwithstanding paragraph (1), for purposes of this subtitle a taxpayer shall not be considered to be a head of a household—",
     "if at any time during the taxable year he is a nonresident alien; or",
     "by reason of an individual who would not be a dependent for the taxable year but for—",
     "subparagraph (H) of section 152(d)(2), or",
     "paragraph (3) of section 152(d).",
     "For purposes of this part, an individual shall be treated as not married at the close of the taxable year if such individual is so treated under the provisions of section 7703(b).",
     "In the case of a nonresident alien individual, the taxes imposed by sections 1 and 55 shall apply only as provided by section 871 or 877.",
     "For definition of taxable income, see section 63."]
    (fun x y => ReviewedFiling.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (ReviewedFiling.proved x).symm.trans h, fun h => (ReviewedFiling.proved x).trans h⟩⟩

theorem us63 : Agrees StatutoryCases.«US:63»
    ⟨"US:63", "0e8828f312f48dfd39eaa46929509655bc1803759ef3b3ad049608e0cc033749"⟩
    ["Except as provided in subsection (b), for purposes of this subtitle, the term “taxable income” means gross income minus the deductions allowed by this chapter (other than the standard deduction).",
     "In the case of an individual who does not elect to itemize his deductions for the taxable year, for purposes of this subtitle, the term “taxable income” means adjusted gross income, minus—",
     "the standard deduction,",
     "the deduction for personal exemptions provided in section 151,",
     "any deduction provided in section 199A,",
     "the deduction provided in section 170(p),",
     "the deduction provided in section 224,",
     "the deduction provided in section 225,",
     "so much of the deduction allowed by section 163(a) as is attributable to the exception under section 163(h)(4)(A), and",
     "so much of the deduction allowed by section 165(a) as is attributable to the qualified net disaster loss (as defined in section 165(h)(6)(B)).",
     "For purposes of this subtitle—",
     "Except as otherwise provided in this subsection, the term “standard deduction” means the sum of—",
     "the basic standard deduction, and",
     "the additional standard deduction.",
     "For purposes of paragraph (1), the basic standard deduction is—",
     "200 percent of the dollar amount in effect under subparagraph (C) for the taxable year in the case of—",
     "a joint return, or",
     "a surviving spouse (as defined in section 2(a)),",
     "$4,400 in the case of a head of household (as defined in section 2(b)), or",
     "$3,000 in any other case.",
     "For purposes of paragraph (1), the additional standard deduction is the sum of each additional amount to which the taxpayer is entitled under subsection (f).",
     "In the case of any taxable year beginning in a calendar year after 1988, each dollar amount contained in paragraph (2)(B), (2)(C), or (5) or subsection (f) shall be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, by substituting for “calendar year 2016” in subparagraph (A)(ii) thereof—",
     "“calendar year 1987” in the case of the dollar amounts contained in paragraph (2)(B), (2)(C), or (5)(A) or subsection (f), and",
     "“calendar year 1997” in the case of the dollar amount contained in paragraph (5)(B).",
     "In the case of an individual with respect to whom a deduction under section 151 is allowable to another taxpayer for a taxable year beginning in the calendar year in which the individual’s taxable year begins, the basic standard deduction applicable to such individual for such individual’s taxable year shall not exceed the greater of—",
     "$500, or",
     "the sum of $250 and such individual’s earned income.",
     "In the case of—",
     "a married individual filing a separate return where either spouse itemizes deductions,",
     "a nonresident alien individual,",
     "an individual making a return under section 443(a)(1) for a period of less than 12 months on account of a change in his annual accounting period, or",
     "an estate or trust, common trust fund, or partnership,",
     "the standard deduction shall be zero.",
     "In the case of a taxable year beginning after December 31, 2017 —",
     "Paragraph (2) shall be applied—",
     "by substituting “$23,625” for “$4,400” in subparagraph (B), and",
     "by substituting “$15,750” for “$3,000” in subparagraph (C).",
     "Paragraph (4) shall not apply to the dollar amounts contained in paragraphs (2)(B) and (2)(C).",
     "In the case of a taxable year beginning after 2025, the $23,625 and $15,750 amounts in subparagraph (A) shall each be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “2024” for “2016” in subparagraph (A)(ii) thereof.",
     "If any increase under this clause is not a multiple of $50, such increase shall be rounded to the next lowest multiple of $50.",
     "For purposes of this subtitle, the term “itemized deductions” means the deductions allowable under this chapter other than—",
     "the deductions allowable in arriving at adjusted gross income, and",
     "any deduction referred to in any paragraph of subsection (b).",
     "Unless an individual makes an election under this subsection for the taxable year, no itemized deduction shall be allowed for the taxable year. For purposes of this subtitle, the determination of whether a deduction is allowable under this chapter shall be made without regard to the preceding sentence.",
     "Any election under this subsection shall be made on the taxpayer’s return, and the Secretary shall prescribe the manner of signifying such election on the return.",
     "Under regulations prescribed by the Secretary, a change of election with respect to itemized deductions for any taxable year may be made after the filing of the return for such year. If the spouse of the taxpayer filed a separate return for any taxable year corresponding to the taxable year of the taxpayer, the change shall not be allowed unless, in accordance with such regulations—",
     "the spouse makes a change of election with respect to itemized deductions, for the taxable year covered in such separate return, consistent with the change of treatment sought by the taxpayer, and",
     "the taxpayer and his spouse consent in writing to the assessment (within such period as may be agreed on with the Secretary) of any deficiency, to the extent attributable to such change of election, even though at the time of the filing of such consent the assessment of such deficiency would otherwise be prevented by the operation of any law or rule of law.",
     "This paragraph shall not apply if the tax liability of the taxpayer’s spouse for the taxable year corresponding to the taxable year of the taxpayer has been compromised under section 7122.",
     "The taxpayer shall be entitled to an additional amount of $600—",
     "for himself if he has attained age 65 before the close of his taxable year, and",
     "for the spouse of the taxpayer if the spouse has attained age 65 before the close of the taxable year and an additional exemption is allowable to the taxpayer for such spouse under section 151(b).",
     "The taxpayer shall be entitled to an additional amount of $600—",
     "for himself if he is blind at the close of the taxable year, and",
     "for the spouse of the taxpayer if the spouse is blind as of the close of the taxable year and an additional exemption is allowable to the taxpayer for such spouse under section 151(b).",
     "For purposes of subparagraph (B), if the spouse dies during the taxable year the determination of whether such spouse is blind shall be made as of the time of such death.",
     "In the case of an individual who is not married and is not a surviving spouse, paragraphs (1) and (2) shall be applied by substituting “$750” for “$600”.",
     "For purposes of this subsection, an individual is blind only if his central visual acuity does not exceed 20/200 in the better eye with correcting lenses, or if his visual acuity is greater than 20/200 but is accompanied by a limitation in the fields of vision such that the widest diameter of the visual field subtends an angle no greater than 20 degrees.",
     "For purposes of this section, marital status shall be determined under section 7703."]
    (fun x y => ReviewedStandard.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (ReviewedStandard.proved x).symm.trans h, fun h => (ReviewedStandard.proved x).trans h⟩⟩

theorem ca17016 : Agrees StatutoryCases.«CA:17016@RTC17016.1955939»
    ⟨"CA:17016@RTC17016.1955939", "a2316c48faf7e26a01f2ef6e4d0f9f3277f161afda43f5e42f1dc8051da40639"⟩
    ["Every individual who spends in the aggregate more than nine months of the taxable year within this State shall be presumed to be a resident. The presumption may be overcome by satisfactory evidence that the individual is in the State for a temporary or transitory purpose."]
    (fun x y => IndependentCaliforniaTerms.predictResident x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCaliforniaTerms.resident_agrees x).symm.trans h, fun h => (IndependentCaliforniaTerms.resident_agrees x).trans h⟩⟩

theorem ca17017 : Agrees StatutoryCases.«CA:17017@RTC17017.1961537»
    ⟨"CA:17017@RTC17017.1961537", "41715998ce45910d6e53644aa8fc0ddf0151a8c57eb63c79394435bbbd70958d"⟩
    ["“United States,” when used in a geographical sense, includes the states, the District of Columbia, and the possessions of the United States."]
    (fun x y => IndependentCaliforniaTerms.predictPlace x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCaliforniaTerms.place_agrees x).symm.trans h, fun h => (IndependentCaliforniaTerms.place_agrees x).trans h⟩⟩

theorem ca17029 : Agrees StatutoryCases.«CA:17029@RTC17029.19911179»
    ⟨"CA:17029@RTC17029.19911179", "6b7fc39961af986bf2b283a6545a0cb7ed672becffaa2f1d6416c962bdd5f1a9"⟩
    ["The repeal of any provision of the Personal Income Tax Law shall not affect any act done or any right accruing or accrued, or any suit or proceeding had or commenced in any civil cause, before such repeal; but all rights and liabilities under such law shall continue, and may be enforced in the same manner, as if such repeal had not been made."]
    (fun x y => IndependentCaliforniaTerms.predictRepeal x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCaliforniaTerms.repeal_agrees x).symm.trans h, fun h => (IndependentCaliforniaTerms.repeal_agrees x).trans h⟩⟩

theorem ca17034 : Agrees StatutoryCases.«CA:17034@RTC17034.19938777.1»
    ⟨"CA:17034@RTC17034.19938777.1", "f91c2f6c6690c3e12afdda7e8816c32b04ed941b24366c9a0f819aff5553a05f"⟩
    ["Unless otherwise specifically provided therein, the provisions of any act:",
     "(a) That affect the imposition or computation of taxes, additions to tax, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
     "(b) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
    (fun x y => IndependentCaliforniaTerms.predictTiming x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCaliforniaTerms.timing_agrees x).symm.trans h, fun h => (IndependentCaliforniaTerms.timing_agrees x).trans h⟩⟩

theorem ca17038 : Agrees StatutoryCases.«CA:17038@RTC17038.198332382.5»
    ⟨"CA:17038@RTC17038.198332382.5", "747dc0d50fb98dde1907e6a8bec2a23c7524fe426e2bbd65720a8a922166aecd"⟩
    ["(a) For purposes of this part, unless expressly otherwise provided, for taxable years beginning before January 1, 1984, references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers (old series).",
     "(b) For taxable years beginning on or after January 1, 1984, references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers as modified for rental equivalence homeownership (new series)."]
    (fun x y => IndependentCaliforniaTerms.predictSeries x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentCaliforniaTerms.series_agrees x).symm.trans h, fun h => (IndependentCaliforniaTerms.series_agrees x).trans h⟩⟩

theorem us3 : Agrees StatutoryCases.«US:3»
    ⟨"US:3", "6bfebfb9b2d6955569e6c604268f7ec776bb66a7e41771ba2996e9e5afda6777"⟩
    ["In lieu of the tax imposed by section 1, there is hereby imposed for each taxable year on the taxable income of every individual—",
     "who does not itemize his deductions for the taxable year, and",
     "whose taxable income for such taxable year does not exceed the ceiling amount,",
     "a tax determined under tables, applicable to such taxable year, which shall be prescribed by the Secretary and which shall be in such form as he determines appropriate. In the table so prescribed, the amounts of the tax shall be computed on the basis of the rates prescribed by section 1.",
     "For purposes of paragraph (1), the term “ceiling amount” means, with respect to any taxpayer, the amount (not less than $20,000) determined by the Secretary for the tax rate category in which such taxpayer falls.",
     "The Secretary may provide that this section shall apply also for any taxable year to individuals who itemize their deductions. Any tables prescribed under the preceding sentence shall be on the basis of taxable income.",
     "This section shall not apply to—",
     "an individual making a return under section 443(a)(1) for a period of less than 12 months on account of a change in annual accounting period, and",
     "an estate or trust.",
     "For purposes of this title, the tax imposed by this section shall be treated as tax imposed by section 1.",
     "Whenever it is necessary to determine the taxable income of an individual to whom this section applies, the taxable income shall be determined under section 63.",
     "For computation of tax by Secretary, see section 6014."]
    (fun x y => IndependentTables.Federal.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentTables.Federal.table_result x).symm.trans h, fun h => (IndependentTables.Federal.table_result x).trans h⟩⟩

theorem ca17048 : Agrees StatutoryCases.«CA:17048@RTC17048.198811701»
    ⟨"CA:17048@RTC17048.198811701", "002b953d18230066ac271b3b9ff23e18fce92870568a849213cc85357f086fe2"⟩
    ["(a) In lieu of the tax imposed under Section 17041, individuals with taxable income of such amounts as prescribed by the Franchise Tax Board, shall compute their taxes under tax tables prescribed by the Franchise Tax Board. The tax tables shall reflect the tax imposed under Section 17041 in income progressions of not less than one hundred dollars ($100), giving effect to the marital or other status of the individual. For purposes of this part, the tax imposed by this section shall be treated as tax imposed by Section 17041.",
     "(b) Subdivision (a) shall not apply to any of the following:",
     "(1) An individual to whom subdivision (b) of Section 17504 (relating to the tax on lump-sum distributions) applies for the taxable year.",
     "(2) An individual making a return under Section 443(a)(1) of the Internal Revenue Code for a period of less than 12 months on account of a change in annual accounting period.",
     "(3) An estate or trust."]
    (fun x y => IndependentTables.State.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentTables.State.table_result x).symm.trans h, fun h => (IndependentTables.State.table_result x).trans h⟩⟩

theorem ca17043 : Agrees StatutoryCases.«CA:17043@RTC17043.200412»
    ⟨"CA:17043@RTC17043.200412", "809c5cdd22c29fa50a74cdedaec95f1ffafb8abd4ec5ce1c573f3dbe44c330ac"⟩
    ["(a) For each taxable year beginning on or after January 1, 2005, in addition to any other taxes imposed by this part, an additional tax shall be imposed at the rate of 1 percent on that portion of a taxpayer’s taxable income in excess of one million dollars ($1,000,000).",
     "(b) For purposes of applying Part 10.2 (commencing with Section 18401) of Division 2, the tax imposed under this section shall be treated as if imposed under Section 17041.",
     "(c) The following shall not apply to the tax imposed by this section:",
     "(1) The provisions of Section 17039, relating to the allowance of credits.",
     "(2) The provisions of Section 17041, relating to filing status and recomputation of the income tax brackets.",
     "(3) The provisions of Section 17045, relating to joint returns."]
    (fun x y => IndependentTables.Health.predict x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentTables.Health.additional_result x).symm.trans h, fun h => (IndependentTables.Health.additional_result x).trans h⟩⟩

theorem us110 : Agrees StatutoryCases.«US:110»
    ⟨"US:110", "e0ab8a2860a07f8572119389da075230643d9b2b0e8a078d8e26fe0640dcfb5e"⟩
    ["Gross income of a lessee does not include any amount received in cash (or treated as a rent reduction) by a lessee from a lessor—",
     "under a short-term lease of retail space, and",
     "for the purpose of such lessee’s constructing or improving qualified long-term real property for use in such lessee’s trade or business at such retail space,",
     "but only to the extent that such amount does not exceed the amount expended by the lessee for such construction or improvement.",
     "Qualified long-term real property constructed or improved in connection with any amount excluded from a lessee’s income by reason of subsection (a) shall be treated as nonresidential real property of the lessor (including for purposes of section 168(i)(8)(B)).",
     "For purposes of this section—",
     "The term “qualified long-term real property” means nonresidential real property which is part of, or otherwise present at, the retail space referred to in subsection (a) and which reverts to the lessor at the termination of the lease.",
     "The term “short-term lease” means a lease (or other agreement for occupancy or use) of retail space for 15 years or less (as determined under the rules of section 168(i)(3)).",
     "The term “retail space” means real property leased, occupied, or otherwise used by a lessee in its trade or business of selling tangible personal property or services to the general public.",
     "Under regulations, the lessee and lessor described in subsection (a) shall, at such times and in such manner as may be provided in such regulations, furnish to the Secretary—",
     "information concerning the amounts received (or treated as a rent reduction) and expended as described in subsection (a), and",
     "any other information which the Secretary deems necessary to carry out the provisions of this section."]
    (fun x y => IndependentWorkplace.predictLease x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentWorkplace.lease_result x).symm.trans h, fun h => (IndependentWorkplace.lease_result x).trans h⟩⟩

theorem us119 : Agrees StatutoryCases.«US:119»
    ⟨"US:119", "48c7b84b89d7dfaf235de005e49fec400daae641f1c26675ceb34d421866463b"⟩
    ["There shall be excluded from gross income of an employee the value of any meals or lodging furnished to him, his spouse, or any of his dependents by or on behalf of his employer for the convenience of the employer, but only if—",
     "in the case of meals, the meals are furnished on the business premises of the employer, or",
     "in the case of lodging, the employee is required to accept such lodging on the business premises of his employer as a condition of his employment.",
     "For purposes of subsection (a)—",
     "In determining whether meals or lodging are furnished for the convenience of the employer, the provisions of an employment contract or of a State statute fixing terms of employment shall not be determinative of whether the meals or lodging are intended as compensation.",
     "In determining whether meals are furnished for the convenience of the employer, the fact that a charge is made for such meals, and the fact that the employee may accept or decline such meals, shall not be taken into account.",
     "If—",
     "an employee is required to pay on a periodic basis a fixed charge for his meals, and",
     "such meals are furnished by the employer for the convenience of the employer,",
     "there shall be excluded from the employee’s gross income an amount equal to such fixed charge.",
     "Subparagraph (A) shall apply—",
     "whether the employee pays the fixed charge out of his stated compensation or out of his own funds, and",
     "only if the employee is required to make the payment whether he accepts or declines the meals.",
     "All meals furnished on the business premises of an employer to such employer’s employees shall be treated as furnished for the convenience of the employer if, without regard to this paragraph, more than half of the employees to whom such meals are furnished on such premises are furnished such meals for the convenience of the employer.",
     "In the case of an individual who is furnished lodging in a camp located in a foreign country by or on behalf of his employer, such camp shall be considered to be part of the business premises of the employer.",
     "For purposes of this section, a camp constitutes lodging which is—",
     "provided by or on behalf of the employer for the convenience of the employer because the place at which such individual renders services is in a remote area where satisfactory housing is not available on the open market,",
     "located, as near as practicable, in the vicinity of the place at which such individual renders services, and",
     "furnished in a common area (or enclave) which is not available to the public and which normally accommodates 10 or more employees.",
     "In the case of an employee of an educational institution, gross income shall not include the value of qualified campus lodging furnished to such employee during the taxable year.",
     "Paragraph (1) shall not apply to the extent of the excess of—",
     "the lesser of—",
     "5 percent of the appraised value of the qualified campus lodging, or",
     "the average of the rentals paid by individuals (other than employees or students of the educational institution) during such calendar year for lodging provided by the educational institution which is comparable to the qualified campus lodging provided to the employee, over",
     "the rent paid by the employee for the qualified campus lodging during such calendar year.",
     "The appraised value under subparagraph (A)(i) shall be determined as of the close of the calendar year in which the taxable year begins, or, in the case of a rental period not greater than 1 year, at any time during the calendar year in which such period begins.",
     "For purposes of this subsection, the term “qualified campus lodging” means lodging to which subsection (a) does not apply and which is—",
     "located on, or in the proximity of, a campus of the educational institution, and",
     "furnished to the employee, his spouse, and any of his dependents by or on behalf of such institution for use as a residence.",
     "For purposes of this subsection—",
     "The term “educational institution” means—",
     "an institution described in section 170(b)(1)(A)(ii) (or an entity organized under State law and composed of public institutions so described), or",
     "an academic health center.",
     "For purposes of subparagraph (A), the term “academic health center” means an entity—",
     "which is described in section 170(b)(1)(A)(iii),",
     "which receives (during the calendar year in which the taxable year of the taxpayer begins) payments under subsection (d)(5)(B) or (h) of section 1886 of the Social Security Act (relating to graduate medical education), and",
     "which has as one of its principal purposes or functions the providing and teaching of basic and clinical medical science and research with the entity’s own faculty."]
    (fun x y => IndependentWorkplace.predictBenefit x = y) :=
  ⟨rfl, rfl, fun x _ =>
    ⟨fun h => (IndependentWorkplace.benefit_result x).symm.trans h, fun h => (IndependentWorkplace.benefit_result x).trans h⟩⟩

private def us1211Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "**2025 年的限额。** 在同一纳税人、同一税年，先确定会进入资本损益合计的出售或交换。以非负金额 `G`、`L` 表示其收益和可进入限额计算的损失，包含依法转入本年的损益。公司适用 (a)。其余纳税人适用 (b)，包括适用此项规则的遗产、信托。已婚个人分别申报每人 $1,500，其余非公司纳税人每份申报 $3,000，夫妻合报两人合用 $3,000。夫妻身份、实体类型及应由实体还是所有人申报，需依相应身份及穿透规则确定。[§1211(a)、(b)(1)–(2) 与施行注](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partII-sec1211.htm) · [2025 Schedule D (1040) 第 16、21 行](https://www.irs.gov/pub/irs-prior/f1040sd--2025.pdf#page=2) · [Schedule D (1041)](https://www.irs.gov/pub/irs-prior/f1041sd--2025.pdf) · [Schedule D (1120) 第 16–18 行](https://www.irs.gov/pub/irs-prior/f1120sd--2025.pdf)\n\n**可独立复算的定义。** 令 `P(t) = max(t,0)`。先抵销资本收益 `min(G,L)`。若公司，额外抵普通收入的部分 `D=0`。若其他纳税人，额外抵扣额 `D = min(P(L−G),C)`，其中 `C` 为以上适用限额。故可列资本损失总额 `A = min(G,L) + D`，进所得的净额为 `G−A`。若 `G=$1,200`、`L=$4,900`，公司、已婚分报个人、其他非公司纳税人，允许的总损失分别为 $1,200、$2,700、$4,200。三者对所得的净影响分别为零、−$1,500、−$3,000。`L=G` 时额外抵扣为零。恰超出 $1,500 或 $3,000 及超过限额 $1 都应单独检查。\n\n**适用边界。** §165(f) 将资本资产出售或交换的损失交由 §§1211、1212 处理。私人自用财产损失、洗售、关系人交易、普通损益和递延项目须先处理。银行部分债务工具依 §582(c) 当作普通项目。最高法院在 *Arkansas Best* 判定，仅因商业目的持有银行股票不足以排除资本资产身份。在 *Hammel*，法院将强制止赎出售纳入旧法的资本损失限制，交易性质不能只按是否自愿判断。[§165(c)、(f)、(g)](https://uscode.house.gov/us/usc/t26/s165/) · [§582(c)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapH-partI-sec582.htm) · [*Arkansas Best*, 485 U.S. 212, 215–223](https://www.govinfo.gov/content/pkg/USREPORTS-485/pdf/USREPORTS-485-212.pdf) · [*Hammel*, 311 U.S. 504, 510–512](https://www.govinfo.gov/content/pkg/USREPORTS-311/pdf/USREPORTS-311-504.pdf)\n\n**有两个易错的口径。** PL 99-514 §301(b)(10)、(c) 自 1987 税年整体重写 (b)。2025 版 26 CFR §1.1211-1(b)(2) 仍载旧的应税所得和长期净亏折半限制。现行法和 2025 年报表对普通单身者仅有长期损失 $2,000、所得充足的情形均准抵 $2,000，机械沿用旧折半式只得 $1,000。另一方面，跨年余额须另按 §1212 判断，个人还有调整后应税所得及短长期顺序等条件，公司有结转、回抵和特别主体规则。不能一律将 `L−A` 作为下一税年的余额。[旧规章残文](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1211-1.html) · [§1212](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partII-sec1212.htm) · [IRS 2025 资本损失结转工作表](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=102)"
  comparison := "核对 (a) 的公司限额和 (b) 的两档其他纳税人限额。结论是允许抵扣的损失总额和其中冲抵其余应税收入的部分。§1212 的结转余额另算。\n\n对照 CraneQ 后，补入 Form 8949 有符号的成交收入栏。卖出期权收 $100、花 $110 平仓的例子，券商填收入 −$10、税基 $0，合格签出方的短期亏损为 $10。先核对有符号栏位和持有期，再按本条的年度规则汇总。[26 CFR §1.6045-1(m)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/pdf/CFR-2025-title26-vol15-sec1-6045-1.pdf#page=65) · [§1234(b)](https://uscode.house.gov/us/usc/t26/s1234/) · [8949 说明](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf#page=6)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us1211",
         "TaxLaw.IndependentCapital.allowed1211",
         "TaxLaw.IndependentCapital.all_books",
         "TaxLaw.IndependentCapital.long_loss_after_1986",
         "TaxLaw.Signed8949.columns_balance",
         "TaxLaw.Signed8949.annual_agrees",
         "TaxLaw.Signed8949.only_legacy_entries",
         "TaxLaw.Signed8949.nonnegative_matches",
         "TaxLaw.Signed8949.broker_example",
         "TaxLaw.Signed8949.writer_checks"]

private def us1222Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "**范围和时间。** Subtitle A 的 11 项资本损益定义在 2025 年均适用。最后修法 PL 113-295 §221(a)(79) 删除历史期货过渡文字。PL 111-325 §101(b)(2) 将 (10) 公司排除范围收窄到 §1212(a)(1)。1984 年的临时半年门槛限特定取得期间，2025 年普通出售适用一年界点。[§1222 全文和编纂注](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partIII-sec1222.htm)\n\n**第 (1)–(4) 项。** 先定资本资产和出售或交换，再就纳入总收入的收益、纳入应税所得计算的损失，按确认范围分类。法定持有期恰好一年或更短的是短期，超过一年才是长期。本年因 §1211 限额暂不能用于抵扣的资本损失仍参与分类。通常从取得日次日起算，含处置日。交易所证券取成交日期。例如 2024 年 2 月 27 日买入的普通股票，2025 年 2 月 27 日卖出，虽隔 366 天仍为短期。2 月 28 日卖出才转长期。[26 CFR §1.1222-1(a)–(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1222-1.html) · [IRS 2025 年持有期规则](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=81)\n\n**输入前须处理的特别规则。** §1223 有接续持有期及继承规则。符合 §1014 定基等要件、死亡起一年内处置的继承资产，按 §1223(9) 视为已持有超过一年。§1256(a)(3) 的项目若适用 40% 短期、60% 长期规则，要先拆分。§1061 对适用合伙权益另有三年重分类计算。§1212 的跨期金额按转入年度的法定性质并入相应组。归类也受交易实质约束，例如最高法院在 *Arkansas Best* 判商业目的本身不足以使银行股票脱离资本资产范围。[§1223](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partIII-sec1223.htm) · [§1256](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partIV-sec1256.htm) · [§1061](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapO-partIV-sec1061.htm) · [*Arkansas Best*, 485 U.S. 212](https://www.govinfo.gov/content/pkg/USREPORTS-485/pdf/USREPORTS-485-212.pdf)\n\n**第 (5)–(11) 项的独立公式。** 取全年的短、长期收益 `Gs, Gl` 和损失 `Ls, Ll`，金额均非负。记 `S = Gs − Ls`、`T = Gl − Ll`、`P(z) = max(z,0)`、`A = 按 §1211 可列的资本损失总额`。仅公司令 `B` 为已并入损失、来自 §1212(a)(1) 的短期损失。其余人令 `B=0`。\n\n|款项|应出值|\n|---|---|\n|(5)、(6)|短期净收益 `P(S)`、短期净损失 `P(−S)`|\n|(7)、(8)|长期净收益 `P(T)`、长期净损失 `P(−T)`|\n|(9)|capital gain net income = `P(S+T)`|\n|(10)|net capital loss = `P(Ls+Ll−B−A)`|\n|(11)|net capital gain = `P(P(T)−P(−S))`|\n\n(10) 的公司排除只影响这项计算。§1212(a)(3) 的受监管投资公司规则另保留短、长期性质，须辨明余额来自 (1) 还是 (3)。(11) 另受 §1(h) 等特定用途的调整。[§1212(a)、(b)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partII-sec1212.htm) · [IRS 2025 Schedule D 第 7、15、16 行](https://www.irs.gov/pub/irs-prior/f1040sd--2025.pdf)\n\n**区分结果的例子。** 短期赚 $4,000，长期赚 $1,000，(9) 为 $5,000，(11) 为 $1,000。短期亏 $4,000，长期赚 $5,000，二者均 $1,000。普通 C 公司本年赚 $200，亏 $100，另有 $500 的 §1212(a)(1) 短期转入损失，(10) 本年新净损失为零，旧年度尚未用尽的数额仍归旧年度。若同样的 $500 为适用 §1212(a)(3) 的损失，(10) 可为 $400。个人只有亏损 $4,000 时，该项通常为 $1,000，已婚个人分报为 $2,500。实际转入下一年的金额还需 §1212 的收入及主体判断。"
  comparison := "逐笔分类后对照全部 11 个定义。恰满周年的普通交易属短期。公司移除 §1212(a)(1) 转入项仅限于第 (10) 项，依 §1212(a)(3) 定性的投资公司转入项另行入账。\n\n对照 CraneQ 后，补入 Form 8949 有符号的成交收入栏。卖出期权收 $100、花 $110 平仓的例子，券商填收入 −$10、税基 $0，合格签出方的短期亏损为 $10。先核对有符号栏位和持有期，再按本条的年度规则汇总。[26 CFR §1.6045-1(m)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol15/pdf/CFR-2025-title26-vol15-sec1-6045-1.pdf#page=65) · [§1234(b)](https://uscode.house.gov/us/usc/t26/s1234/) · [8949 说明](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf#page=6)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us1222",
         "TaxLaw.IndependentCapital.transaction1222",
         "TaxLaw.IndependentCapital.gross1222",
         "TaxLaw.IndependentCapital.amounts1222",
         "TaxLaw.IndependentCapital.all_books",
         "TaxLaw.IndependentCapital.only_paragraph_a1_is_removed",
         "TaxLaw.IndependentCapital.calendar_anniversary",
         "TaxLaw.Signed8949.columns_balance",
         "TaxLaw.Signed8949.annual_agrees",
         "TaxLaw.Signed8949.only_legacy_entries",
         "TaxLaw.Signed8949.nonnegative_matches",
         "TaxLaw.Signed8949.broker_example",
         "TaxLaw.Signed8949.writer_checks"]

private def ca5704Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1971 年第 1759 章新增。Owner 包括赛马的所有人或其代理人。其他人如对该马主张权利、占有或控制，在县估税官要求时须提供所有人或其代理人的姓名和地址。仅负责寄养而无代理权的人也可能须答复，尚无请求时第二句的答复义务未触发。申报表对代理签署另有授权要求，寄养报告也另有办理办法。[§5704](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5704.) · [BOE-571-J 及 J1](https://boe.ca.gov/meetings/pdf/2024/202405-PT-Forms.pdf#page=61)"
  comparison := "两句均覆盖。先确定赛马和人的关系。所有人或其代理人优先归入相应身份。其他主张权利、占有或控制的人，收到估税官要求才须报马主或代理人的姓名和地址。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5704",
         "TaxLaw.WholeRacing.request_to_third_party"]

private def ca5706Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1972 年第 665 章废止后重订。当前日历年是所征税归属年的 1 月 1 日至 12 月 31 日，首尾均包括。即使 2026 年才追征 2025 年税，当前年仍是 2025。§5761 的 00:01 决定课税事实，§5766 的追征期间也另行计算。[§5706](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5706.) · [§5766](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5766.)"
  comparison := "2025 年全年，含首末日。无需个案输入。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5706",
         "TaxLaw.WholeRacing.entire_calendar_year"]

private def ca5707Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1972 年第 665 章废止后重订。上一日历年紧接所征年度之前。2025 年税对应完整的 2024 年，包括 2 月 29 日。§5710 的种公马资格观察前两个日历年，即 2023、2024 年。§5720.5 的配种费定档只看 2024 年，2023 年更高的收费不会进入该档。[§5707](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5707.) · [BOE-571-J 定义及分类](https://boe.ca.gov/meetings/pdf/2024/202405-PT-Forms.pdf#page=62)"
  comparison := "2024 年全年，含闰日。无需个案输入。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5707",
         "TaxLaw.WholeRacing.entire_calendar_year"]

private def ca5719Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1971 年第 1759 章新增。幼驹存活满 3 天即为 live foal。§5716.5 一般按当年出生定义幼驹，但 §§5711–5712 对母马明确考察上一年生产，适用 §5702 的语境规则。2024 年所产幼驹活满 3 天可计，2 天不计。假定母马 12 岁以内、无其他适用档，§5722 的一般产驹档为 40 美元，未产活驹档为 20 美元。幼驹本身的 §5741 当年免税没有 3 天存活条件。[§5719](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5719.) · [BOE-571-J 母马分类与税额](https://boe.ca.gov/meetings/pdf/2024/202405-PT-Forms.pdf#page=62)"
  comparison := "对已确认的幼驹，以实际存活的完整天数判定。母马上一年度所产幼驹存活 2 天和 3 天的合成税额为 20 和 40 美元。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5719",
         "TaxLaw.WholeRacing.surviving_foal",
         "TaxLaw.WholeRacing.foal_and_comparable_fees"]

private def ca5720Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1971 年第 1759 章新增。Stud fee 是种公马主人为该马与繁育母马配种而要求支付的金额。§5710 的公马资格另须前两个日历年为繁育赛马与至少三匹不同母马配种。§5720.5 用上一年单次最高费定档。按规则 1047，上一年只配自家母马的，取公开市场上可比种公马主人的最高收费。兼属繁育马和活跃赛马时取税额高者。合格公马不超过 12 岁，仅配自家母马且可比最高费 7,500 美元，§5722 的公马档为 750 美元。[§5720](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5720.) · [规则 1047](https://www.boe.ca.gov/proptaxes/pdf/rules/Rule1047.pdf) · [税额表](https://boe.ca.gov/meetings/pdf/2024/202405-PT-Forms.pdf#page=63)"
  comparison := "简式输入核对收费主体和配种用途，输出所需支付金额。计费单位为美分。§5720.5 和规则 1047(b) 的自用可比最高费另由定档入口处理。有最高可比价 7,500 美元的例子计税 750，缺报价返回待核。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5720",
         "TaxLaw.WholeRacing.charge_is_stud_fee",
         "TaxLaw.WholeRacing.foal_and_comparable_fees"]

private def ca5720_6Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1972 年第 665 章新增。按 2025 年 1 月 1 日确定住所。取主人本场或马在比赛及赛训之外通常驻养的其他地点。没有这种地点时，取主人当日的住所，即使住处没有马厩。甲县常驻、元旦在乙县临时赛训，住所仍为甲县。惯常驻养地在州外时，§§5705、5721 的州内住所条件不成立。能否确定惯常驻养地须核居停事实，税表另提示临时配种地点。[§5720.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5720.6.) · [BOE 手册 504](https://boe.ca.gov/proptaxes/pdf/ah504.pdf#page=58) · [BOE-571-J 栏 G](https://boe.ca.gov/meetings/pdf/2024/202405-PT-Forms.pdf#page=63)"
  comparison := "原简式输入准确到县或州外。新增规则保留所选地点的完整地址或地块标识，区分常驻地不明与确认没有常驻地。能确定具体地点时，两种结果投影一致。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5720_6",
         "TaxLaw.WholeRacing.statutory_home",
         "TaxLaw.WholeRacing.location_agrees",
         "TaxLaw.WholeRacing.county_projection"]

private def ca5761Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1972 年第 665 章修订。本部已征的税以所属年度元旦 00:01 确定，当即到期，应付给赛马住所县的征税官。2025 年 1 月 2 日出售或迁往他县，不重定元旦的税额和收款县。§§5762、5782 另规定 2 月 15 日 17 时的逾期、申报界线。2025 年该日为周六，2 月 17 日又是州假日，按 BOE 日历的一般顺延说明，若县办公室正常开放，下一营业日是 2 月 18 日。顺延办理期限不改变元旦的课税时点。[§5761](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5761.) · [BOE 税务日历及注 1](https://www.boe.ca.gov/proptaxes/calendar.htm) · [州假日规则](https://www.boe.ca.gov/meetings/pdf/2021/011421-m1a1-legal-analysis.pdf#page=7)"
  comparison := "已征年度税的课税时点、即刻到期和收款机关均覆盖。原简式输入须先确认实际征税。新增规则先按元旦所有权、活动、免税和住所判定。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5761",
         "TaxLaw.WholeRacing.assessed_collector",
         "TaxLaw.WholeRacing.annual_levy_iff",
         "TaxLaw.WholeRacing.annual_due_agrees"]

private def ca5768Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1972 年第 665 章修订。应税种类赛马的所有人受两项义务约束。估税官提出要求时，应在加州主要营业场所、主要所在地、主要地址，或双方同意的任何地点，备妥真实营业记录副本供查。内容须与有关课税期间在州内各县的马匹数量、种类及逐县停留天数相关。所有人还须自记录涉及的各项税到期日起保留 5 年。未收到调阅请求，保存义务仍成立。同批记录若涉及两个税年，较早税年的期限届满仍须满足较晚税年的要求。§5765 的稽查权限和规则 1045(e) 县方留存申报表的义务另行适用。[§5768](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5768.) · [州主计长手册 §2565](https://www.sco.ca.gov/Files-ARD-Tax-Info/Tax-Collector-Ref-Man/ctcrm_chapter2.pdf#page=66) · [规则 1045](https://boe.ca.gov/proptaxes/pdf/rules/Rule1045.pdf#page=2)"
  comparison := "有条件覆盖。对已知关联 2025 年税款的营业记录，核实请求、真实副本、法定场所或双方约定地、逐县数量、种类和天数，以及五年周年日。跨期及无法从 2025 年税款判定应税种类的情况仍需审查。\n\n1972 年第 665 章文字延续至 2025 年。持有属于本部课税类型赛马的所有人及 §5704 所列代理人，须在估税官要求时，于其在加州的主要营业地、主要所在地、主要地址或双方同意的地点备妥营业记录真实副本。范围及于各相关课税期间的逐县马匹数量、类型和停留天数。**保管义务独立于调阅要求**，从记录涉及的各笔税到期日起算五年。若同一记录也涉及其他年度，须覆盖每一段保管期间。只涉及 2025 年 1 月 1 日到期税款的，第五周年是 2030 年 1 月 1 日。[§5768](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5768.) · [§5761](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5761.) · [§5704](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5704.)\n\n州总检察长第 86-107 号意见把五年保管和应请求提供材料分别列出。其脚注 13 引文末写 §5708，同段前后均指向 §5768。该意见处理种马资格，未裁定年中购入者、年初在州外者虽本年没有到期税款但所持赛马类型可能应税时应如何答复调阅。州审计规则和收税手册也未解决这一点。程序应保留补核，核对马匹类型、受查期间、相关税款实际到期日和请求范围。[州总检察长意见第 12 页](https://oag.ca.gov/system/files/opinions/pdfs/86-107_0.pdf#page=12) · [BOE Rule 1045](https://boe.ca.gov/proptaxes/pdf/rules/Rule1045.pdf#page=2) · [州收税手册](https://www.sco.ca.gov/Files-ARD-Tax-Info/Tax-Collector-Ref-Man/ctcrm_chapter2.pdf#page=66)\n\n**可判定的情形。** 先确认这些记录属于同一马主或 §5704 的代理人，且涉及哪些普通年度税。§5721 自 1973 年逐公历年征税。§5761 规定每年 1 月 1 日 00:01 核定并立即到期。§5768 的五年从每一笔相关税款到期日起算，保管要求与估税官有无调阅请求分开。§§5762、5782 的逾期及申报日期和规则 1045(e)(3) 的县方留存申报表期限另算。[§5768](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5768.) · [§5721](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5721.) · [§5761](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5761.) · [Rule 1045 第 2 页](https://boe.ca.gov/proptaxes/pdf/rules/Rule1045.pdf#page=2)\n\nBOE 2025/001 所列 571-J 为第 07 版（2024 年 5 月），表头同时列示 1 月 1 日 00:01 的所有权与到期日。第 2 页 A 栏依平日所归牧场或饲养地点判定法定所在地，没有这种地点时用马主住所。仅知当天在州外参赛并不能判定法定所在地在州外。对已核实的往年税款，即使本年法定所在地在州外，原有的记录义务仍需单独计算。[BOE 2025/001 第 7 页](https://boe.ca.gov/proptaxes/pdf/lta25001.pdf#page=7) · [BOE-571-J 第 07 版表样及说明，第 61–62 页](https://www.boe.ca.gov/meetings/pdf/2024/202405-pt-forms.pdf#page=61) · [§5720.6](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5720.6.)\n\n**复算。** 一套记录同时涉及 2023、2024、2025 三笔普通税，五周年分别为 2028、2029、2030 年 1 月 1 日，最晚为 2030 年 1 月 1 日。即使未收调阅要求，仍有保存义务。若只核实 2024 年一笔而 2025 年应税类型未决，先列 2029 年 1 月 1 日及已知调阅义务，整体期限仍待核。需要提供真实副本时，交给估税官的记录应涵盖有关期间各县的数量、类型与停留天数，在加州法定主要地点或双方同意的地点备查。\n\n**保留范围。** 州主计长手册 §2565 简写为受此税规制的马匹，成文法表述涉及应税的**类型**。州总检察长第 86-107 号意见第 12 页列出保存和调阅两项义务，未对年中购入、仅在州内暂驻、本年未实际计税等情形一概作出排除判断。旧年关联、调阅范围、当年完整马匹清册和实际适用的特殊到期日仍须核对。§5764 紧急核定、§5766 追核以及其他法定保留要求另查，周年日本身不能证明可以销毁。[州主计长手册 §§2563.4–2565](https://www.sco.ca.gov/Files-ARD-Tax-Info/Tax-Collector-Ref-Man/ctcrm_chapter2.pdf#page=66) · [总检察长意见脚注 13](https://oag.ca.gov/system/files/opinions/pdfs/86-107_0.pdf#page=12)"
  outstanding := ["历年普通税的期限可分别计算。应税类型、法定所在地、未实际计税的马和特殊到期日仍须另核，周年日不能授权销毁资料。"]
  lemmas := ["TaxLaw.ReviewedTexts.ca5768",
         "TaxLaw.WholeRacing.copies_and_retention",
         "TaxLaw.WholeRacing.has_levy_iff",
         "TaxLaw.WholeRacing.owners_records_agree",
         "TaxLaw.CaliforniaRecordPeriods.records_agree",
         "TaxLaw.CaliforniaRecordPeriods.covers_each_year",
         "TaxLaw.CaliforniaRecordPeriods.confirmed_periods",
         "TaxLaw.CaliforniaRecordPeriods.several_ordinary_levies",
         "TaxLaw.CaliforniaRecordPeriods.out_of_state_does_not_erase_prior_duties"]

private def ca5781Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1971 年第 1759 章新增。州平税局须为实现本部宗旨制定必要且合理的规章、制备必要的表格。合理性及必要性涉及具体措施。规则 1045(a) 允许县估税官在州定表格加入联系方式，但禁止自行增加问题。§5781 本身没有对马主另设税率或罚款。[§5781](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5781.) · [规则 1045](https://boe.ca.gov/proptaxes/pdf/rules/Rule1045.pdf)"
  comparison := "对州平税局的三项职责完整。实际某项规章合理与否、某项措施是否必要，须另读具体文件和事实。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5781",
         "TaxLaw.WholeRacing.each_board_duty"]

private def ca5783Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。本部依 §5702 解释，同一语境另有所指的另核。"
  reading := "1983 年第 1281 章 §35 修订，1983-09-30 生效。报告显示已缴的本部税款中有归属他县部分时，收报县审计官须将该部分及报告副本转给归属县，供其审计官依 §5790 分配。仅有寄养报告或尚未缴税，不产生对应的款项移转。§5790 原编号为 §5801，自 1980-07-01 改号施行。其分配范围含税、利息和罚款，应尽快办理。住所同时在市和学区内，市、学区、县各得三分之一。市外有学区的，学区合计与县各半。小学与高中学区重叠时，学区份额只归这两者，均分。具体公平分配办法由县审计官制定。例如 150 美元转入市内且两学区重叠的地点，市和县各 50，两学区各 25 美元。[§5783](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5783.) · [§5790](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5790.) · [主计长手册 §§2568–2569](https://www.sco.ca.gov/Files-ARD-Tax-Info/Tax-Collector-Ref-Man/ctcrm_chapter2.pdf#page=67)"
  comparison := "对已提交报告中每笔已缴税款的转县义务完整。须用一致县名、正确归属县和实际已缴数。零已缴额或归本县均不转。跨县时同时移交副本，由收款县按 §5790 分配。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca5783",
         "TaxLaw.WholeRacing.remit_tax_with_copy",
         "TaxLaw.WholeRacing.transferred_tax_two_districts"]

private def ca41004Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "本部的 Department 指 California Department of Tax and Fee Administration（CDTFA）。在 §41002 的通常语境下，机关名称固定。2019 年第 54 章 SB 96 废旧重订，2019 年 7 月 1 日生效。18 CCR §2436(a)(8) 同义。例如，服务供应商或卖方对本部的免征主张有疑问时，供应商、卖方或服务用户可以附上事实和依据请求裁定，由 CDTFA 自收到请求起 30 日内作出裁定。§41030 将年度费额的确定另交州应急服务办公室（Cal OES）。[§41004](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41004.html) · [§41049](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-ch3-all.html) · [§41030](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41030.html) · [§2436(a)(8)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html)"
  comparison := "`department` 检验候选机关是否为 CDTFA，可核定。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41004"]

private def ca41005Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "某地属于本部所说的州内，当且仅当它在加州外部疆界以内。界内由美国联邦所有或已割让予美国的领土一并计算。判断须先查明地点与州界的关系。联邦权属本身无法把州界以外的土地变成加州境内。1976 年第 443 章订立本部以来，CDTFA 未列本条后续修正。18 CCR §2436(a)(10) 重申此定义。[§41005](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41005.html) · [§2436(a)(10)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html)\n\n境内联邦土地上私人用户和联邦机关的地理结论相同。联邦机关用线的免税另依用户身份和法律上的纳税义务判断。联邦最高法院在 *United States v. New Mexico*, 455 U.S. 720, 734–735（1982）讨论州税豁免，强调税负在法律上须直接落到美国或为本项活动与美国密不可分的机构，单由联邦承担费用不足以使独立承包商免税。18 CCR §2438(d)(1)–(2) 具体列出联邦政府、未注册为法人的联邦机关或机构，以及具备法定全资关系的联邦法人机关或机构。[判决原文](https://www.govinfo.gov/content/pkg/USREPORTS-455/pdf/USREPORTS-455-720.pdf#page=15) · [§2438(d)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2438.html)"
  comparison := "`territory` 只看是否在州界内，联邦所有和割让均不影响地理判断，可核定。版本标识含 1974，立法年依据州议会沿革表记为 1976。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41005"]

private def ca41006Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "加州本身属于 public agency。另有六类组织可以符合该定义，即市、县、市县合一的地方政府、市政法人、公共区或公共机构。对后六类，地域与职能条件须同时成立。组织须全部或部分位于加州，并且实际提供或有权提供消防、警务、救护车、医疗或其他紧急服务中的至少一种。部分在州内的公共区只有法定救护职权、尚未实际出勤，也可满足职能条件。仅能证明组织是公共区时仍需核实其所在地和职能。[§41006](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41006.html)\n\nCDTFA 沿革未列本条后续修改。§41003 在 person 中排除公共机构、非营利医院和非营利教育组织。它们分别有自己的身份依据。该排除传至 §§41007、41007.5、41009 的主体判定。新规章重述公共机构的定义，并明确供应给这些机构的接入线路免征两项附加费。[§§41003、41007、41007.5、41009](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-ch1-all.html) · [§§2436(a)(15)、(18)、2438(f)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-ch5-6-all.html)"
  comparison := "`agency` 覆盖加州本身和六类地方组织。地点和已提供或获授权的紧急服务分别为事实。每种服务提供一个例证即可，`none` 表示已确认没有该类服务，可核定。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41006"]

private def ca41007_2Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "2019 年第 54 章 SB 96 增订，2022 年第 747 章 AB 988 扩展至 988。2023 年第 511 章 SB 889 自 2024 年 1 月 1 日将 (a) 的对象改回 911 系统，并将 (d) 的 wireless 改为 wireline。2025 年应同时读以下四款。[§41007.2 及修正沿革](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-2.html)\n\n- (a)、(d) 要求本地交换服务及州内实际服务地点。用户能经该服务向 911 紧急通信系统发出通信，即符合 (a)。自 2023 年 1 月 1 日起，能向 988 危机救援热线发出通信也列入 (d)。从两款文义推得，能通任一系统即可满足通信条件。988 指《政府法典》第 5 编第 2 分编第 1 部第 1 章第 6.3 节的 Miles Hall 法所指热线。判断的是通信能力，用户无需已拨过电话。[§41007.2(a)、(d)](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-2.html) · [《政府法典》§53123.1 起](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=53123.1.) · [州卫生服务部对 988 的说明](https://www.dhcs.ca.gov/988-suicide-and-crisis-lifeline/)\n- (b)(1) 对第 2 章征费另排除能转接来电但不能接入 911 的直拨号码、分机及类似功能，即使该功能能联系 988。可以支持 911 的分机仍受 (b)(2) 约束。该款以同一时刻可向紧急通信系统发出的并发呼叫总数为征费数量上限。(c) 将定义限定于本部。[§41007.2(b)、(c)](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-2.html)\n\n**需要裁定的差异。** 10 月 1 日起，18 CCR §2436(a)(28) 对固定电话用的是 911 **且** 988。§2437(a) 按同一地点向 911 的并发能力确定订用线数，每线分别征两项。例取 2025 年 11 月州内正常收费的本地固定电话，普通私人订户，账单地址在州内，能外拨 911、容量为一，不能外拨 988，无其他类型线路或免税事由。按 (a) 与 §41020(a)(1) 读作一线时，911 为 $0.41、988 为 $0.08。把规章的双通条件理解为必要条件则为零线、$0。仅通 988 时，同样存在定义差异，还需单查来电功能排除和并发上限，不能从 (d) 单独推出正数费用。对双通服务，法条写征费数量上限，规章明确把并发量作为计费线数。检查上限与选定实际计费线数是两个问题。[§41020](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41020.html) · [§2436(a)(28) 和 §2437(a) 原文第 6 页](https://cdtfa.ca.gov/taxes-and-fees/etus-regs-ch-5-6.pdf#page=6) · [2025 费额公告](https://cdtfa.ca.gov/formspubs/l969.pdf)\n\n州最高法院在 *Association of California Insurance Companies v. Jones*（2017）按《政府法典》§§11342.1–11342.2 审查规章的授权、与法律的一致性及实施必要性。该原则适用于分析上述措辞。所核官方判决及规章制定说明未裁定仅通一个号码时的本项征费争点。遇到此事实应列出两种结论并保留待核。[判决第 13、23 页](https://www.courts.ca.gov/opinions/archive/S226529.PDF#page=23) · [CDTFA 制定理由第 7 页](https://cdtfa.ca.gov/taxes-and-fees/etus-prepaid-mts-regs-isor.pdf#page=7)"
  comparison := "`wire` 把同一数值用于服务、单个功能和总上限，需补充分机事实。原订用入口已提示第四季度 911 单通服务的规章分歧。详细输入分别核定服务和分机。全站有三路 911 通道时，能转入来电但无 911 接入能力的分机应排除，全站并发上限仍是三路。\n\n州内固定地点的本地交换服务如可拨出 911，(a) 把它列入固定通信服务。自 2023 年起 (d) 又把可拨出 988 的服务列入。本定义限本部使用。2024 年生效的 SB 889 把 (a) 恢复为 911，把 (d) 的服务类型改为固定通信。2025 年 10 月 1 日起施行的 18 CCR §2436(a)(28) 用 “and” 连接两者。CDTFA 的立规说明称其引入既有法定定义，最终说明也未单独解释只有一种拨出能力的线路。[法条及修法沿革](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-2.html) · [§2436](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html) · [立规说明第 7 页](https://cdtfa.ca.gov/taxes-and-fees/etus-prepaid-mts-regs-isor.pdf#page=7) · [最终说明](https://cdtfa.ca.gov/taxes-and-fees/etus-mts-fsor.pdf)\n\n先认定服务，再按 (b) 排除仅转入来电且不能接通 911 的直拨号码、分机等。对同一地点，§2437(a) 按可同时拨出 911 的数量计费，两项附加费逐月收取，不足一月也计。2025 年 11 月，假设普通非豁免用户只有一个固定服务地点，无其他计费类别，能同时拨一通 911。能拨 988 时两种口径同得 41 加 8 美分。**只能拨 911** 时法条分列的读法仍得 49 美分，条例若要求兼具两种能力则得 0。只可拨 988 时，定义虽有歧义，能同时拨出的 911 数量为 0，故以下游规则计费均为 0。[§2437(a)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2437.html) · [2025 年 CDTFA 费率公告](https://cdtfa.ca.gov/formspubs/l969.pdf)\n\n联邦规定覆盖的运营商须传送 911 呼叫，并已须自 2022 年 7 月 16 日起完成 988 路由改造。这解释了普通服务为何通常具备两种能力。特殊受限线路须查服务、地点、整套交换系统的能力和容量。已查 CDTFA 立规材料和税务上诉资料，仍缺处理上述 911 单一能力的明确征费实例。[47 CFR §9.4](https://www.govinfo.gov/content/pkg/CFR-2025-title47-vol1/pdf/CFR-2025-title47-vol1-part9.pdf#page=7) · [47 CFR §52.200](https://www.ecfr.gov/current/title-47/chapter-I/subchapter-B/part-52/subpart-E/section-52.200)\n\n**金额可判定的部分。** 以加州实地提供的本地交换服务为例，私营主体按月付费订用一条普通固定线路，州内账单地址，无免征、其他线路类型或额外争点。§41007.2(a)、(d) 分列拨出 911 与 988 的通信能力，2024 年生效的 SB 889 已把 (d) 的对象修正为固定线路。§41007.1(a) 将其列为接入线，§41020(a)(1)(A) 按订用月或不足一月的部分对同一接入线分别征 911 和 988 附加费。2025 年为 41 和 8 美分。[§41007.1](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-1.html) · [§41007.2 及沿革](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-2.html) · [§41020](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41020.html) · [CDTFA 历年费率](https://cdtfa.ca.gov/taxes-and-fees/special-taxes-and-fees-tax-rates/)\n\n2025 年 10 月 1 日生效的 18 CCR §2436(a)(28) 使用并列的 911 与 988 能力，§2437(a) 仍按同一服务地点向 **911** 可同时拨出的呼叫数量计线。11 月若仅通 988 且 911 并发量为零，法条定义与规章定义可能不同，但两种读法都计零线、零费用。双通且一路时均为 49 美分。仅可拨 911 且一路，按法条分列读法为 49 美分，若把规章的双通理解为必要条件则为零。对这项差异，已查的制定理由和最终说明均未给出单通 911 如何申报的专门裁示，应向 CDTFA 核实。9 月同样的单通 911 事实，另确认实际订用一线时，按当时法条为 49 美分。[§2436(a)(28)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html) · [§2437(a)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2437.html) · [立规说明](https://cdtfa.ca.gov/taxes-and-fees/etus-prepaid-mts-regs-isor.pdf#page=7) · [最终说明](https://cdtfa.ca.gov/taxes-and-fees/etus-mts-fsor.pdf)\n\n`CheckEmergencyServices.subscriptionRun` 复算 9 月仅通 911、11 月仅通 911、11 月双通、11 月仅通 988、11 月两者皆不可通，依次为 49 美分、待核、49 美分、零、零。分机排除按 (b) 和实际可拨能力另核。"
  outstanding := ["自 2025 年 10 月起仅通 911 的固定线路，法条与规章直读相差每月每线 49 美分。未找到 CDTFA 的专门解释。"]
  lemmas := ["TaxLaw.ReviewedTexts.ca41007_2",
         "TaxLaw.CheckWirelineService.mixed_site_extension",
         "TaxLaw.CheckWirelineService.feature_cannot_use_site_capability",
         "TaxLaw.CheckWirelineService.single_endpoint_october",
         "TaxLaw.CheckWirelineService.agrees"]

private def ca41007_4Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "2019 年第 54 章 SB 96 增订，自 2019 年 7 月 1 日生效。通用定义逐项包括所有权转移、占有转移、交换和以物易物。任一种发生即符合文字条件，有无附加条件均可。本条文字没有单列支付价款这一要件。[§41007.4](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-4.html)\n\n预付移动电话服务的实际征费还需要 §§41007.5、41020(a)(2)、41028 的事实。消费者向卖方取得须按预定单位或金额预先购买的服务使用权，可单独购买或与其他服务组合。正常营业中的转售排除在零售之外。按州内零售交易计次，州内当面成交、收货或地址以及无可用地址时的号码所在地依 §41028(e) 判断。消费者经认证符合州或联邦 Lifeline 计划，卖方也有资格按州或联邦计划提供 Lifeline 服务时，适用 (h) 的免征。其他州、其政治分区或华盛顿特区对同笔购买已收取的附加费，依 (c)(2) 限额并按比例抵减。9 月 30 日以前也须判断是否存在本部所称的卖方和零售交易。[§41007.5](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-ch1-all.html) · [47 USC §153 的服务定义](https://www.govinfo.gov/link/uscode/47/153) · [§41028](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41028.html)\n\n10 月 1 日起，18 CCR §2436(a)(21) 明文要求该预付零售购买有对价，数个品项可以构成一笔交易。无偿转让占有可满足通用文字，仍缺少该规章要求的零售对价。付费组合交易把话费标为赠品时，应查整笔对价和所供服务。行业指南中手机搭售低额话费的 $5 或 10 分钟口径用于地方收费，不能直接充当州 911、988 免征门槛。第九巡回法院在 *MetroPCS California v. Picker*（2020）处理的是公用事业委员会的普遍服务缴款与联邦法优先适用，该案未裁定这里的无偿转让问题。[§2436(a)(21)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html) · [搭售指南](https://cdtfa.ca.gov/industry/sellers-of-prepaid-mobile-telephony-services-and-telecommunication-service-suppliers/industry-topics.htm) · [判决](https://cdn.ca9.uscourts.gov/datastore/opinions/2020/08/14/18-17382.pdf#page=3)"
  comparison := "`purchase` 的四种取得方式任一即可，附条件、有无对价均不改变通用结论，可核定。另核 `retailRun` 在 9 月对声称已出售却无对价的预付交易请求核实，10 月起排除该交易。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41007_4",
         "TaxLaw.CheckEmergencyServices.purchase_compatible"]

private def ca41008Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "本部的 month 是日历月。CDTFA 沿革未列本条后续修正。§41020(a)(1) 对有订用的整月、部分月均逐线计征，§41021 另管收款时间。例如同一条符合计征条件的线路在 2025 年 1 月 31 日和 2 月 1 日均有订用，跨两个日历月，911 合计 $0.82，988 合计 $0.16。订用截至 1 月 31 日当天则只涉及 1 月。期初期末是否在订用期内依实际合同，跨年时各取当年的费额。[§41008](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41008.html) · [§§41020–41021](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-ch2-all.html) · [历年费额](https://cdtfa.ca.gov/taxes-and-fees/special-taxes-and-fees-tax-rates/)"
  comparison := "`month` 在 2025 年首尾均包含的区间中识别一个完整日历月，按月长查表，含平年 2 月，可核定。返回假也可能只是部分月，须依 §41020 另计费。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41008"]

private def ca41010Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "2021 年第 432 章 SB 824 废除旧定义并自 2022 年 1 月 1 日启用现文。须同时是《公用事业法典》§233 所称 telephone line，且对应的账单地址在加州。§233 的范围包括为电话通信或便利通信而拥有、控制、运营或管理的管道、电杆、导线、电缆、仪器、器具及其他不动产、附着物和动产，通信可有线也可无线。州公用事业委员会在涉及 NextG 的裁决中同样采这种广义理解。10 月 1 日起 §2436(a)(2) 重述账单地址规则。[§41010](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41010.html) · [PUC §233](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=PUC&sectionNum=233.) · [委员会裁决第 18–19 页](https://docs.cpuc.ca.gov/word_pdf/FINAL_DECISION/125002.pdf#page=18) · [§2436(a)(2)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html)\n\n判断订用费还须查 §§41007.1–41007.3、41016.5 的线型和 §41020(b)、(c) 的主要使用地。后者对移动及 VoIP 使用客户实际主要使用的住址或主要营业街道地址，移动服务还须在本地服务商的许可服务区内。即使账单寄到加州，主要使用地在州外的相关移动或 VoIP 收费仍予排除。固定电话的实际服务地点、预付零售的交易地点各有独立规则。[§41020(b)、(c)](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41020.html) · [联邦移动通信税源地法](https://www.govinfo.gov/app/details/PLAW-106publ252) · [§41028(e)](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41028.html)"
  comparison := "`site` 覆盖 PUC §233 所举各类财产及电话通信或便利通信的四种关系、账单地址，传输是否有线不影响结果。在所列财产关系已知的范围内可核定。`none` 表示没有关联账单地址。主要使用地另判。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41010"]

private def ca41012Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "公共电话须由提供当地服务的电话公司提供、采用投币操作、公众可以使用，三项缺一不可。CDTFA 沿革未列本条后续修正。按 §41046(a)(2)，连接该公共电话的线路免征两项附加费。18 CCR §2438(b) 自 10 月 1 日直接援引 §41012。例如同一公司在限制进入的内部场所设置投币电话，公众无法使用时，这项免征理由不成立。另须分别核对 Lifeline、未向用户收费等独立事由。[§41012 全文](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-ch1-all.html) · [§41046](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41046.html) · [§2438](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2438.html)"
  comparison := "`telephone` 检验投币、服务公司提供、公众可用，可核定。订用入口另以是否连接该公共电话确认免征。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41012"]

private def ca41013Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。审读者此前参与过电话规则的交叉复查，已知部分结论。这里依 §41002 的通常语境判断。"
  reading := "Surcharge 指加州征收的一项或数项税。2022 年第 747 章 AB 988 自 2022 年 9 月 29 日生效，规定从 2023 年 1 月 1 日起，本部的单数和复数均指两项独立的州税，分别用于 911 和 988。地方收费另算。2025 年全期适用两项定义。供应商可在账单上合列为 911/988 Surcharge。预付零售商可按 §41028(a)(2) 在交易时合列并作同名披露。两类收款人合列的，均须按 CDTFA 指定表格分项缴纳。[§41013](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41013.html) · [§41022](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41022.html) · [§41028](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41028.html) · [§2436(a)(11)–(13)、(26)](https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html)\n\n2025 年每个计费单位的 911 为 $0.41，988 为 $0.08，合计 $0.49。单位是应税订用线的每个日历月或部分月，或州内每笔应税预付零售交易。§41030 只在 2023、2024 年直接固定 988 为 $0.08。自 2025 年起，Cal OES 按该条的成本、余额和预计线数办法核定，两项上限分别为 $0.80、$0.30。2025 年的八美分来自该年度核定。[§41030](https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41030.html) · [CDTFA 2025 年公告 L-969](https://cdtfa.ca.gov/formspubs/l969.pdf) · [历年费额](https://cdtfa.ca.gov/taxes-and-fees/special-taxes-and-fees-tax-rates/)"
  comparison := "`surcharges` 检验完整税目清单，两项各一次，可任意排序，可核定。账单合列一项仍须输入两个法定税目。"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca41013"]

private def us11Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "(a)、(b) 每一纳税年度，就公司应税所得按 21% 征税。依 §§63、7701 和适用的组织分类规则确认公司及税基。P.L. 115-97 §13001 规定的 21% 自 2017 年底后开始的税年适用。P.L. 117-169 §10101 把 §55 明列到外国公司规则，自 2022 年底后开始的税年适用。条例 §1.11-1 中的历史累进税率例须按对应年度理解。2025 年 Form 1120 的 Schedule J 第 1a 行仍用 21%。选整美元填报时须全表一致，合并同一行金额后取整。[§11 及沿革](https://uscode.house.gov/us/usc/t26/s11/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partII-sec11.htm) · [税额](https://www.irs.gov/pub/irs-prior/i1120--2025.pdf#page=22) · [取整](https://www.irs.gov/pub/irs-prior/i1120--2025.pdf#page=7)\n\n(c) 排除已受 §594、第 1 章 L 分章或 M 分章课税的公司。§594 要求符合特定组织、州法授权、部门分账和寿险资格，银行及寿险部门分别计税后相加。保险公司、合格受监管投资公司、房地产投资信托依特别条款确定各自税基，可能沿用 21%。另外，依法有效的 S 公司选择、法定免税和无关业务所得各有规则。普通公司应税所得 100,000 美元，§11 税额为 21,000。即使一家保险公司亦有 100,000 美元的已核税基，§11(a) 的直接征税应排除，仍须按 L 分章算税。[条例 §1.11-1(a)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol1/pdf/CFR-2025-title26-vol1-sec1-11-1.pdf) · [§594](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapH.htm) · [§801](https://uscode.house.gov/us/usc/t26/s801/) · [§831](https://uscode.house.gov/us/usc/t26/s831/) · [§852](https://uscode.house.gov/us/usc/t26/s852/) · [§857](https://uscode.house.gov/us/usc/t26/s857/) · [§1363](https://uscode.house.gov/us/usc/t26/s1363/) · [§511](https://uscode.house.gov/us/usc/t26/s511/)\n\n(d) 外国公司的 §11(a) 和 §55 均受 §882 约束。须查美国营业、有效关联所得（ECI）、法定视同或选择、费用分配、申报和条约。即使没有实际美国业务，§882(d) 的房地产收入选择、(e) 的属地银行特定利息或 §897 房地产权益处置等仍可能产生 ECI。若全球所得 100,000 美元而依 §882 确定的应税 ECI 为 20,000，常规公司税为 4,200 美元。另按 §§55、56A、59(k) 判断公司最低税（CAMT），其基数是依规则调整的财务报表所得。§11(c) 仅明定排除 (a)，不能仅凭保险公司身份排除 CAMT。§881 对其他收入的税另算。[§882](https://uscode.house.gov/us/usc/t26/s882/) · [§897](https://uscode.house.gov/us/usc/t26/s897/) · [§56A(c)(4)](https://uscode.house.gov/us/usc/t26/s56A/) · [§59(k)](https://uscode.house.gov/us/usc/t26/s59/) · [2025 Form 1120-F](https://www.irs.gov/pub/irs-prior/i1120f--2025.pdf#page=30) · [2025 Form 4626](https://www.irs.gov/pub/irs-prior/i4626--2025.pdf)"
  comparison := "`company_agrees` 检查 `corporation11` 的七个正文位置。(a)、(b) 用年度法定税基，在同一笔金额上按 21% 精确计税。输入为美分，输出单位为百分之一美分。纳税人身份在结算前先行分类，纳税主体不属公司时为 `outside`。税基缺失返回 `needs`，非正值直接税额为零。国内普通公司税基 100,000 美元得 21,000 美元。(c) 检查互助储蓄银行、无股份、州法授权、独立寿险部门、分账、§816 资格。其余例外依据已核的当年 L、M 分章或其他法定身份。相应分支指出接着适用的税制。两个身份字段为 `none` 时，须已排除有关特种身份。[§11](https://uscode.house.gov/us/usc/t26/s11/) · [§594](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapH.htm)\n\n(d) 普通外国公司须核美国经营、视同经营（含依法视同的有效关联所得）、房地产选择和属地银行利息。有关资料缺失时返回 `needs`。全球所得 100,000、应税有效关联所得 20,000 美元，常规税为 4,200 美元。外国公司适用 §55 时保留 §882 限制。其他税制、最低税是否适用及其实际税额、税收协定和抵免分别计算。[§882](https://uscode.house.gov/us/usc/t26/s882/) · [§56A(c)(4)](https://uscode.house.gov/us/usc/t26/s56A/)\n\n**初选撤回会改变结果。** §882(d) 把房地产收入选择延续到后续税年，并援引 §871(d)(2)、(3) 的再选及程序规定。条例 §1.871-10(d)(1)(i) 明定，可在初选年度 §6511(a)、(c) 的申索期间内，合规追溯撤回初选，无需个别同意，受影响年度须相应更正申报或请求抵退。其后可以重新初选。期限届满后，经同意撤回继续有效的选择，再选通常须等到首次撤回生效年度之后第 5 个开始的税年，提前再选须另获同意。条例 (d)(2)(ii) 也把合规再选按新的初选处理。[§871(d)](https://uscode.house.gov/us/usc/t26/s871/) · [§882(d)](https://uscode.house.gov/us/usc/t26/s882/) · [2025 年条例第 3–4 页](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol11/pdf/CFR-2025-title26-vol11-sec1-871-10.pdf#page=3)\n\n原输入中 `.continuing`、`.revoke` 且 `secretaryConsent=false` 会保留房地产选择。及时回溯撤回的初选应先从历史中移除，并更新本年税基。补充函数 `afterFirstWithdrawal` 处理历来第一次选择，比较选择首年、撤回起始年、法定提交日和已核申索末日，要求手续齐备。其余历史包括撤回再选，需另查回溯前有效的状态。全称命题 `timely_first_withdrawal` 核对初选撤回只移除该房地产选择，仍保留美国经营、视同经营和银行利息的独立作用。[条例 §1.871-10(d)](https://www.ecfr.gov/current/title-26/section-1.871-10#p-1.871-10(d))\n\n例中一家无美国办事处的历年制外国公司在 2026-06-15 报缴 2025 年税，仅因初选而有 20,000 美元应税美国租金。假设没有延长期间、较晚付款、其他有效关联所得或个案批准。以 2029-06-15 为依法确定的初选申索末日，手续相同，当天有效提交可撤回，§11 直接税为零。晚一天有效提交，§11 税为 4,200 美元。撤回后若美国来源租金毛额也是 20,000 美元，无条约减免或其他例外，§881(a) 按毛额另课 6,000 美元。后一个数为按法条另算，`initial_year_window` 证明的是 §11 分支。日期取依法调整后的有效日期，单独核查邮寄、假日与延期。[§6072(c)](https://uscode.house.gov/us/usc/t26/s6072/) · [§6511](https://uscode.house.gov/us/usc/t26/s6511/) · [§881(a)](https://uscode.house.gov/us/usc/t26/s881/)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us11",
         "TaxLaw.IndependentCompanyEstate.company_agrees",
         "TaxLaw.IndependentCompanyEstate.connection_agrees",
         "TaxLaw.IndependentCompanyEstate.company_bases",
         "TaxLaw.IndependentCompanyEstate.timely_first_withdrawal",
         "TaxLaw.IndependentCompanyEstate.initial_year_window"]

private def us2002Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "第 11 章所征税由执行人缴纳。P.L. 101-239 §7304(b) 对 1989-07-12 以后死亡者取消了旧 §2210 例外。依条例 §20.2002-1，这项义务覆盖美国公民、居民以及非居民非公民的遗产。正式执行人或管理人负责整笔税，即使部分计税财产未经过其手。无在美已任命、合资格且履职的执行人或管理人时，每一实际或推定占有人以所占财产价值为限负责清偿整笔未付税。[§2002 及生效注](https://uscode.house.gov/us/usc/t26/s2002/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleB-chap11-subchapA-partI-sec2002.htm) · [条例 §20.2002-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol16/pdf/CFR-2025-title26-vol16-sec20-2002-1.pdf)\n\n例中尚欠 120,000 美元，只占有价值 40,000 美元财产的人若是该正式执行人，须安排清偿 120,000。若仅靠占有取得后备身份，当前上限 40,000。若别人在美正式履职，单凭占有不产生本条的执行人付款义务。多人先后付款应更新同一遗产的未清税款。执行人是否须以个人资产赔付、受让人责任、个人免责、追偿和申报义务须分别按相关条款判断。税额为零仍可能存在申报义务。[31 USC §3713](https://uscode.house.gov/us/usc/t31/s3713/) · [§6324](https://uscode.house.gov/us/usc/t26/s6324/) · [§2204](https://uscode.house.gov/us/usc/t26/s2204/) · [§2205](https://uscode.house.gov/us/usc/t26/s2205/) · [§6018](https://uscode.house.gov/us/usc/t26/s6018/)"
  comparison := "同一入口的 `estate_agrees` 核对第 11 章未清税款及个人负责的范围。共同执行人均对整笔负责。遗产欠 120,000 美元，推定占有的财产值 40,000，正式管理人负责 120,000，补位的占有人负责至多 40,000。另有适格正式履职者时，单凭财产占有对应零缴纳义务。无正式履职者且他人已清偿 99,000，补位占有人负责余下 21,000。对同一遗产逐人结算要更新共同已付额和仍占有的价值，财产去重。[§2002](https://uscode.house.gov/us/usc/t26/s2002/) · [条例 §20.2002-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol16/pdf/CFR-2025-title26-vol16-sec20-2002-1.pdf)\n\n`estateTaxAssessedCents` 应填依法核定的整笔第 11 章税。§6151(a) 通常要求在收到评税通知之前按期缴款。`payableByThisPersonNowCents` 表示当前未清税款中该人负责的范围，解作本期已到期金额须先排除延期、分期。加州专用的两个布尔字段在联邦分支固定为假。个人免责、自身财产风险另查 §§2204、6324 和 31 USC §3713。[§6151](https://uscode.house.gov/us/usc/t26/s6151/) · [§6161](https://uscode.house.gov/us/usc/t26/s6161/) · [§6166](https://uscode.house.gov/us/usc/t26/s6166/)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us2002",
         "TaxLaw.IndependentCompanyEstate.estate_agrees",
         "TaxLaw.IndependentCompanyEstate.estate_roles",
         "TaxLaw.IndependentCompanyEstate.possession_and_individual_qualification"]

private def us2203Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "1954 年制定。凡《国内税收法典》论及第 11 章遗产税而使用 executor，先查有无遗嘱执行人或遗产管理人在美国境内同时已任命、具备资格、正在履职。查到一人符合三项即可阻断单凭占有财产取得执行人身份的途径。三项须由同一人满足。无此任职者时，任何实际占有或推定占有死者任一项财产的人均在定义内，可有多人。仅被提名而未任职，或只有外国任命而未在美国履职，均不足以阻断该后备途径。条例明列代理人、保管人、持有质押证券的经纪人和境内债务人等例。判断身份不以持有财产有正价值为门槛。[§2203](https://uscode.house.gov/us/usc/t26/s2203/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleB-chap11-subchapC-sec2203.htm) · [条例 §20.2203-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol16/pdf/CFR-2025-title26-vol16-sec20-2203-1.pdf)\n\n办理申报时需要任职证明。§2203 和两份 2025 年说明对后备人员写的是占有死者任何财产。专管报税的条例 §20.6018-2 明列在美财产占有人。仅持有境外财产的人的具体申报义务还需核 §6018、遗产所属类别及有关权限。§2203 的定义没有对所占财产设置境内条件。多人共同责任和谁签字也须分辨，Form 706 允许一名共同执行人签字。[2025 Form 706 第 2 页](https://www.irs.gov/pub/irs-prior/i706--2025.pdf#page=2) · [签名规则](https://www.irs.gov/pub/irs-prior/i706--2025.pdf#page=11) · [Form 706-NA 第 2 页](https://www.irs.gov/pub/irs-prior/i706na--2025.pdf#page=2) · [条例 §20.6018-2](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol16/pdf/CFR-2025-title26-vol16-sec20-6018-2.pdf)"
  comparison := "`estate_agrees` 检查 `EstateOfficers.representative true` 对第 11 章遗产税的完整身份及付款结果。须核本人任命（包括管理人）、其他全部任职者、每人资格与履职地，以及实际或推定占有的全部死者财产。无任命、空名册、空财产表均按已核实的事实填写。多人分别具备资格和在美履职，仍须检查其中是否有同一人兼具两项。无适格任职者时，占有零价值财产也取得身份。是否计入遗产总额不影响这个定义。§6018 的申报和签署要求另行判断。[§2203](https://uscode.house.gov/us/usc/t26/s2203/) · [条例 §20.2203-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol16/pdf/CFR-2025-title26-vol16-sec20-2203-1.pdf)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us2203",
         "TaxLaw.IndependentCompanyEstate.estate_agrees",
         "TaxLaw.IndependentCompanyEstate.estate_roles",
         "TaxLaw.IndependentCompanyEstate.possession_and_individual_qualification"]

private def us102Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "1954 年的 (a)、(b) 规定个人等受领人取得财产的所得税待遇。P.L. 99-514 §122(b) 增设 (c)，生效注列 1986 年底以后给予的奖品及奖励。2024 年法典与现行正文一致，各款均适用于 2025 年相应转移。[法典及沿革](https://uscode.house.gov/us/usc/t26/s102/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec102.htm)\n\n(a) 因赠与、遗赠、遗嘱指定或继承取得财产，财产价值排除于总所得。生前转移是否属所得税意义的赠与，要根据全部事实判断转让人的主要动机。劳务报酬仅冠以赠与名称，仍须按报酬处理。奖金、奖学金和研究补助等另有专门规则。赠与税、财产计税基础与出售所得各自另算。[Duberstein，第 285–286 页](https://www.govinfo.gov/content/pkg/USREPORTS-363/pdf/USREPORTS-363-278.pdf#page=8) · [条例 §1.102-1(a)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-102-1.pdf)\n\n(b)(1)、(2) 两类所得不享有上述排除。第一类由已获赠或继承的财产产生，第二类是转移标的本身就是财产收益。依文书定期付、记账或分配，取其中由财产收益支付、记账或应分配的部分作第二类。受益人须依 J 分章计入总所得的金额也作第二类，同一笔仅计一次。例中继承证券值 10,000 美元，之后股息 200 美元，§102 排除 10,000 美元。若只遗赠领取 200 美元股息的权利，该股息不能用 §102(a) 排除。[2025 年 IRS Pub. 525，第 33 页](https://www.irs.gov/pub/irs-prior/p525--2025.pdf#page=33)\n\n定期分配须先核条例 §1.102-1(c)–(e)。依法适用 §663(a)(1) 的指定金额或财产遗赠按财产对待，即使实际上从当年收益支付。须依文书适当给付或记账，按规定确定具体金额或财产，依法计算期数至多三期。只能从收益支付的金额不能按指定金额排除。第四期导致失去该例外时，仍须按 J 分章测算计入额。依 §§61、671–677 已向设立人或转让人就同一收益征税的部分，受赠人不重复纳税。死者生前已形成的所得另查 §691。例如定期分配 10,000，来自财产收益的 2,000 恰好也是 J 分章所计金额，假设其余均为合格本金，则可排除 8,000。[条例 §1.102-1](https://www.ecfr.gov/current/title-26/section-1.102-1) · [§663](https://uscode.house.gov/us/usc/t26/s663/) · [期数与指定财产规则](https://www.ecfr.gov/current/title-26/section-1.663(a)-1) · [2025 年 IRS Pub. 559，第 34 页](https://www.irs.gov/pub/irs-prior/p559--2025.pdf#page=34) · [§691](https://uscode.house.gov/us/usc/t26/s691/)\n\n(c)(1) 雇主或代雇主向员工或为员工利益转移的金额，一律不得依 (a) 排除。给员工家属以使员工受益也应核查。(c)(2) 指向 §§74(c)、132(e)。合格服务年资或安全奖励，以及符合小额福利条件的项目，可以凭这些条款另获全部或部分排除。须核 §274(j)、奖品价值、雇主成本及可扣额，或类似福利频率及核算是否不合理或不可行。现金通常不属小额福利。若赠与人兼为亲属及雇主，1989 年拟议 §1.102-1(f)(2) 涉及可证明与聘用无关的特殊亲属赠与。2025 年成文条例止于 (e)，亲属关系本身不足以确定处理。[§74(c)](https://uscode.house.gov/us/usc/t26/s74/) · [§132(e)](https://uscode.house.gov/us/usc/t26/s132/) · [现金等细则](https://www.ecfr.gov/current/title-26/section-1.132-6) · [拟议条例](https://www.govinfo.gov/content/pkg/FR-1989-01-09/pdf/FR-1989-01-09.pdf#page=42)"
  comparison := "`TaxLaw.IndependentGiftExpenses.gift_agrees` 对照 `gift.run` 与 `predictGift`。单次遍历互不重叠的金额，分别归入财产、属于受领人的收益、归他人纳税的收益。涵盖 (a)、(b) 两类收益、定期给付、J 分章和 (c) 的雇主限制及其他排除条款的指向。三期以内的指定金额必须先符合 §663(a)(1) 的其他条件。依法算为四期或仅能由收益支付时，`specifiedOtherwiseIncome` 只填本应按收益处理的金额。其余仍属本金的部分以 `property` 单列。设四期遗赠当次分配 10,000 美元，其中 2,000 须按收益处理，本条仍排除 8,000。[§102](https://uscode.house.gov/us/usc/t26/s102/) · [§663](https://uscode.house.gov/us/usc/t26/s663/) · [条例 §1.102-1](https://www.ecfr.gov/current/title-26/section-1.102-1)\n\n`taxedToGrantorOrAssignor` 限于同一收益依法归设立人或转让人纳税。使用缴过税的钱支付报酬，不符合这项条件。定期给付中已经按 J 分章计列的收益应只出现一次。受领价值与后生股息、直接获赠领取收益的权利、混合分配的结果见 `one_income_one_attribution`。旧入口 `HealthPay.gift` 要求已确认取得性质和收入部分不超过总额。`prior_exclusion` 证明在该域内旧入口的排除额一致。\n\n同一雇主转移且该员工受益，两个身份标志均真时，(c) 优先排除依据 (a) 免税的可能，即使取得方式为 `unresolved`。员工奖励及小额福利资格须另核。父母恰好雇用子女的特殊赠与，可涉及 1989 年拟议 §1.102-1(f)(2) 所述情形。须先核定转移是否属于雇主向员工或为其利益转移，标志自身容不下尚未确定的雇佣关联。[拟议条例说明](https://www.govinfo.gov/content/pkg/FR-1989-01-09/pdf/FR-1989-01-09.pdf#page=42) · [2025 年成文条例](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-102-1.pdf)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us102",
         "TaxLaw.IndependentGiftExpenses.gift_agrees",
         "TaxLaw.IndependentGiftExpenses.property_and_income",
         "TaxLaw.IndependentGiftExpenses.prior_exclusion",
         "TaxLaw.IndependentGiftExpenses.one_income_one_attribution"]

private def us280eOpinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "P.L. 97-248 §351 自 1982-09-03 以后支付或发生、且相应税年在该日以后结束的金额起适用。2024 年版与现行正文一致。逐个营业项目、逐笔确定本税年经营中所付或发生的金额。若该业务或组成该业务的活动构成对《受管制物质法》附表 I **或** II 所列物质的交易，而且联邦法或任一实际经营州法律禁止该交易，则相关金额既不能扣除，也不能抵免。须核交易发生时物质的真实列级、行为、禁令及适用的授权。州允许而联邦禁止仍触发。只有无关州禁止、仅列附表 III、合法授权的交易、没有这类经营活动等情形均不凭本条禁扣。余项能否扣抵，仍须满足各自依据。[法典及生效日](https://uscode.house.gov/us/usc/t26/s280E/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIX-sec280E.pdf) · [21 USC §812](https://uscode.house.gov/us/usc/t21/s812/) · [2025 年 21 CFR Part 1308](https://www.govinfo.gov/content/pkg/CFR-2025-title21-vol9/xhtml/CFR-2025-title21-vol9-part1308.html)\n\n同一主体的独立合法业务可依法分摊费用。第九巡回上诉庭在 Olive 中将免费配套服务归入同一营业，同时说明 CHAMP 案的照护业务为何可分开。核算销售毛利时仍减去依法确认的已售商品成本。按 §§471、263A 及适用会计方法审核购销或生产成本，禁止扣除的经营费用不能藉 §263A 任意转入存货。例中营业收入 100,000 美元，已售商品成本 60,000，毛利 40,000。若其余 5,000 全是受限业务的费用，这笔可扣额为零。同样 5,000 若已分配给独立合法业务，本条禁扣额为零。[Olive，第 6–8 页](https://cdn.ca9.uscourts.gov/datastore/opinions/2015/07/09/13-70510.pdf#page=6) · [Harborside](https://cdn.ca9.uscourts.gov/datastore/opinions/2021/04/22/19-73078.pdf) · [§263A(a)(2)](https://uscode.house.gov/us/usc/t26/s263A/) · [§471](https://uscode.house.gov/us/usc/t26/s471/)\n\n2025-12-18 的行政命令要求推进大麻重新列级。针对部分医疗用大麻的司法部命令于 2026-04-28 生效，其中建议财政部考虑追溯减免。财政部和 IRS 预告的过渡方案关注包含生效日的完整税年。这些文件没有给予 2025 历年制普遍追溯减免。跨至 2026-04-28 的财政年度须另核生效范围、税务办理依据和费用分摊。[司法部命令](https://www.govinfo.gov/content/pkg/FR-2026-04-28/html/2026-08176.htm) · [财政部及 IRS 说明](https://home.treasury.gov/news/press-releases/sb0471)"
  comparison := "`expense_agrees` 对照 `expenditure.run` 与 `predictExpense`。独立计算检查所有经营州能否排除对同一交易的禁令，结合联邦禁令、附表 I 或 II、营业及其组成活动和支付或发生年度。联邦允许、经营州允许而无关州禁止时，禁扣额和禁抵额均为零。若该交易在任一经营州或联邦受禁，且其余门槛满足，二者均按相关待申报额全数拒绝。`prior_refusal` 覆盖同一税期营业款项的旧入口 `Expense.refusal`。有禁令且满足要件时，新旧金额相同。要件不满足，旧入口显示本条限制未触发，新入口明确显示两项禁额零。[§280E](https://uscode.house.gov/us/usc/t26/s280E/)\n\n州名册、交易和受管制状态须事先确认且互相对应。含多种物质的同一营业，只要其中的交易依法触发本条，须按该受限营业核算，不能仅凭一个未受限制品项使整项营业恢复扣除。须先区分独立业务并依法分配成本。`separate_business` 验证 5,000 美元费用归受限业务时全数拒绝，归独立无此交易业务时本条禁扣零。销货成本已从销售收入中减去。2026-04-28 起部分重新列级，2025 跨期财政年度须另核后续措施。[Olive](https://cdn.ca9.uscourts.gov/datastore/opinions/2015/07/09/13-70510.pdf#page=6) · [财政部及 IRS](https://home.treasury.gov/news/press-releases/sb0471)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us280e",
         "TaxLaw.IndependentGiftExpenses.expense_agrees",
         "TaxLaw.IndependentGiftExpenses.no_state_ban",
         "TaxLaw.IndependentGiftExpenses.prior_refusal",
         "TaxLaw.IndependentGiftExpenses.separate_business"]

private def ca6005Opinion : Opinion where
  analyst := "由另一位 AI 根据加州立法机关、税务机关及有关判例先写下本条的直接法律效果，再对照指定版本已有的逐输入证明。"
  reading := "两会期的 `RTC6005.1994120046` 相同。1994 年第 1200 章第 46 节修法自 1994-09-30 生效，2025 年适用。人的列举覆盖自然人、商号、合伙、合资、有限责任公司、协会、社交俱乐部、兄弟会、公司、遗产、信托、商业信托、接管人、为债权人利益承受财产者、受托人、破产受托人、辛迪加、美国、加州、县、市县合一体、自治市、区或本州其他政治分区，以及作为一个单位行动的其他团体或组合。最后一类的共同单元条件只限制该兜底类别。§19 还明列第 2 编的执行人、管理人等。`includes` 是包含性表述，不能只因未列名就断定不属人。学区在列，见 Los Angeles City High School District。美国政府在列，具体交易仍可受 §6381 等豁免。[§6005 与判例](https://cdtfa.ca.gov/lawguides/vol1/sutl/6005.html) · [§19](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19.) · [§6381](https://cdtfa.ca.gov/lawguides/vol1/sutl/6381.html)\n\nCDTFA 列旧案 Goggin 讨论法院命令的破产清算销售。后来的联邦最高法院 Sierra Summit 裁定，联邦与州的相互课税豁免原则和当时的 28 USC §960 并不禁止州对破产清算销售征收非歧视性税款。2025 年不能由破产受托人身份直接推出一律免税。[Sierra Summit，490 U.S. 844](https://www.govinfo.gov/content/pkg/USREPORTS-490/pdf/USREPORTS-490-844.pdf#page=1)"
  comparison := "`ca6005` 对应 `retailPerson`。24 种明列身份全数包含，学区可填 `district`。兜底团体仅在作为一个单位行动时肯定。对本条明示纳入范围完整。**唯一的否定值 `.residual false` 表示该团体在 §6005 本身没有命中一项明确纳入条件。** 本条用 includes，另有 §19 等法源。遗产执行人兼自然人可填 `.individual`，遗产本身填 `.estate`。其他法源已确认的身份须依法归类。认定有破产受托人资格后，另依 Sierra Summit 等判断销售是否应税。[§6005 与判例](https://cdtfa.ca.gov/lawguides/vol1/sutl/6005.html) · [§19](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19.) · [Sierra Summit](https://www.govinfo.gov/content/pkg/USREPORTS-490/pdf/USREPORTS-490-844.pdf)"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca6005"]

private def ca6013Opinion : Opinion where
  analyst := "由另一位 AI 根据加州立法机关、税务机关及有关判例先写下本条的直接法律效果，再对照指定版本已有的逐输入证明。"
  reading := "两会期均为 `RTC6013.194136`，1941 年第 36 章增订。经营包含由某人亲自从事或由该人促使他人从事，以直接或间接获得收益、利益或优势为目的的任何活动。判断的是活动目的。没有利润甚至亏损、非营利身份或活动偏离主营业务，均不足以排除经营。Union League Club、Imperial County、Bank of America 中分别涉及俱乐部售餐、县售产及银行出售支票。学区定期出售闲置物品也可构成经营。是否属偶发销售、是否成为卖方或零售商，各按其条文判断。[§6013 与判例](https://cdtfa.ca.gov/lawguides/vol1/sutl/6013.html) · [偶发销售 §6006.5](https://cdtfa.ca.gov/lawguides/vol1/sutl/6006-5.html)"
  comparison := "`ca6013` 对应 `tradeActivity`。行为人须符合上述身份，并亲自或促成他人从事该活动。`directOrIndirectGainBenefitAdvantage` 取经营目的，包含无实际利润的直接或间接利益。直接定义完整。旧 `Shops.Activity` 的两个目的字段写作 `directGain`、`indirectBenefitOrAdvantage`，容易漏填直接获得非金钱利益或间接获利。新版统一覆盖。其他法条对活动的处理、§6002 特殊上下文和行为人身份仍各有适用范围。[§6013 与判例](https://cdtfa.ca.gov/lawguides/vol1/sutl/6013.html) · [§6002](https://cdtfa.ca.gov/lawguides/vol1/sutl/6002.html)"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca6013"]

private def ca6016Opinion : Opinion where
  analyst := "由另一位 AI 根据加州立法机关、税务机关及有关判例先写下本条的直接法律效果，再对照指定版本已有的逐输入证明。"
  reading := "2025 年适用 `RTC6016.194136`。动产可见、可称重、可测量、可感知、可触摸，或可由感官以其他方式觉察，即属有形动产。任何一种方式即可，另须查其动产属性。Santa Clara Sand and Gravel 的卖方交付砂石和 Standard Oil 的约定可拆换设备均在列。2026 年第 23 章 SB 122 第 9 节 `RTC6016.2026239` 自 2026-06-29 生效，2027-01-01 才执行新设的数字产品及其相关著作权、专利权规则。2025 年符合规章条件的远程传输预制软件，买方未占有任何有形动产时，该交易不征本税。[§6016 两版及判例](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016.html) · [18 CCR §1502](https://cdtfa.ca.gov/lawguides/vol1/sutr/1502.html) · [SB 122](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB122)\n\n具体适用时还要查 §6016.3 对可拆卸租赁固定装置的纳入规则（同一人同时出租不动产时除外），以及 §6016.5 对电话、电报和电力输配线路与支撑、容纳它们的杆塔及管道的特别排除。后者有 1965 年既有合同过渡规定。MCI 和 Chula Vista 区分整条装妥的线路与待安装、供维修的零件。[§6016.3](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-3.html) · [§6016.5 与判例](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-5.html)"
  comparison := "`ca6016` 对应 `tangibleGoods`。动产且六种可感知方式至少有一项即为真，2025 年一般定义完整。动产属性及可感知性为已核事实。实际分类需另外处理 §§6016.3、6016.5。整条装妥的电话线路依法排除，待装零件因有形而可能应税。这两项特别法优先于一般定义。`RTC6016.2026239` 的数字产品增列自 2027 年执行。2025 年查原版。[§6016](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016.html) · [§6016.3](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-3.html) · [§6016.5](https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-5.html)"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca6016"]

private def ca6017Opinion : Opinion where
  analyst := "由另一位 AI 根据加州立法机关、税务机关及有关判例先写下本条的直接法律效果，再对照指定版本已有的逐输入证明。"
  reading := "两会期均为 `RTC6017.194136`，1941 年第 36 章增订。in this State 和 in the State 均取加州外部边界以内，包括其中归美国所有或已让渡给美国的地域。在加州外部边界之外，联邦持有该地也不能使其成为加州境内。4 USC §105 授权对联邦地区内的有关交易征收销售和使用税，同时受 §§107、109 等限制。境内的地理判断不能单独决定联邦机关或部落成员的税负。[§6017](https://cdtfa.ca.gov/lawguides/vol1/sutl/6017.html) · [4 USC §105](https://uscode.house.gov/us/usc/t4/s105/) · [§107](https://uscode.house.gov/us/usc/t4/s107/) · [§109](https://uscode.house.gov/us/usc/t4/s109/)"
  comparison := "`ca6017` 对应 `withinCalifornia`。两种英文用词均依加州外部边界判断。归联邦所有或已让渡联邦的土地，仍按该地是否在外部边界内判定，`federal_land_uses_same_boundary` 对这一点另有证明。直接地理定义完整。税负或权限须另核。[§6017](https://cdtfa.ca.gov/lawguides/vol1/sutl/6017.html) · [4 USC §105](https://uscode.house.gov/us/usc/t4/s105/)"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca6017"]

private def ca13303Opinion : Opinion where
  analyst := "由另一位 AI 根据加州立法机关、税务机关及有关判例先写下本条的直接法律效果，再对照指定版本已有的逐输入证明。"
  reading := "加州有两个并存的同号遗产税条文。两会期各自相同。1982-06-08 第 6 号公投文本 `RTC13303.1982` 要求州议会为 §13302 征收的税制定征收与管理办法。义务主体是州议会，法条没有额外指定金额或申报期限。另一文本 `RTC13303.1982153515` 来自 1982 年第 1535 章第 15 节。遗产同时有位于加州及其他州的财产时，按联邦遗产税最终确定的总值，以加州财产总值除以全笔受联邦遗产税约束的遗产总值，再乘联邦容许的最高州死亡税抵免额。乘积为归属加州的抵免。§13304 规定所在地，§13302 限制联邦和加州合计死亡税负。两项各司其职，都有独立地址。[主计长公布的两版原文及 §§13302、13304](https://www.sco.ca.gov/Files-ARD-Tax-Info/estate_lawreg_lawreg.pdf#page=20)\n\n对 2025 年死亡的遗产，联邦旧 §2011 抵免额为零。§2058 规定的是降低联邦应税遗产额的扣除。州主计长明确 2005-01-01 起死亡者无需提交加州遗产税表。即使联邦有应缴税且遗产横跨加州与他州，州死亡税抵免分摊仍为零。2025 年办理更早死亡者的案件，应按死亡年度重核。[加州遗产税](https://www.sco.ca.gov/ardtax_estate_tax.html) · [申报日期界点](https://www.sco.ca.gov/ardtax_taxinfo_estate_return.html) · [原 §2011](https://uscode.house.gov/us/usc/t26/s2011/) · [§2058](https://uscode.house.gov/us/usc/t26/s2058/)"
  comparison := "`ca13303` 对应 `DeathCredit.initiative`，完整返回州议会负责制定 §13302 税款征收、管理办法这两项义务及所指税号。无需个案输入。1982 年第 1535 章另设的 `CA:13303@RTC13303.1982153515` 计算跨州分摊，有单独的规则和地址，旧 `Legacy.allocation1982` 也区别于 `Legacy.estateMandate`。两条并存，无互相取代。2025 年死亡时州遗产税为零，申报免除。此处 `ca13303` 的证明对象仅限于公投文本。[主计长公布的双版本](https://www.sco.ca.gov/Files-ARD-Tax-Info/estate_lawreg_lawreg.pdf#page=20) · [主计长申报口径](https://www.sco.ca.gov/ardtax_estate_tax.html)"
  outstanding := []
  lemmas := ["TaxLaw.ReviewedTexts.ca13303"]

private def us1411Opinion : Opinion where
  analyst := "另一位 AI 先按年度法源和报表写判断，再写逐输入的核算。底层分类沿用登记模型的个别项目定义。"
  reading := "本轮先按 2025 年原文、规章和报表独立列出计算条件。审读人此前复核过境外劳动所得和外税抵免判决，且获知信托代码 H 可能影响计算的线索。以下公式来自列出的法律和报表，本稿先于本轮程序对照定稿。\n\n**适用年度和主体。** PL 111-152 §1402(a) 增设 Chapter 2A，自 2012 年后开始的税年施行。2025 年联邦个人、遗产和信托按 §1411 在其他税外另缴净投资收益税（NIIT）。(e) 排除非居民外国人及全部未到期权益均用于 §170(c)(2)(B) 所列目的的信托。26 CFR §1.1411-2 另处理协定双重居民、年中身份改变、领地居民、个人破产财团及跨国夫妻。夫妻在 Chapter 1 下依 §6013(g) 或 (h) 合报，须另核 Chapter 2A 的选择及期间。外国遗产和信托、授予人所有部分、慈善剩余信托、免税账户等在实体层有特别规则，另核所有人或受益人收到的项目。[§1411 与施行注](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap2A-sec1411.htm) · [26 CFR §1.1411-2](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-2.html) · [§1.1411-3](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-3.html)\n\n**(a)、(b) 的两个税额。** 记 `P(t)=max(0,t)`。个人缴 `3.8% × min(NII, P(MAGI−门槛))`。§6013 合报或 §2(a) 合格在世配偶的门槛为 $250,000，§7703 的已婚分报者为 $125,000，其余为 $200,000。遗产和信托缴 `3.8% × min(未分配 NII, P(§67(e) 调整后总收入−$15,650))`。`$15,650` 是 2025 年 §1(e) 最高边际税档起点。未分配 NII 须剔除已分配给受益人以及 §642(c) 慈善扣除中归属 NII 的部分，最低为零。QFT 按受益人分别核算，ESBT 的 S 与非 S 部分分别算未分配 NII，再合用门槛。通常短税年用全年门槛，因变更会计年度形成的短税年按月份缩减。[Form 8960 第 12–21 行](https://www.irs.gov/pub/irs-prior/f8960--2025.pdf) · [Rev. Proc. 2024-40 表 5](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=7) · [2025 Form 8960 说明第 3 页](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=3)\n\n**(c) 的税基。**\n\n- (1)–(3) 合计应计利息、股息、年金、特许权费、租金，适用营业的其他总收入，以及应计财产处置净收益。扣去所得税允许且可合理分配的扣除，余额取正部。对不属本条的经营，排除正常经营取得的上述收入及经营资产相关处置。§469 下相对于此人被动的经营、金融工具或 §475(e)(2) 商品交易者的经营仍纳入。营运资金投资适用类似 §469(e)(1)(B) 的规则。处置净损失可在法规所允范围抵其他投资收益，须核 §1211 等限制。[26 CFR §1.1411-4](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-4.html) · [§1.1411-5](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-5.html) · [§1.1411-6](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-6.html)\n- (4) 出售合伙或 S 公司权益，按出售前一刻全部底层资产依公允市价出售时该转让人应计入的净收益限制权益处置的计入额，损失适用相似规则。2025 实行的 §1.1411-7 条位仍保留。Form 8960 第 5c 行的说明指向拟议规章。须核实底层经营、持有人参与、分摊、特别税基及所用方法。[规章保留条位](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-7.html) · [Form 8960 说明第 5–6 页](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=5)\n- (5) 排除 §§401(a)、403(a)、403(b)、408、408A、457(b) 计划或安排的分配，包括适用的视同分配。(6) 排除已用于计算当年受 §1401(b) 征税的自雇所得项目。交易者有超出可抵自雇收入的营业费用分配规则。应税养老金仍可能提高个人 AGI 和其他 NII 对应的税额。[§1.1411-8](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-8.html) · [§1.1411-9](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-9.html)\n\n**(d) 和境外项目。** 条文列明个人 AGI 加上 §911(a)(1) 排除额超过相关 §911(d)(6) 不准用于 AGI 的扣除或排除额的部分。住房排除 §911(a)(2) 须分开。规章还按境外公司或基金项目的所得确认时点、选择、分配及资产税基调节 NII 和收入门槛。个人使用第 13 行工作表，信托或遗产以未分出的相关数额调整第 19a 行。间接持有可经 Form 1041 的 K-1 第 14 格代码 H 分给受益人。正数加入 Form 8960 第 7 行及第 13 行，受益人为遗产或信托时相应入第 19a 行。负数调整第 7 行，只有受托人指明需调收入的部分才按相应方向增减门槛收入。两项金额可能不同，同项经代码 H 已入账后应防重复。[26 CFR §1.1411-10(c)–(g)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-10.html) · [2025 Form 8960 第 7 行说明](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=13) · [MAGI 工作表](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=23) · [Form 1041 受益人报告说明](https://www.irs.gov/pub/irs-prior/i1041--2025.pdf#page=38)\n\n**核验边界。** 单身居民全年 AGI $198,000，无 §911 项目。已确认 CFC/QEF 信托正代码 H 为 $5,000，其他 NII 为零。按表格 NII $5,000、MAGI $203,000，税 $114。若只在第 7 行计入 $5,000，税将为零。另以全年应税信托的 §67(e) 调整后收入 $25,650、分配后 NII $6,000 为例，税为 $228。个人或信托门槛恰相等，税均为零。\n\n**抵免及裁判。** 仅允许抵 Chapter 1 的税额抵免通常不能抵 NIIT。联邦巡回上诉法院在 2026 年 8 月 31 日分别推翻 *Christensen*、*Bruyea* 的特定美法、美加协定外税抵免判决。两案处理的税年及条约有其范围。审查 2025 年类似主张时应计入这些后续判决。它们没有裁断信托代码 H 的 MAGI 调整。[26 CFR §1.1411-1(e)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-1.html) · [*Christensen*](https://www.cafc.uscourts.gov/opinions-orders/24-1284.OPINION.8-31-2026_2747783.pdf#page=15) · [*Bruyea*](https://www.cafc.uscourts.gov/opinions-orders/25-1563.OPINION.8-31-2026_2747795.pdf#page=26)"
  comparison := "可核到**已定性账簿的条件计算**。原登记 `CheckFederalInvestment.surtax` 的个人、遗产及信托金额公式分别由 `personal_exact` 和 `estate_exact` 连接到同一条税率及较小税基。全年门槛、年中身份选择、会计期间改变的短年月份、未到期受益权益、计划分配和自雇税排除均有对应输入。信托 K-1 的两项调整及正负号边界，另见冲突笔记的五项补充命题。\n\n**整条未完成。** `Source`、`taxed1401b` 和各类主体标签接受前置法律定性。被动经营及参与分组、交易者费用、§1211 等亏损限制、可分配扣除、信托可分配所得、境外公司选择与历年税基、CFC/PFIC 两项调整及 K-1 分项仍须先算。§1411(c)(4) 的逐活动方法接收市价处置份额。其他方法和递延交易按已确定金额输入。2025 年版 §1.1411-7 仍为保留条位，实际填报依据含拟议规章。仅有当前定理，尚不能从交易记录独立重建这些金额及适用状态。旧 `Investment.due` 直接使用原 AGI 时遗漏境外 MAGI 调整，详见 H 码算例。[Form 8960 说明](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=5) · [§1.1411-10](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-10.html)\n\n**信托、遗产和特殊收入。** §1411(e)(2) 明列所有未到期权益都专用于 §170(c)(2)(B) 目的的信托。2025 年 §1.1411-3(b)(1)(i) 同样列入符合该条件的死者遗产，不能只凭已作慈善分配便整项排除。按 (c)(2)–(3) 中选择小企业信托（ESBT）的例子，S 部分未分配净投资收入 $27,600，非 S 部分 $12,400，合计 $40,000，重组后的 AGI 也为 $40,000。换用 2025 最高税档起点 $15,650，应税基数 $24,350，税额 $925.30。以给定的分配额、费用和确认金额运行 `CheckFederalInvestment.run` 得相同结果，改为合格慈善用途全部覆盖即在范围外。[§1411(a)、(e)](https://uscode.house.gov/us/usc/t26/s1411/) · [2025 §1.1411-3(b)、(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-3.html) · [Rev. Proc. 2024-40，表 5 第 7 页](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=7) · [2025 Form 8960 第 18–21 行](https://www.irs.gov/pub/irs-prior/f8960--2025.pdf)\n\n**境外项目和穿透处置。** [§1411(d)](https://uscode.house.gov/us/usc/t26/s1411/) 对 §911(a)(1) 境外劳动所得排除额，仅加回超过相应 §911(d)(6) 禁用扣除及排除额的部分。§911(a)(2) 住房排除单独看。境外公司另依规章核调整。K-1（1041）第 14 格 H 码正数同时加在 8960 第 7 行和收入门槛计算的第 13 或 19a 行。负数入第 7 行，门槛收入只按受托人指出的金额和方向调整。不能将同一调整通过境外公司和信托重复计入。§1411(c)(4) 的实体权益处置有直接法律依据，但 2025 年正式规章 §1.1411-7 仍保留空位。8960 说明第 5 页第 5c 行指向的是拟议规章。主方法以已确认损益和同向的穿透净损益为限，再另计 §1.1411-10 的税基差异。简化法适格性、分期递延归属、附件、被动业务分组、扣除分摊、CFC/PFIC 选择和跨年税基并未从交易记录自动判定。[§1.1411-10(c)–(g)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-10.html) · [8960 说明，第 13 页](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=13) 及 [第 22–23 页](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=22) · [第 5c 行说明](https://www.irs.gov/pub/irs-prior/i8960--2025.pdf#page=5) · [正式保留条位](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol14/xhtml/CFR-2025-title26-vol14-sec1-1411-7.html) · [IRS 2013-51，REG-130843-13](https://www.irs.gov/irb/2013-51_IRB)"
  outstanding := ["已复算 ESBT 和 K-1 调整。被动经营分组、费用分摊、境外公司选择、跨年税基、权益处置方法及递延金额仍需从交易资料核定。"]
  lemmas := ["TaxLaw.SectionReviews.us1411",
         "TaxLaw.IndependentNIIT.all_years",
         "TaxLaw.IndependentNIIT.investment_net",
         "TaxLaw.IndependentNIIT.trust_net",
         "TaxLaw.IndependentNIIT.line17_or21",
         "TaxLaw.IndependentNIIT.line13",
         "TaxLaw.IndependentNIIT.line19",
         "TaxLaw.IndependentNIIT.trust_rate_at_limit"]

private def us1202Opinion : Opinion where
  analyst := "由另一位 AI 按官方法源重建结论，再按发行日、申报身份、收益和税基复算。该审读者先前核对过股票取得日期。"
  reading := "本次先按法源重建 2025 年普通历年和跨期发行的边界。审读人先前曾复核过本项目的 QSBS 日期说明，知悉新旧批次的区别。本稿先于本轮逐项程序比对定稿。\n\n**先定税年、取得日及发行日。** (a)、(b) 规定非公司纳税人出售或交换合格小企业股票（QSBS）的排除。PL 119-21 §70431(a)(6)、(b)(4) 的一般年限和金额修正适用于 2025 年 7 月 4 日后开始的税年。AMT 修正按 2010 年立法时已订立处理。(c)(3) 的发行人总资产门槛适用于 7 月 4 日后发行的股份，即使发行人和股东都按历年申报。新股取得日须考虑 §1223 的法定持期接续。另有 §70302(b)(11) 修订经营资产中的研发活动，通常按 2024 年末后开始税年内支付或发生的金额施行，另核过渡选择。[修法前 §1202](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapP-partI-sec1202.htm) · [PL 119-21 §§70302、70431](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [OLRC 现行条文及生效注](https://uscode.house.gov/us/usc/t26/s1202/)\n\n**比例和期限。** 普通 2025 历年处置须持有严格超过五年。2019-07-01 直接购入、2025-06-30 卖出已超过五年。2020-07-01 购入、2025-07-01 卖出尚未达到要求，次日才够。\n\n| 依法确定的取得日期 | 排除比例及限制 |\n| --- | --- |\n| 2009-02-17 或更早 | 通常 50%。2000-12-21 后符合 §1397C(b) 的赋能区经营股份，在归属 2018-12-31 以前及当日的合格收益范围内可用 60%。 |\n| 2009-02-18 至 2010-09-27 | 75%。 |\n| 2010-09-28 至 2025-07-04 | 100%。 |\n| 2025-07-05 起 | 修法适用税年，满三年 50%，满四年 75%，满五年 100%。单纯 2025 年新购在本年出售无法满足。 |\n\n赋能区资格涵盖基本整个持有期的经营、收入、财产、员工及持有金融资产等条件。华盛顿特区企业区排除。比照已废 §1400B(b)(5)、(7)，忽略地区指定终止本身的影响。满五年后实体失去资格时，优惠最多覆盖失去资格当日假定出售的合格收益。2018 年以后的升值不能用 60%。[2025 Schedule D 说明第 7 页](https://www.irs.gov/pub/irs-prior/i1040sd--2025.pdf#page=7) · [§1397C](https://uscode.house.gov/us/usc/t26/s1397C/) · [历史 §1400B(b)(5)、(7)](https://www.govinfo.gov/content/pkg/USCODE-1999-title26/html/USCODE-1999-title26-chap1-subchapW.htm)\n\n**先限符合资格的收益，再用比例。** (b) 按纳税人、发行人和税年累计，比较美元余额与该年处置的同发行人 QSBS 调整税基总和的十倍，取较大值。十倍计算剔除首次发行日以后增加的税基。2025 历年美元余额为 $1,000 万（已婚分报 $500 万）扣除同一发行人以前各年已纳入 (a) 计算的合格收益。合报已使用收益供以后年度追踪时夫妻各半。同一发行人多批出售共用限额。同年处置但未达到排除持期的股份能否计入十倍税基，需分别看是否仍属 (c) 的 QSBS，(b)(1)(B) 文字指处置的 QSBS。存在不同比例时另核收益在批次间的使用顺序。加州旧法的 *Nag and Rudd* 采用先限额后乘比例，并引用联邦立法材料。其裁决对象是加州旧 §18152.5。[§1202(b)](https://uscode.house.gov/us/usc/t26/s1202/) · [2023-OTA-150P 第 20–22 页](https://ota.ca.gov/wp-content/uploads/sites/54/2023/05/18073501-Nag-Rudd-Opinion-100522wm.pdf#page=20)\n\n新制度下，旧股美元余额仍用上述初始数额。新股从 $1,500 万起算，分报减半。两档均扣同一发行人的历年已使用合格收益，新股另扣当年旧股已用的合格收益。新股合格收益超过适用美元限额后，后年该美元限额归零，十倍税基比较仍须进行。2026 年后开始税年才调整新增两笔美元门槛。PL §70431(c)(2) 把资产门槛调整放到 (b) 的第二个 (4)，与 (b)(1) 的引用错位。IRS 已列明 2027 年相应金额为 $1,548 万和 $7,739 万。2025 年金额没有这项调整。[PL §70431(b)、(c)](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [Rev. Proc. 2026-35 §3.42](https://www.irs.gov/pub/irs-drop/rp-26-35.pdf#page=20)\n\n**发行及营业。**\n\n- (c)(1)、(d) 要求 1993-08-10 后首次发行的境内 C 公司股份，通常在首发直接或经承销人以现金、股票以外财产或向发行人提供的非承销服务取得。须承诺按要求向财政部长及股东报告。1993-08-10 起发行前各时点含前身、且发行后立即含本次募集额，总资产分别不得超 $5,000 万（截至 2025-07-04 发行）或 $7,500 万（其后发行）。现金加财产调整税基，受出资财产及沿用其税基的资产按出资时市价建立原初税基。§1563(a)(1) 母子控制集团按超过 50% 规则合并，排除 (a)(4)。\n- (c)(2)、(e) 要求基本整个持有期保持 C 公司及积极经营资格。合格境内公司通常按价值至少 80% 资产用于合格营业。排除 DISC 或前 DISC、RIC、REIT、REMIC 与合作社。2025 年 Schedule D 说明另列历史上的 FASIT 和 §936 选择，包括子公司选择。法典修法注显示两项文字先后删除，早年事实仍核过渡和存续条款。按特定历史版本许可并合资格的 SSBIC 在合资格期间视为满足积极经营。\n- (e)(2)–(8) 包括合格未来营业的创业筹备、§174 境外及 §174A 境内研发、§41(b)(4) 内部研发资产，即使暂时无收入。排除列明专业服务、以雇员声望或技能为主要资产的营业、金融保险租赁投资等同类营业、农林、特定可按耗竭扣除的产品生产或采掘、旅宿餐饮等。按实际提供的服务、产品和核心资产核实。IRS 曾对特定健康产品制造活动确认资格，其私人裁定依 §6110(k)(3) 不具有先例效力。\n- 表决权或价值超过 50% 的子公司按份额穿透，剔除所持子公司股票及债权。不属子公司的证券投资超过资产净值 10% 时不合格，(e)(6) 的资产除外。合理营运资金或预计两年内用于研发、增加营运资金的投资可计入，但公司已存续至少两年后最多计入资产的 50%。非合格营业用不动产超过总资产价值 10% 时不合格。房地产持有、交易、出租就此项不视为积极经营。产生 §543(d)(1) 软件使用费的权利计作营业资产。[§1202(c)–(e)](https://uscode.house.gov/us/usc/t26/s1202/) · [Schedule D 资格条件](https://www.irs.gov/pub/irs-prior/i1040sd--2025.pdf#page=7) · [PLR 202125004 第 3 页](https://www.irs.gov/pub/irs-wd/202125004.pdf#page=3)\n\n**回购。** (c)(3) 对含 §304(a) 视同回购在内的直接和间接购买设两项检验，须独立算出两窗的分母。第一项看发行前两年起四年内向股东及 §§267(b)、707(b) 关联方回购。规章的小额例外要到总支付额超过 $10,000 且累计回购比例超过 2% 才失去。第二项看发行前一年起两年内向任何股东回购。除超过对应的小额门槛外，按各次购买时市值加总还须超过窗口初始全部股票价值的 5%。两种 2% 都先按每次收购前的有关股票市值计算再加总，第一项看股东及关联方所持，第二项看全部在外股票。员工或董事以服务取得股份后真正离职而被回购、满足持有人和出让人及三年九个月期限条件的死亡回购、失能或精神无行为能力、法定离婚相关回购以及指定股东服务转股按规章另处理。[26 CFR §1.1202-2](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1202-2.html)\n\n**转让及风险。**\n\n- (f)、(h) 对仅通过同公司合格股转换、赠与、死亡和合格的合伙分股接续取得方式及持期。分股时检验类似 (g) 的条件，忽略所列五年持期。资本结构重整等参照 §1244(d)(2)。§351 或 §368 换入本不合格股票可继受资格和日期。§351 还要求发行人事后直接或间接控制原公司。原则上以首次适用该限制时假如没有非确认条款本应确认的收益为上限。换股当日新发行人自身为合格小企业的例外和连续重组分别核对。\n- (g) 合伙、S 公司、RIC、共同信托基金处置的收益依股东在实体取得股票当日到出售前持续持有的权益分给股东。受限于最初权益本可分得的收益，按份额计入发行人股票税基。实体按个人身份判断股份及持期。\n- (i) 以现金和股票以外财产换股，取得日为交换日，§1202 税基至少为交换财产市价。后续资本投入按该日市价作贡献财产税基下限。这笔后增额仍由 (b)(1)(B) 剔除。\n- (j) 本人或关联人持有实质相同财产的对应卖空、固定价看跌期权或规章指定的其他显著减险交易时，首次形成该头寸之日就须满足有关持期，且选择按该日市价视同出售确认收益。(k) 财政部长应订实施及反规避规章。[§1202(f)–(k)](https://uscode.house.gov/us/usc/t26/s1202/) · [§1244(d)(2)](https://uscode.house.gov/us/usc/t26/s1244/)\n\n**报表效果。** Form 8949 的 Q 码以负数列排除额。50%、60%、75% 三档相应把排除额的全部、三分之二、三分之一带入 28% 税率收益工作表。100% 档无需这样调整。早于 2010-09-28 取得的合格股依 §57(a)(7) 将排除额 7% 计入 AMT 偏好。§1045 对持有超过六个月、及时购入替代合格股并有效选择的合格收益另有递延和减基规则，须避免和排除重复。加州 2025 年当年处置不采用两项联邦优惠，须另按州税基核算。例如，普通 75% 档，$1,200 万收益、十倍税基 $100 万、同发行人无历史占用、非已婚分报，联邦排除 $750 万，余 $450 万。28% 工作表计 $250 万，AMT 偏好 $52.5 万。若两地税基相同且没有其他调整，州列 $1,200 万。[Schedule D 第 8 页](https://www.irs.gov/pub/irs-prior/i1040sd--2025.pdf#page=8) · [§57(a)(7)](https://uscode.house.gov/us/usc/t26/s57/) · [Form 6251 第 2h 行](https://www.irs.gov/pub/irs-prior/i6251--2025.pdf#page=4) · [§1045](https://uscode.house.gov/us/usc/t26/s1045/) · [FTB 2025 Schedule D](https://www.ftb.ca.gov/forms/2025/2025-540-d-instructions.html)"
  comparison := "`IndependentStock.all_facts` 已核所有登记输入。经过现有的逐批定性和分配判据，`IndependentStock.predict` 独立按发行日计算总资产上限。处置时分别汇总各栏，以十倍税基加超过它的未用美元余额确定额度，再由 Form 8949 的各档排除额反算 Schedule D 第 18 行和 AMT 偏好。§1202 资格、购回、转让链及金额分配沿用现有判据。独立重算覆盖 $1,200 万收益、2010-09-27 与 28 日取得的两档，另以相差一美分的回购核规章小额例外。\n\n**整条未完成。** 历史资产高点、实际营业用途、集团持股、各次回购估值、两项 2% 分母、视同回购、任职等排除事实、研发年度与归属、混合时期的“基本整个持有期”、赋能区期间及收益、§1202(j) 首日选择和市价，仍依赖申报人已核资料。§936 和 FASIT 历史资格需要按期判断。闰日发行的回购窗口用日期编码取周年界点，是否纳入非闰年 2 月 28 日需另查适用日历口径。多批不同比例受同一上限约束，无法核定分配时返回待补。权益分配、§351 控制、§368 交易及非确认金额、§1045 接续取得日和中断日数都要求其他法条或前置事实。§1202(k) 的制定规章职责也在本金额证明范围以外。\n\n本入口以 TY2025 为限，涵盖库中接受的 2025 年开始的某些非历年处置。格式要求发行审查日落在 2025 年。发行后回购窗口未届满时，只能确认所给记录的结果。§70431 新股最早 2028 年才可能满三年。2025 年的金额函数仅用旧股的美元余额。后年新旧额度交互、超过后归零、2027 年指数化及其未来排除额没有在这个入口执行。加州不采用两项联邦优惠，实际差额另依州税基核算。[§1202](https://uscode.house.gov/us/usc/t26/s1202/) · [2025 州 Schedule D](https://www.ftb.ca.gov/forms/2025/2025-540-d-instructions.html)\n\n**发行人和股东另看日期。** P.L. 119-21 §70431(c)(3) 自 2025-07-05 发行的股份适用 $7,500 万资产上限。按新旧两天分别核 $5,000 万、$7,500 万整仍合格，多一美分越界。§70431(a)(6)、(b)(4) 的一般修订适用于 2025-07-04 后起始的税年，不能把三年档或 $1,500 万新额度直接套给 2025 历年处置。实际取得日还须核持期接续。四年关联方回购窗内，合计比例已超过 2% 且无其他例外时，支付 $10,000 与 $10,000.01 分处小额例外两侧。对全部股东的两年窗口还另核 5% 市值和相应的小额例外。[P.L. 119-21 §70431，第 170–173 页](https://www.govinfo.gov/content/pkg/PLAW-119publ21/pdf/PLAW-119publ21.pdf#page=170) · [§1202 及生效注](https://uscode.house.gov/us/usc/t26/s1202/) · [§1.1202-2](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1202-2.html)\n\n**AMT 行号冲突。** 2025 Schedule D 说明 D-8 的 Alternative Minimum Tax 段仍指向 Form 6251 的第 13 行，并告知 100% 档留空。实际 6251 第 1 页和专属说明第 4 页明确用第 2h 行填合格小企业股票偏好，第 2 页第 13 行另取优惠税率工作表金额。按 §57(a)(7) 和专表采用 2h，不能因为 100% 排除就清空独立的第 13 行。若同一发行人无历史占用，$1,200 万收益受 $1,000 万额度约束，2010-09-27 取得的普通 75% 档排除 $750 万，28% 工作表计 $250 万，AMT 偏好为 $52.5 万。改为 09-28 取得则排除 $1,000 万，后二项均为零。`IndependentStock.line18_and_6251` 的金额吻合。[§57(a)(7)](https://uscode.house.gov/us/usc/t26/s57/) · [Schedule D 说明 D-8](https://www.irs.gov/pub/irs-prior/i1040sd--2025.pdf#page=8) · [Form 8949 说明，第 9 页 Q 码](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf#page=9) · [Form 6251，第 1–2 页](https://www.irs.gov/pub/irs-prior/f6251--2025.pdf) · [6251 说明，第 4 页](https://www.irs.gov/pub/irs-prior/i6251--2025.pdf#page=4)\n\n发行人历史峰值、混合经营期间、回购估值及例外、换股接续与 §1045 递延仍需凭证。多个排除档争同一额度时，未找到允许直接按最高比例优先的通用依据。50% 档 80 单位、100% 档 40 单位共用 100 单位额度，`CheckFederalStockExclusion.allocate none` 确实返回待核，未照单取最高档。"
  outstanding := ["6251 表行号已核清。发行人资格、回购、转让链、混合档次对同一额度的分配和以后年度额度衔接仍须核定。未涵盖 (k) 的规章制定职责。"]
  lemmas := ["TaxLaw.SectionReviews.us1202",
         "TaxLaw.IndependentStock.all_facts",
         "TaxLaw.IndependentStock.available_gain",
         "TaxLaw.IndependentStock.line18_and_6251",
         "TaxLaw.IndependentStock.filing",
         "TaxLaw.IndependentStock.september_cutoff",
         "TaxLaw.IndependentStock.small_redemption"]

private def us7703Opinion : Opinion where
  analyst := "另一位 AI 先复核法源，再重建判断和逐输入计算。审读者曾核过换产和照护抵免的关联问题。数值一致性与日期校验沿用原模型。"
  reading := "**(a) 一般判断。** 适用范围为第 1 章 B 分章第 V 部以及明确援引本款的税法规定。通常在纳税年度终了时判断婚姻。配偶在该年度死亡，判断该婚姻的时点提前至死亡时。届时已根据生效离婚判决或分居扶养判决合法分居的，按未婚处理。临时离婚命令、私人分居协议、异地居住及军旅或工作外派本身不足以替代判决。生存方在年末以前再婚，须另外依 §6013 判断与哪位配偶合报。[§7703(a)](https://uscode.house.gov/us/usc/t26/s7703/) · [§6013](https://uscode.house.gov/us/usc/t26/s6013/) · [2025 年 Pub. 501](https://www.irs.gov/publications/p501)\n\n有效婚姻依缔结时、缔结地法律判断。美国境外缔结的婚姻另须满足可在美国至少一州成立的条件。最高法院在 *United States v. Windsor*（2013）推翻了联邦排除合法同性婚姻的 DOMA §3。仅有注册伴侣、民事结合等不称为婚姻的法律关系，联邦税法另行处理。[1 USC §7](https://uscode.house.gov/us/usc/t1/s7/) · [§301.7701-18](https://www.ecfr.gov/current/title-26/section-301.7701-18) · [Windsor](https://www.govinfo.gov/content/pkg/USREPORTS-570/pdf/USREPORTS-570-744.pdf)\n\n**(b) 明确援引本款时的分居例外。** 按 (a) 已婚且单独申报者，满足以下全部条件才视同未婚。其维持为自家的家庭须是至少一名合资格子女超过半个税年的主要居所，申报人承担逾半数家庭维持费，配偶在该税年最后六个月全程未属该家庭。§152(f)(1) 的子女含亲生、继子女、依法收养或已合法安置待收养的子女，以及经授权机构安置或有管辖权法院命令安置的合资格寄养子女。对同一子女须有 §151 扣除权，或仅因 §152(e) 的离异、分居父母规则而失去此权。按 §151(d)(5)(B)，2025 年个人免税额为零不妨碍这项身份检验。祖孙、兄弟姐妹和失能父母等亲属单凭该关系不足以满足本款。[§7703(b)](https://uscode.house.gov/us/usc/t26/s7703/) · [§152(e)、(f)(1)](https://uscode.house.gov/us/usc/t26/s152/) · [§151(d)(5)](https://uscode.house.gov/us/usc/t26/s151/)\n\n若申报人和子女全年在世且无特殊计日，2025 日历年度须至少 183 天。成本恰占一半不够。家庭维持费用可包括租金、住宅贷款利息、住宅税、保险、水电、维修和在家消费的食品。衣物、教育、医疗、旅行、交通和家庭成员本人的劳务价值等另计。暂时离家可按规定计为仍在同一家庭，配偶因外派暂住他处也可能是家庭成员。新生、年内死亡、收养、寄养及被绑架的子女要按所问条文适用特别计日。§7703 与户主 §2、配偶合报 §6013、照护抵免 §21(e) 各有适用范围和后续条件。[§1.7703-1(b)(3)–(5)](https://www.ecfr.gov/current/title-26/section-1.7703-1) · [§2](https://uscode.house.gov/us/usc/t26/s2/) · [2025 年 Pub. 501](https://www.irs.gov/publications/p501)\n\n**规章保留了旧条件。** §1.7703-1(b)(1) 仍有全年分居、较窄子女清单及旧的第 IV 部字样。§7703 的法律沿革列 1986 年第 99-514 号法增订、1988 年技术修正及 2004 年第 108-311 号法 §207(26) 更改子女和 §152(e) 转引。最后一次修正适用于 2004 年 12 月 31 日后开始的税年。2025 年按成文法末六个月、扩展后的子女及扣除条件判断，同 IRS 指引。例取配偶 6 月 30 日永久搬出、合资格子女同住全年、申报人承担家庭费用 60% 且分报。按现文 (b) 成立，按旧全年条件则不成立。若配偶 7 月 1 日仍是家庭成员，现文也不成立。[§7703 和修法记录](https://uscode.house.gov/us/usc/t26/s7703/) · [规章旧文字](https://www.ecfr.gov/current/title-26/section-1.7703-1) · [IRS 的分居判断](https://www.irs.gov/publications/p501)"
  comparison := "(a) 对一段婚姻以税年末或该配偶年内死亡时为判断日。(b) 以家庭总支出及每名子女适用天数的一半为阈值，检验单独申报、以该家庭为家、承担逾半维持费、配偶最后六个月不属该家庭及至少一名子女同时符合关系、依赖资格和居住日条件。结果分别给出引用 (a)、引用 (b) 时的身份。直接法律效果可在声明的事实上核清。\n\n婚姻及分居判决的法律效力、§151 扣除资格、§152(e) 释放子女申索、暂时离家与同住日数、维持费归属、哪种安置可缩短计日区间均由证据及相关条文核定。原模型提供年内出生或安置及死亡的起讫日。缩短期间前要确认正在适用的法律允许这样计算。特殊失踪或被绑架子女、再婚、合报资格和户主资格还须分别审查。成文法与规章的分居期差异及金额例见 冲突笔记。[§7703](https://uscode.house.gov/us/usc/t26/s7703/) · [§2](https://uscode.house.gov/us/usc/t26/s2/) · [§6013](https://uscode.house.gov/us/usc/t26/s6013/) · [2025 年 Pub. 501](https://www.irs.gov/publications/p501)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us7703",
         "TaxLaw.ReviewedAssetsFamily.Marriage.proved",
         "TaxLaw.ReviewedAssetsFamily.Marriage.date_of_measurement",
         "TaxLaw.ReviewedAssetsFamily.Marriage.same_child_for_both_tests",
         "TaxLaw.ReviewedAssetsFamily.Marriage.household_conditions",
         "TaxLaw.MarriageBoundaries.part_year_separation",
         "TaxLaw.MarriageBoundaries.children_evaluated_individually",
         "TaxLaw.MarriageBoundaries.annual_test_changes_income_tax"]

private def us1001Opinion : Opinion where
  analyst := "另一位 AI 先复核法源，再重建判断和逐输入计算。审读者曾核过换产和照护抵免的关联问题。数值一致性与日期校验沿用原模型。"
  reading := "**适用年度。** 本条最近一次修正来自 1993 年 P.L.103-66 §13213(a)(2)(E)，删去原 (f)。现行 (a)–(e) 在 2025 年全年适用。定期权益规则适用于 1969 年 10 月 9 日后的处置，1984 年加入 §1041 来源的税基。历史配偶转让要查该修法的过渡条款。2025 年另有数字资产处置的专门规章开始适用。[§1001 正文和沿革](https://uscode.house.gov/us/usc/t26/s1001/) · [26 CFR §1.1001-7(c)](https://www.ecfr.gov/current/title-26/section-1.1001-7)\n\n**已实现的利得、损失与计税确认。**\n\n- (a) 先确定财产出售或其他处置是否发生。现金变现和取得种类或范围有重大差别的法律权利都可构成实现。最高法院在 *Cottage Savings*, 499 U.S. 554, 564–566（1991）认定，债务人和担保房屋各异的贷款参与权益，即使经济上相近，也具有不同的法律权利。债务条款的重大修改、特定衍生合约和利率基准过渡另有专门判断。[判决](https://www.govinfo.gov/content/pkg/USREPORTS-499/pdf/USREPORTS-499-554.pdf#page=11) · [§1.1001-1(a)](https://www.ecfr.gov/current/title-26/section-1.1001-1) · [§1.1001-3](https://www.ecfr.gov/current/title-26/section-1.1001-3) · [§1.1001-4](https://www.ecfr.gov/current/title-26/section-1.1001-4) · [§1.1001-6](https://www.ecfr.gov/current/title-26/section-1.1001-6)\n- 实现额超过利得用调整后税基的部分为利得。损失用调整后税基超过实现额的部分为损失。两项税基可能不同。例取受赠股票，赠与人税基 $10,000，赠与时公允市价 $8,000，无其他调整。净售款 $9,000 时两项均为零。另有一部分出售、一部分赠与的转让，转让人可以实现利得，低价部分不构成其损失。[§1015](https://uscode.house.gov/us/usc/t26/s1015/) · [IRS Pub. 551 双税基例](https://www.irs.gov/publications/p551) · [§1.1001-1(e)](https://www.ecfr.gov/current/title-26/section-1.1001-1)\n- (b) 实现额从收到的货币和非货币财产公允市价之和起算。§164(d) 将过户日前的房地产税分配给卖方，从过户日开始分配给买方。卖方收回替买方缴的税，须从已计价款中剔除。买方将支付本属卖方的税，应计入卖方的实现额。尚未计入的债务解除额也须依法处理。普通证券投资者应从卖价中扣除尚未反映的销售佣金等交易费用。交易商的经营费用以及数字资产付费另有专则。[§164(d)](https://uscode.house.gov/us/usc/t26/s164/) · [§1.1001-2](https://www.ecfr.gov/current/title-26/section-1.1001-2) · [§1.263(a)-1(e)](https://www.ecfr.gov/current/title-26/section-1.263(a)-1) · [2025 年 Pub. 550](https://www.irs.gov/publications/p550)\n- (c) 出售或交换原则上确认全部已实现利得或损失，由《国内税收法典》副编 A 的其他明确规定决定例外。(a) 所称其他处置，还要确定是否应按出售、交换或其他专则处理。确认、可扣除损失、资本或普通性质、实际税额各有条件。配偶转移、公司重组、不动产交换、亲属交易和证券洗售等情况须分别核实。[§1001(c)](https://uscode.house.gov/us/usc/t26/s1001/) · [§1041](https://uscode.house.gov/us/usc/t26/s1041/) · [§1091](https://uscode.house.gov/us/usc/t26/s1091/) · [2025 年 Pub. 544](https://www.irs.gov/publications/p544)\n- (d) 合同分期出售时，本条保留在收款年度对各期代表利得或利润的部分计税的可能性。按 §453 先查分期资格、放弃选择、应即时确认的折旧追缴等项目，再按当期收款和毛利比例计算。符合 §453(k)(2)(A) 的市场交易股票、证券，全部付款视同处置年度收取。普通投资者出售上市股票的成交日在 2025 年，约定次年收款也须在 2025 年报告整个利得。[§453](https://uscode.house.gov/us/usc/t26/s453/) · [2025 年 Pub. 537](https://www.irs.gov/publications/p537)\n\n**债务和计价边界。** *Crane* 与 *Tufts* 支持在适用的处置中计入无追索债务，抵押物市价低于债务时仍可计入全部未偿债务。有追索权债务中的债务豁免所得另算。购入时未计入税基的取得债务按规章另查。非现金对价市价属于事实问题。*Burnet v. Logan* 的或有收款权无法可靠计价，法院允许先收回投资。规章将此情形限于罕见、特殊个案。按票据取得对价时还要核实发行价格。缺少估值依据时不宜直接填零。[Crane](https://www.govinfo.gov/app/details/USREPORTS-331/USREPORTS-331-1) · [Tufts](https://www.govinfo.gov/content/pkg/USREPORTS-461/pdf/USREPORTS-461-300.pdf) · [Burnet v. Logan](https://www.govinfo.gov/content/pkg/USREPORTS-283/pdf/USREPORTS-283-404.pdf) · [§1.1001-1(a)、(g)](https://www.ecfr.gov/current/title-26/section-1.1001-1) · [§1.1001-2(a)、(b)](https://www.ecfr.gov/current/title-26/section-1.1001-2)\n\n**有期限的权益。** (e)(1)–(2) 涵盖终身权益、一定年数的财产权益、信托收益权。利得和损失各自剔除依 §§1014、1015、1041 确定且来自整个财产统一税基的那部分。独立购买的成本及其余税基继续采用。(e)(3) 若同一交易把该财产的全部权益转给一个或多个人，则保留上述部分。余留权益或回复权益本身有不同处理。税基沿用的替代财产、转入公司的权益、慈善剩余信托以及按寿命分配的统一税基，另依规章确定。例取转让价格 $10,000 的终身权益，自付成本 $2,500，源自 §1041 的统一税基份额 $4,500。单独出售净利得 $7,500。若为转移全部权益的同一交易且该人的净实现额相同，利得为 $3,000。[§1001(e)](https://uscode.house.gov/us/usc/t26/s1001/) · [§1.1001-1(f)](https://www.ecfr.gov/current/title-26/section-1.1001-1) · [§1.1014-5](https://www.ecfr.gov/current/title-26/section-1.1014-5)\n\n**历史条号差异。** §1.1001-1(f) 列 §§1014、1015、1022，法典现文列 §§1014、1015、1041。法典明列的配偶转让应保留。§1022 的历史情形要查被继承人在 2010 年死亡、遗产执行人有效选择特别结转税基、权益税基来源及权益完整转移例外。财政部在 2017 年修规时指出这类遗产的计价会影响后续年度。用一份列表取代另一份会漏项。[财政部 2017 年修正规章及理由](https://www.irs.gov/irb/2017-07_IRB) · [2010 年特别选择，P.L.111-312 §301(c)](https://www.govinfo.gov/content/pkg/PLAW-111publ312/html/PLAW-111publ312.htm)"
  comparison := "- (a)–(b) 按现金、非现金市价、债务净解除、房产税分摊和销售费用重建实现额，分别结算利得和损失。(b)(1) 要计入依规章视同的买方税款返还。卖方已在以前年度支付并按 §266 资本化的相应金额，适用 §1.1001-1(b)(3) 的例外。\n- (c)–(d) 原模型分为全额确认、按指定金额暂不确认、当期分期款加即时追缴及其他处置。其他处置的确认额保持未知。股权是否出售、合同应收对价、税批、交易费用、特别确认制度与分期资格均须另核。继续持有证券时，超出税基的分配仍可另依 §301(c) 等规定产生利得。初始估值、债务解除所得、洗售、特殊证券、数字资产和或有价款也需要各自规则。\n- (e) 同一交易转移全部权益的例外以及 §§1014、1015、1041 的调整后统一税基份额已入原模型。核定权益是否属于定期权益时，也要考虑转入公司的权益、替代财产税基沿用和按权利期限分配的税基。规章另列 §1022。补充规则 `TaxLaw.CheckFederalUniformBasis.estateSale` 可同时接收历史份额与市场证券事实，覆盖原字段不能单独表达的 §1022 份额及 §453(k)(2)(A) 的约定分期价款。本条在明示前提下可核定其直接计算效果。[§1001](https://uscode.house.gov/us/usc/t26/s1001/) · [§453](https://uscode.house.gov/us/usc/t26/s453/) · [§1.1001-1](https://www.ecfr.gov/current/title-26/section-1.1001-1) · [§1.1014-5](https://www.ecfr.gov/current/title-26/section-1.1014-5)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us1001",
         "TaxLaw.ReviewedAssetsFamily.Sale.proved",
         "TaxLaw.ReviewedAssetsFamily.Sale.receipt_components",
         "TaxLaw.ReviewedAssetsFamily.Sale.origin_components",
         "TaxLaw.ReviewedAssetsFamily.Sale.gain_and_loss_accounts",
         "TaxLaw.ReviewedAssetsFamily.Sale.immediate_or_later_gift",
         "TaxLaw.ReviewedAssetsFamily.Sale.deferred_balance",
         "TaxLaw.ReviewedAssetsFamily.Sale.independent_worksheet",
         "TaxLaw.CheckFederalUniformBasis.supplemental_agrees",
         "TaxLaw.CheckFederalUniformBasis.both_uniform_sources",
         "TaxLaw.CheckFederalUniformBasis.election_requires_2010",
         "TaxLaw.CheckFederalUniformBasis.transferred_whole",
         "TaxLaw.CheckFederalUniformBasis.direct_term_or_entire_property",
         "TaxLaw.CheckFederalUniformBasis.listed_obligation",
         "TaxLaw.CheckFederalUniformBasis.traded_stock_and_deferred_payment"]

private def us1011Opinion : Opinion where
  analyst := "另一位 AI 先复核法源，再重建判断和逐输入计算。审读者曾核过换产和照护抵免的关联问题。数值一致性与日期校验沿用原模型。"
  reading := "**(a) 初始税基与调整。** 无论取得财产的年份，先按 §1012 或适用的 O 分章及 C、K、P 分章确定原始税基，分别依 §1016 加减截至处置日应计的项目。依具体资产查成本、继承、赠与、配偶转移、公司、合伙及资本财产规则。股票应先确定卖出的批次，不能充分辨认时通常按先入先出认定，另有适用平均税基法的例外。拆股、资本返还、洗售递延、§1017 特定债务豁免和折旧等对税基的影响要防止漏算或重复。[§1011](https://uscode.house.gov/us/usc/t26/s1011/) · [§1012](https://uscode.house.gov/us/usc/t26/s1012/) · [§1016](https://uscode.house.gov/us/usc/t26/s1016/) · [§1017](https://uscode.house.gov/us/usc/t26/s1017/) · [§1.1012-1](https://www.ecfr.gov/current/title-26/section-1.1012-1) · [2025 年 Pub. 551](https://www.irs.gov/publications/p551)\n\n**(b) 慈善折价出售。** 1969 年 P.L.91-172 §201(f) 增订，适用于 1969 年 12 月 19 日以后的出售，2025 年同文。若因出售依法可以作 §170 慈善扣除，出售部分的利得税基等于整项财产调整后税基乘实现额，再除以整项财产的公允市价。该比例专用于出售利得。按 §1.1011-2(b) 分配普通与长期资本利得的性质。计算需要正的市价和可核实的估值。保留精确比例到申报舍入环节。[§1011(b) 与生效日](https://uscode.house.gov/us/usc/t26/s1011/) · [§1.1011-2](https://www.ecfr.gov/current/title-26/section-1.1011-2)\n\n**扣除与债务。** 先按 §170 的受赠方、证据、扣除限额等条件判断。允许结转或依法递延的捐赠，即使当年没有实际扣除，仍按规章在出售年度分配。没有可扣金额，也不适用这些例外时，利得按整项调整后税基判断。附债转移须将债务计入对价，即使受让人未承诺清偿。慈善年金可有分期确认利得、存续受领人及终止例外。例取整项市价 $10,000、税基 $4,000、实现额 $3,000，满足 (b) 时利得税基 $1,200，利得 $1,800。若不能作 §170 扣除且没有结转或递延，属于部分赠与的同一低价转让，利得为零、转让人也无损失。[§1.1011-2(a)–(c)](https://www.ecfr.gov/current/title-26/section-1.1011-2) · [§1.1001-1(e)](https://www.ecfr.gov/current/title-26/section-1.1001-1) · [§170](https://uscode.house.gov/us/usc/t26/s170/) · [2025 年 Pub. 526](https://www.irs.gov/publications/p526)"
  comparison := "(a) 对每项单独指定适用的成本或法定税基、§1016 增减额。(b) 对部分出售、部分捐赠，凭当期可扣、合法结转或递延任一项为正判断是否按实现额与整项公允市价之比分配利得税基。计算保留精确分数，损失税基字段本身以美分计。直接计算效果可核清。初始税基、§170 资格及金额、负债、年金安排和其他法定调整均须从交易及凭证核定。对附债捐赠，受让人未承诺清偿也要按规章计入债务。分期收取慈善年金收益的专则须另算。[§1011](https://uscode.house.gov/us/usc/t26/s1011/) · [§1.1011-2](https://www.ecfr.gov/current/title-26/section-1.1011-2)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us1011",
         "TaxLaw.ReviewedAssetsFamily.Sale.proved",
         "TaxLaw.ReviewedAssetsFamily.Sale.receipt_components",
         "TaxLaw.ReviewedAssetsFamily.Sale.origin_components",
         "TaxLaw.ReviewedAssetsFamily.Sale.gain_and_loss_accounts",
         "TaxLaw.ReviewedAssetsFamily.Sale.immediate_or_later_gift",
         "TaxLaw.ReviewedAssetsFamily.Sale.deferred_balance",
         "TaxLaw.ReviewedAssetsFamily.Sale.independent_worksheet"]

private def us1091Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "**适用和例外。** 2025 年按现行 (a)–(f)。纳税人出售或另行处置股票或证券产生本可按 §165 扣除的损失，自该日起往前 30 日至往后 30 日含首尾，购买、在全部损益依法确认的交换中取得、或订立合同或期权以此取得实质相同的证券，按相应匹配量禁止扣除。所得、未实现亏损、购买同一张随即卖出的股份本身，均不足以产生替代头寸。除规章另有规定，买卖股票或证券的合同或期权也在范围内。现金或其他财产交割本身不能免除适用。须按标的、权利、可转换性、各项条款等实质判断，同名、同代码、受相似风险影响等不能单独代替判定。[§1091(a)、(f) 与修法注](https://uscode.house.gov/us/usc/t26/s1091/) · [IRS Publication 550 第 86–88 页](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=86)\n\n§1091(a) 的例外同时要求证券经销商身份和该项损失发生于经销业务日常交易。PL 98-369 §106(b)、(c) 对 1984 年末以后的出售改成这一条件。2025 年版 §1.1091-1(a) 还写着非公司纳税人从事营业的较宽例外。已满足营业标准的自营交易者，仍须依现行法另核经销商身份。适用 §475(a) 确认的损失、§1256(a)(1) 的特定盯市损失依据各自条款另行排除。§860F(d) 的 REMIC 剩余权益在实质相同标的及六个月窗口上另作替代。[26 CFR §1.1091-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1091-1.html) · [§475(d)(1)](https://uscode.house.gov/us/usc/t26/s475/) · [§1256(f)(5)](https://uscode.house.gov/us/usc/t26/s1256/) · [§860F(d)](https://uscode.house.gov/us/usc/t26/s860F/)\n\n**跨账户和顺序。** (b)、(c) 和 §1.1091-1(b)–(f) 要求按亏损处置先后分配。同日先后不明按原购入次序。每次从最早的合格替代购入开始按量匹配。已占用的替代单位不能再抵消另一笔损失。替代数量较少时只有匹配单位被拒，较多时只有匹配单位改税基。同一纳税人普通账户间须合并追踪替代交易，仍按 §1012 对原售出批次分别定基。§6045(g) 的同账户同标的报告限制不缩小纳税人的义务。跨年须保留年界前后记录。IRS 另指出配偶和本人控制的公司购入实质相同证券可能触发禁扣。*McWilliams* 针对夫妻间协调交易确认旧关联人条款的间接交易禁扣。不同纳税人或控制实体的实际后果还须核 §267，尤其 (d)(2) 防止两项救济重复。[§6045(g)](https://uscode.house.gov/us/usc/t26/s6045/) · [§267(a)、(d)](https://uscode.house.gov/us/usc/t26/s267/) · [331 U.S. 694, 697–701](https://www.govinfo.gov/content/pkg/USREPORTS-331/pdf/USREPORTS-331-694.pdf#page=4)\n\n**(d) 税基及持期。** 普通应税账户中，旧证券税基加上替代购入价减出售所得，等于替代成本加分摊的被拒亏损。§1223(3) 接续旧证券持有期。替代股再被卖出，下一次测试须使用调整后的税基。不能将某一批被拒亏损冲减另一批的收益。Rev. Rul. 2008-5 限于本人促使传统或 Roth IRA 购入的情形。损失仍被拒，但本人的 IRA 或 Roth IRA 税基不增加。该裁定没有独立决定账户内部证券的所有其他税务属性，也未裁定 §4975 问题。报表在 Form 8949 的 (f) 栏标 W，(g) 栏填被拒亏损正数。[§1.1091-2](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1091-2.html) · [§1223(3)](https://uscode.house.gov/us/usc/t26/s1223/) · [Rev. Rul. 2008-5 第 4 页](https://www.irs.gov/pub/irs-drop/rr-08-05.pdf#page=4) · [Form 8949 说明](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf)\n\n**(e) 卖空。** 平仓卖空、出售或交换或终止 §1234B(c) 定义的卖出证券期货合约有损失时，前后各 30 日内出售实质相同证券或另建同类空头也受类似限制。通常按交付平仓日确定卖空完成。开仓时已有相同证券或相应取得合同或期权，并且后来用该批证券交付平仓的，按 §1.1091-1(g) 改用开仓日核窗口。IRS 例中 6 月 4 日按 $1,000 买 100 股、10 月 15 日按 $750 卖空、16 日花 $750 买入相同股票、11 月 19 日交旧股平仓。该 $250 损失被拒。只搜平仓日前后会漏掉重买。[§1.1091-1(g)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1091-1.html) · [2025 Publication 550 第 87–88 页](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=87)\n\n**数量反例。** 普通证券每股亏 $10，卖 100 股，窗口内另一账户先买 50 股花 $2,750，再买 25 股花 $1,125。被拒 $750，余 $250 可进入其他损失限额。替代税基为 $3,250 和 $1,375。若第二批由本人安排 Roth IRA 买入，同样被拒 $750，但该 $250 不增加本人 IRA 税基。若第二笔发生于第 31 日，只有第一批被拒 $500。"
  comparison := "`IndependentWash.all_facts` 逐输入核验 `CheckFederalWashes.wash`。独立算式用有序替代量的累计区间与本次被售量的交集，得各笔禁扣额与替代税基。复用已核的匹配条件、优先级和报表格式，覆盖整本账和单独补算前次损失的两种输入。普通账户、本人安排 IRA、+30 与 +31 日、拥有旧股的卖空交付和经销商例都有内核断言。补核 Rev. Proc. 2023-35 §§3–6 的货币市场基金赎回例外，`redemptionOfMoneyMarketFund` 也已排除。此项限 SEC Rule 2a-7 管理的基金。[Rev. Proc. 2023-35](https://www.irs.gov/pub/irs-drop/rp-23-35.pdf#page=7)\n\n**条件和缺项。** 年份指本次处置税年。账户、所有替代交易、跨年先前用量、证券实质相同、本人安排 IRA、此前被拒亏损已入本次税基均依赖账簿确认。重复交易或部分匹配后再出售须先拆批并更新税基。原通用入口没有自动追溯整段历史，亦未独立计算 §1223(3) 持期、§860F(d) 的六个月 REMIC 替代窗口和 §267(d) 其他人的救济。§475、§1256 已排除的盯市损失必须先去掉。配偶与受控公司买入的匹配按 IRS Publication 550，是否适用关联方禁扣及其后续救济要另判。IRA 的空税基输出仅表示纳税人不能把该损失加进退休账户税基。这些事实仍需另行查证。[§1091](https://uscode.house.gov/us/usc/t26/s1091/) · [2025 Publication 550](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=86) · [Rev. Rul. 2008-5](https://www.irs.gov/pub/irs-drop/rr-08-05.pdf#page=4)\n\n**普通证券。** 复算 Publication 550 第 87 页例 1。2024-09-20 花 $5,000 买 100 股，12-13 与 12-20 先后另买 50 股、25 股，2025-01-03 以 $4,000 卖原批。按购入顺序匹配，$750 不得扣除、$250 尚可进入其他损失限额，两替代批税基为 $3,250、$1,375。若后批由本人安排在 IRA 买入，不得扣除的金额不变，不能把后批对应的 $250 加进本人的 IRA 税基。另核配偶、受控企业的 §267 关系及间接转让，(d)(2) 不给已按 §1091 处理的损失重复救济。[§1091(a)–(f)](https://uscode.house.gov/us/usc/t26/s1091/) · [§1.1091-1(b)–(g)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1091-1.html) · [§267(d)](https://uscode.house.gov/us/usc/t26/s267/) · [Rev. Rul. 2008-5，第 4 页](https://www.irs.gov/pub/irs-drop/rr-08-05.pdf#page=4) · [Form 8949 说明，第 10 页 W 码](https://www.irs.gov/pub/irs-prior/i8949--2025.pdf#page=10)\n\n**REMIC 的专项入口。** §860F(d) 将剩余权益视为证券，把 §1091(a)、(e) 的前后各 30 天换为各 6 个月，并将任何 REMIC 的剩余权益及应税抵押贷款池的可比权益视为实质相同，另有规章例外须先排查。`IndependentResidualWash.wash` 只算单一亏售和本人应税账户内一次直接买入。输入同单位、无竞争匹配、旧批持期连续且未作其他调整。2024-07-15 取得，2025-07-15 以每单位 $20 卖出 10 单位，原税基各 $30。2026-01-15 买另一 REMIC 的 4 单位，各 $25。不得扣除 $40，剩 $60，替代单位税基 $35，接续旧持期 365 天。前界 2025-01-15 也包括，早或晚过界一天均无这项禁扣。期限月缺少同一日时，月末及次月首三日保留待核。旧持期单列。提前买入产生的日期重叠，尚需另核合并方法，未把该字段当作最终总持期。[§860F(d)](https://uscode.house.gov/us/usc/t26/s860F/) · [§1223(3)](https://uscode.house.gov/us/usc/t26/s1223/) · [§1.1223-1(d)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1223-1.html) · [2025 Pub. 550，第 86–88 页](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=87)\n\n该补算须先核 §860G(a)(2) 剩余权益和 §7701(i) 可比性质。多笔竞争、关联人后续救济、既往部分匹配后再卖、特殊空头或合约的六个月适用及持期调整链未接入。普通证券年度账簿仍用 `CheckFederalWashes.wash`，不能拿其 30 日窗口直接代算上述 REMIC 交易。"
  outstanding := ["单次 REMIC 剩余权益重购已能核算。关联人救济、竞争匹配、重叠持期、既往调整链及特殊空头合约仍须另核。"]
  lemmas := ["TaxLaw.SectionReviews.us1091",
         "TaxLaw.IndependentWash.all_facts",
         "TaxLaw.IndependentWash.across_accounts",
         "TaxLaw.IndependentWash.retirement_and_overflow",
         "TaxLaw.IndependentWash.short_against_owned_shares",
         "TaxLaw.IndependentWash.trader_and_dealer",
         "TaxLaw.IndependentResidualWash.agrees",
         "TaxLaw.IndependentResidualWash.all_pairs",
         "TaxLaw.IndependentResidualWash.six_month_edges",
         "TaxLaw.IndependentResidualWash.dealer_and_calendar"]

private def us1012Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "**TY2025 成本及例外。** (a) 财产通常以成本定基，含支付的现金、交付的其他财产等应资本化金额。Subchapter O、C、K、P 的特别定基优先，例如遗产、赠与、公司及合伙分配、递延转让。(b) 房地产按 §164(d) 分日归属的不动产税，买方本人负担部分不入取得成本。买方代付或承担卖方负担部分计入成本。已在价款中调整的金额只记一次。$100,000 纯价款外代付卖方 $700、付本方税 $300，无其他调整时税基为 $100,700。[§1012 和修法注](https://uscode.house.gov/us/usc/t26/s1012/) · [26 CFR §1.1012-1(a)、(b)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1012-1.html) · [2025 Publication 551](https://www.irs.gov/pub/irs-prior/p551--2025.pdf)\n\n**(c) 逐账户。** 指定证券在法定日期或其后出售、交换或处置，计算方法逐账户适用。§6045(g)(3) 的日期，普通公司股为 2011-01-01，可平均定基的股票为 2012-01-01，数字资产为 2023-01-01。债券等其他指定证券通常按 2013-01-01 或财政部指定的较晚日期，须核工具类别。经纪人是否必须报告税基，另看取得日期、转入记录等条件。能平均定基的证券按 2012 年前后取得分组。基金或代名持有的经纪人可对有关持有人的相同股票作单一账户选择，合并前后组，被纳入者视为须报告税基的 covered securities。规章还按税基资料完整程度区分。[§6045(g)](https://uscode.house.gov/us/usc/t26/s6045/) · [Form 1099-B 说明](https://www.irs.gov/pub/irs-prior/i1099b--2025.pdf)\n\n股票通常按已充分识别的批次，否则先入先出。识别可凭依法交付的凭证，或向保管人及时具体指定并在合理期间取得书面确认。持续指示、记账式证券、多批同一凭证和同日单张指令多次成交各有规章。合格平均法有账户选择、经纪人默认、撤销及低市价赠与股的特别规则。平均税基不消灭各批持期差异。*Rankin* 说明以日期和成交价等向经纪人指定可以识别保证金账户的股份。*Snyder* 说明只有内心交易意图还不够。两案处理早年税法，2025 年还须满足现行规章。[§1.1012-1(c)、(e)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1012-1.html) · [295 U.S. 123, 128–30](https://www.govinfo.gov/content/pkg/USREPORTS-295/pdf/USREPORTS-295-123.pdf#page=6) · [295 U.S. 134, 137](https://www.govinfo.gov/content/pkg/USREPORTS-295/pdf/USREPORTS-295-134.pdf#page=4)\n\n**(d) 股息再投资计划。** 股息再投于相同股票。规章要求书面计划规定每次股息至少 10% 如此再投资，尚未宣告分红的股票也可能满足。按计划取得或其股息受计划约束的最初购股均纳入。2011 年末后取得且仍持于计划中的股份可用适用基金股份的定基方法。单一账户选择可令较早取得的股份也可用平均法。转到另一账户，以计划内转出前的税基适当调整转移费用。若计划中的两批等量股每股成本 $10、$30，已合法平均定基，转出 5 股并应资本化 $2 费用，则转出股份总成本 $102。另一独立账户的持仓不入平均。[§1.1012-1(e)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1012-1.html)\n\n**新旧时点。** (c)、(d) 依 PL 110-343 §403 和 PL 113-295 §§210、220 的适用期核对。2025 年数字资产处置依钱包或账户、单位识别和转账留存记录。Rev. Proc. 2024-28 对符合其程序的旧全局税基提供分配安全港。Notice 2025-7 允许满足条件的代管交易用本人及时记录或持续指示指定单位。2025 年券商 Form 1099-DA 的收入报告与 2026 年开始的特定税基报告时间另核。[T.D. 10000](https://www.irs.gov/irb/2024-31_IRB) · [Rev. Proc. 2024-28](https://www.irs.gov/pub/irs-drop/rp-24-28.pdf) · [Notice 2025-7](https://www.irs.gov/pub/irs-drop/n-25-07.pdf) · [2025 Form 1099-DA 说明](https://www.irs.gov/pub/irs-prior/i1099da--2025.pdf)"
  comparison := "`IndependentBasis.all_facts` 对首次成本、批次处置和停用平均法作完整返回值核验。用房地产税双方差额、成交数量乘批次总税基再除以数量、书面撤销期限与首次出售日的较早日复算。$100,000 纯价外代付 $700 卖方税及 $300 买方税得 $100,700。两批合格平均股转出 5 股、加 $2 费用得 $102。\n\n**两项金额差异。** 另设 `IndependentBasis.methodRule`，以 `reviewBasis` 传入同一份事实，输出 `Reviewed`，附修法后、规章和原程序的完整结果。`all_methods` 对每笔复算，`single_account_protected` 证明既有有效单一账户选择优先。2011 年直接在 DRIP 内取得、2011 年场外买入而 2013 年才转入计划的两例均可产生 $50 的实现收益差额。其中后一例有规章例 7 列明处理。两项详见 冲突笔记。该补算只调整非基金计划股票。既往扣除或平均法已实际使用的金额、转入时 covered 身份、计划生效日期、书面选择与税基变化须先查证。零散成交、赠与亏损股及数字资产具体识别沿用登记入口的规则。这些证明未独立推导税基替代法、初始资产分类、历史选择的效力及所有经纪人申报义务。[§1012](https://uscode.house.gov/us/usc/t26/s1012/) · [26 CFR §1.1012-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1012-1.html)\n\n**同一年度也有不同日期。** 2025 年 1099-B 说明第 10 页的平均税基段沿用规章的 2010 年底。Pub. 550 第 63、67 页与追溯修正的 §1012(d) 一致，写 2011 年底。纳税人一般规则依修法后日期。对 2011 年取得的普通计划股票，不能只因经纪商采用旧日期就自动并入平均池。另核 §1012(d)(3) 选择、适用的账户划分和历史处理。1099-B 第 9 页的 covered 身份是独立问题，两份说明的差异仍应保留。[§1012(d)](https://uscode.house.gov/us/usc/t26/s1012/) · [2025 Form 1099-B 说明第 9–10 页](https://www.irs.gov/pub/irs-prior/i1099b--2025.pdf#page=10) · [2025 Pub. 550 第 67 页](https://www.irs.gov/pub/irs-prior/p550--2025.pdf#page=67)"
  outstanding := ["2011 年计划股票按修法后日期处理。实际税基仍须核实转入计划时间、单一账户选择、先前采用的计价方法和特殊资产识别。"]
  lemmas := ["TaxLaw.SectionReviews.us1012",
         "TaxLaw.IndependentBasis.all_methods",
         "TaxLaw.IndependentBasis.all_facts",
         "TaxLaw.IndependentBasis.single_account_protected",
         "TaxLaw.IndependentBasis.amended_declared_lots",
         "TaxLaw.IndependentBasis.plan_2011",
         "TaxLaw.IndependentBasis.seller_tax",
         "TaxLaw.IndependentBasis.transfer_charge"]

private def us1212Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "本轮先依法源核对 2025 年损失的去向。审读人先前已核 §§1211、1222，知悉 (a)(1) 旧公司损失与普通净额计算的区别。本稿先于本轮 §1212 程序比对封定。\n\n**(a) 公司。** 2025 年净资本损失用于抵资本利得。普通部分依次回抵前三个税年，不能制造或加大目标年 §172(c) 净营业亏损，且不得回抵到 RIC 或 REIT 年度。未用部分顺次带后五年。外国政府或其分支征收、干预、没收或其他相似剥夺造成的直接损失或 §165(g)(1) 无价值证券损失，合计以本年净资本损失为限，另列为外国征收部分。它排在普通部分之后，无回抵，可带后十年。两者在各目标年均视为短期损失，先用最早可用年度。通常按不计该损失年及以后年度回抵或结转的资本利得净收入逐年消耗。受 NOL 约束没能使用的部分保留。[§1212(a) 及年度注](https://uscode.house.gov/us/usc/t26/s1212/) · [2025 公司 Schedule D 说明](https://www.irs.gov/pub/irs-prior/i1120sd--2025.pdf) · [IRS Publication 542](https://www.irs.gov/publications/p542)\n\nRIC 的 2025 年亏损适用 PL 111-325 §101 以后制度，短期亏损先抵长期利得，长期亏损先抵短期利得。两个剩余净亏各按原期别在下一税年首日发生。适用 (a)(1) 的旧损失带到 RIC 年份，计算 RIC 自身结转时先剔除此项短期损失，衡量旧损失使用时保留适用 (a)(3)(A) 的 RIC 损失。旧规章的 RIC 八年、转为短期等规定须先查产生年份。§§381–384 的合并及股权变动限制另核。[26 CFR §1.1212-1 及历史条款](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1212-1.html) · [PL 111-325](https://www.govinfo.gov/content/pkg/PLAW-111publ325/pdf/PLAW-111publ325.pdf)\n\n**(b) 非公司。** 记 `S`、`L` 为计入本年结转后的短期与长期有符号净额。`D` 为 §1211(b) 可抵普通所得的损失，`T` 为计入 D 后的应税所得，扣除超过总收入的部分按负数保留。`E` 为本年 §151 或替代扣除。依报表取 `U=min(D,max(0,T+D+E))` 视同短期利得。则次年短期损失为 `max(0,−(S+U)−max(0,L))`，长期损失为 `max(0,−L−max(0,S+U))`。未用可继续按年转，保留原期别。持有 §1256 合约时先核 (c)。当年 1040 Schedule D 的结转表用于 **2024 转入 2025**。2025 转出时，§151(d)(5)(C) 新增的长者扣除如已用于减少 T，须核该条加回。遗产或信托使用 Form 1041 的第 21 行免税额。夫妻分别持有的损失、有配偶去世、最后一年遗产分配等须另核归属。[§1211](https://uscode.house.gov/us/usc/t26/s1211/) · [§151(d)(5)](https://uscode.house.gov/us/usc/t26/s151/) · [个人 Schedule D](https://www.irs.gov/pub/irs-prior/i1040sd--2025.pdf#page=10) · [信托及遗产结转表](https://www.irs.gov/pub/irs-prior/i1041sd--2025.pdf#page=11)\n\n**(c) §1256 合约损失。** 有效选择的非公司纳税人可以回抵前三个税年，遗产、信托排除。可供回抵额比较两项，取较低数。一项是只计 §1256 合约得出的净资本损失，另一项是未实行回抵本可带后的两期损失之和。Form 6781 将第一数列为有关损失超过有关利得与 $3,000（已婚分报 $1,500）之和的部分。最早年先用，各年受合约自身净利得、全部资本利得净额及不产生或增加 NOL 的可用额共同限制。以前年度的利得不预扣本损失年或后来的 §1256 净损失。实际用额在目标年作 40% 短期、60% 长期损失。在损失年视同两项对应利得，重算 (b) 的结转。剩余结转在归属范围内保留 §1256 来源。[Form 6781 说明](https://www.irs.gov/pub/irs-prior/f6781--2025.pdf#page=3) · [IRS Publication 550](https://www.irs.gov/publications/p550)\n\n**边例。** 单身者短期亏 $1,000、长期亏 $4,000、D 为 $3,000、T 为 −$2,400、无 E，已使用 $600，次年结转短期 $400、长期 $4,000。若另一人相同 T 由扣除 $6,000 的 §151 长者扣除后得到，U 则为 $3,000，次年仅余长期 $2,000。公司当年普通损失 $80、外国征收损失 $20，回抵年度大幅获利仍不能把该 $20 一并回抵。"
  comparison := "`IndependentCarry.all_books` 对公司和非公司全部返回值核验。按总净亏先分配短期亏损，余额即长期。另用 `D−max(0,−T−E)` 截至最低零计算当期已吸收额。§1256 可回抵额度重新按可带后总数和合约单算亏损比较。公司部分另留外国征收额度，并用已证的逐年使用顺序和期限。保留混合账簿需另核来源的返回值。年龄扣除改变结转、RIC 和外国征收数额均通过算例。\n\n**条件和缺项。** §1256 有效选择和余损来源、收入及税年归属、企业状态、NOL 上限、受让公司可用额仍需先核。原通用输入未单列 S 公司年份。普通 C 公司损失的结转遇 S 公司年份，须依 §1371(b) 另判容量，同时计算经过年数。S 公司内含利得税另有 §1374(b)(2) 对 C 年度结转损失的规则。个人跨年按法定 §151 加回，逐年抵扣的税表舍入另核。2025 版 1040 Schedule D 的表供 2024 转入 2025 使用。[§1212](https://uscode.house.gov/us/usc/t26/s1212/) · [§1371(b)](https://uscode.house.gov/us/usc/t26/s1371/) · [§1374(b)](https://uscode.house.gov/us/usc/t26/s1374/)\n\n**跨 S 年的 C 年资本损失。** §1371(b) 通常禁止把 C 年损失用于 S 年，也不从 S 年新生公司级结转，但 S 年会耗用期限。§1374(b)(2) 对内含利得税保留例外。按 C 公司损失规则，普通部分先用，回抵 3 年、带后 5 年。外国征收部分后用，不回抵、带后 10 年，须先按 §1212(a)(2) 认定直接损失或 §165(g)(1) 证券无价值等条件。[§1212(a)](https://uscode.house.gov/us/usc/t26/s1212/) · [§1371(b)](https://uscode.house.gov/us/usc/t26/s1371/) · [§1374(b)、(d)](https://uscode.house.gov/us/usc/t26/s1374/) · [2025 公司 Schedule D 说明，第 2、5 页](https://www.irs.gov/pub/irs-prior/i1120sd--2025.pdf#page=2)\n\n`IndependentSYearCarry.carry` 限同一 C 年的期初可用余额、连续完整历年、一次转成 S、一个资产组，金额为整美元，另无 NOL 和竞争性损失。按 1120-S Schedule D 第 16–18 行和 B 第 8 行三项取低，将第 16 行中的资本净利得同比例缩小，再套旧损及其他限额。§1.1374-2(e) 例的 $20,000 由 $15,000 普通和 $5,000 资本组成，实际认列 $9,600，内含资本只占 $2,400。把年份改为 2025，另加 2020 年尚余普通资本损失 $5,000、2021 年转为 S。第 19 行可用 $2,400，无抵免时税额 $1,512。其余 旧损 $2,600在第五年末到期。若 $20,000 全属普通项，旧损全过期，税额 $2,016。第 16 行超第 17 行形成的 $10,400 属内含利得，和旧损分别追踪，后年还要重新核确认期。[§1.1374-2(a)–(e)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1374-2.html) · [§1.1374-5](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol13/xhtml/CFR-2025-title26-vol13-sec1-1374-5.html) · [2025 年 Schedule D (1120-S) 第 2 页](https://www.irs.gov/pub/irs-prior/f1120ssd--2025.pdf#page=2) · [说明第 7 页](https://www.irs.gov/pub/irs-prior/i1120ssd--2025.pdf#page=7)\n\n第 16 或第 18 行为零时容量为零，年数照走。普通部分第 5 年、外国征收部分第 10 年未用额记为到期，已过期仍有余额要求查账。若第 16 行内资本净利得 $5,000、普通净损失 $1,000，第 18 行为 $4,000，旧损余额 $5,000，税额降至零与旧损实际消耗额可能不同，返回待核。若另有确定的 $4,000 限额，则用 $4,000，第五年末另 $1,000 到期。比例分摊产生影响结果的零星金额时亦待核。复用输出 `scheduleD.usedNOL` 在本专项表示第 19 行资本损失。多资产组、受让税基、分期收款、竞争损失、§383 限额来源和抵免资格尚须先核。\n\n**§1256 的另一项实测。** 2025 合约净损失 $2,500，另有短期损失 $10,000，带后空间充足。Form 6781 第 3 页先按单独合约净损失减 $3,000（已婚分报 $1,500），可选回抵上限分别为零、$1,000。是否有效选择、前三年实际容量及混合余损的来源仍需另判。[§1212(c)](https://uscode.house.gov/us/usc/t26/s1212/) · [2025 Form 6781 说明，第 3 页](https://www.irs.gov/pub/irs-prior/f6781--2025.pdf#page=3)"
  outstanding := ["已能计算单一资产组、单一来源年度的 S 年容量。多组资产或账簿、竞争性损失、外国征收损失资格和递延情形仍须核定。"]
  lemmas := ["TaxLaw.SectionReviews.us1212",
         "TaxLaw.IndependentCarry.all_books",
         "TaxLaw.IndependentCarry.corporate_before_after",
         "TaxLaw.IndependentCarry.eligible_1256",
         "TaxLaw.IndependentCarry.signed_income",
         "TaxLaw.IndependentCarry.zero_and_senior",
         "TaxLaw.IndependentCarry.foreign_loss_and_fund",
         "TaxLaw.IndependentSYearCarry.agrees",
         "TaxLaw.IndependentSYearCarry.all_years",
         "TaxLaw.IndependentSYearCarry.ratable_limit",
         "TaxLaw.IndependentSYearCarry.fifth_year_and_proration",
         "TaxLaw.IndependentSYearCarry.elapsed_years",
         "TaxLaw.IndependentSYearCarry.zero_capacity",
         "TaxLaw.IndependentSYearCarry.netting_and_zero"]

private def us151Opinion : Opinion where
  analyst := "先由另一位 AI 审读者根据官方法源写下整条解释，然后对照原实现。原计算和对照公式由不同的 AI 编写。"
  reading := "审读时已知长者扣除影响 §1212 的跨年余额，并在个人税材料中见过年龄与申报身份的输入。本稿以 2025 年度法条及税表为依据，先于本轮该条程序比对封定。\n\n**普通免税额。** (a)–(c)、(e) 针对个人。本人、符合条件的配偶、每名 §152 被抚养人各核资格及报税表上的识别号。未联报时，额外配偶免税额要求配偶在本税年开始的日历年没有毛收入且不能作为另一纳税人的被抚养人。联报两个人各按本人处理。(d)(1)–(4) 原有 $2,000、通胀调整、本人可被他人申领及随收入逐级缩减的规则。(d)(5)(A) 对 2017 年后开始的税年直接取 $0。PL 119-21 §70103 删除终期，并从 2024 年后开始的税年另增 (C) 长者扣除。(d)(3) 所引旧 §68(b) 的门槛不参与 2025 年金额。(d)(3)(C)、(5)(B) 保留其他条文判定可否申领时需要的资格。比如 2025 年一般合格亲属的毛收入须低于 $5,200。不能用 $0 替代这项门槛。[§151 及生效注](https://uscode.house.gov/us/usc/t26/s151/) · [§152](https://uscode.house.gov/us/usc/t26/s152/) · [Rev. Proc. 2024-40 §2.24](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=14)\n\n**长者。** (d)(5)(C) 适用于 2025–2028 年开始的税年。对纳税人本人、在联报时对其配偶分别核对年龄和社会保障号码。税年结束前须满 65 岁，完整 2025 历年对应 1961 年 1 月 2 日前出生。年中死亡等短年须另核截止日。每位申领人须在该年税表填其符合 §24(h)(7)(B) 的 SSN，包括身份或就业授权及申报期限前签发等条件。一方号码合格不能代替另一方。依 §7703 被视为已婚者须联报。法院判令离婚、依法分居、配偶当年死亡及 (b) 抚养子女分开居住等情形分别核身份。适用 (b) 须分报，合格子女主要居所超过半年，承担家庭维持成本过半，配偶最后六个月不属该家庭。长者扣除可与标准扣除或分项扣除并用，有资格主张受抚养人免税额不使受抚养长者在扶养人税表上取得此项扣除。[§24(h)(7)](https://uscode.house.gov/us/usc/t26/s24/) · [§7703](https://uscode.house.gov/us/usc/t26/s7703/) · [2025 Form 1040 说明](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf) · [IRS Publication 554](https://www.irs.gov/publications/p554)\n\n**计算。** 合格人数乘以 `max(0, 6000 − 0.06 × max(0, MAGI − 阈值))`。单独申报适用者阈值 $75,000，联报 $150,000。相应在 $175,000、$250,000 归零。联报 MAGI $200,000，双方合格得 $6,000，只有一方合格得 $3,000。两人分别按同一 MAGI 扣减。\n\n**跨境金额。** 法条规定在 AGI 上加回 §§911、931、933 排除额。2025 Schedule 1-A 第 2 行指向波多黎各排除、美属萨摩亚 Form 4563 第 15 行和境外 Form 2555 第 45、50 行。第 45 行是扣掉归属费用后的净额。第 50 行可能是 §911(c)(4) 自雇住房扣除以及上年带入部分。遇到这两项需分别计算法条字面与实际报表。假定一名合格长者 AGI $75,000，境外住房扣除 $10,000 且没有排除额，依排除额文字可得 $6,000，依报表得 $5,400。此处为识别计算差别的条件例。§1212(b)(2) 要用实际获准的 §151 扣除计算可转资本亏损。[2025 Schedule 1-A 第 I、V 部](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf) · [2025 Form 2555 第 VII、IX 部](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3) · [§911(c)(4)、(d)(6)](https://uscode.house.gov/us/usc/t26/s911/) · [§1212(b)](https://uscode.house.gov/us/usc/t26/s1212/)"
  comparison := "`IndependentSenior.all_people` 对个人身份、金额及资料不足的全部输出核验。把每人扣除写成距归零点的收入差乘 6%，收入差限在 $0 至 $100,000。联报分别验号。税年末翌日为第 65 个生日符合年龄，晚一日不符。识别号“按期”须依第 24 条及 IRS 定义确认在到期日之前签发，含延期。普通免税额归零，成员标记供其他条款查用。[§151](https://uscode.house.gov/us/usc/t26/s151/) · [IRS Publication 554](https://www.irs.gov/publications/p554)\n\n**条件和缺项。** 有效联报、婚姻与居住、非居民的适用约定、依 §152 已判资格、死亡日、证件和收入分类仍为外部事实。登记入口按 §911 毛排除额计算，并注明 Schedule 1-A 的差异。`IndependentSenior.identical_amounts` 核定两口径同额的完整条件。举例同一人可得 $6,000 或 $5,400，具体见 冲突笔记。此处金额为取整前值，申报舍入后较小差额可能消失。[2025 Schedule 1-A](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf)\n\n**按 2025 原表复算。** 第 2b、2c 行分别取 Form 2555 第 45、50 行，第 2d 行取 Form 4563 第 15 行。第 45 行等于 43 减 44，因此工作表 MAGI 减按 §911 毛排除额直读的 MAGI 恰为第 50 行减第 44 行。例取单身长者，1040 第 11b 行为 $75,000，仅第 50 行有已核实的 $10,000 住房扣除。法条直读为 $6,000，照表为 $5,400。此差额不能视作选项。第 44 行大于第 43 行时补核原表。[§911(a)、(c)(4)](https://uscode.house.gov/us/usc/t26/s911/) · [Form 2555 第 3 页](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3) · [Schedule 1-A 第 1 页](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf)\n\n采用整美元申报，先取整第 34 行 6% 减额，再算第 35 行每人余额。两位合资格长者合报，MAGI $150,009 时第 34、35、37 行分别为 $1、$5,999、$11,998。$150,025 时依次为 $2、$5,998、$11,996。未取整的家庭合计分别为 $11,998.92、$11,997。[第 31–37 行](https://www.irs.gov/pub/irs-prior/f1040s1a--2025.pdf#page=2) · [1040 取整说明](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=23)"
  outstanding := ["§911 的毛收入排除额与 Schedule 1-A 加回口径仍有冲突，已分别计算。没有境外项目的两人取整次序已核清。"]
  lemmas := ["TaxLaw.SectionReviews.us151",
         "TaxLaw.IndependentSenior.all_people",
         "TaxLaw.IndependentSenior.identical_amounts",
         "TaxLaw.IndependentSenior.housing_only",
         "TaxLaw.IndependentFederalAlternatives.agreeSenior",
         "TaxLaw.IndependentFederalAlternatives.senior_agrees",
         "TaxLaw.IndependentFederalAlternatives.reconciliation",
         "TaxLaw.IndependentFederalAlternatives.cut_by_remainder",
         "TaxLaw.IndependentFederalAlternatives.housing_and_rounding"]

private def us221Opinion : Opinion where
  analyst := "另一位 AI 此前核过 §221 的境外所得、§7503 的合报退税期限和 §7806 的个别转引。本次按法源写出整条的解释，再对照原有实现。 在与其他项目对照时，由另一位 AI 查明取整边界。联算现与本条共用扣除金额公式，证明按修正后的口径重验。"
  reading := "(a)、(c)、(e)(2)–(3) 个人本年实际支付合格教育贷款的利息可作所得调整。须有法定偿息义务，他人代偿可视为借款人支付。实际支付的自愿利息、符合规定的发放费、资本化利息或原始发行折价按支付和分配规则处理。仅有记账或应付金额须另核。依 §7703 年末属已婚须合报。其他纳税人在本人的税年开始所在历年开始的税年获准按 §151 就本人作扣除，排除本人。§151(d)(5)(B) 要求在此忽略个人免税额归零。2025 年 1040 指示检查本人和合报配偶有无被他人作为受抚养人申报。联报共用一个上限。[法典及沿革](https://uscode.house.gov/us/usc/t26/s221/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partVII-sec221.htm) · [条例 §1.221-1](https://www.ecfr.gov/current/title-26/section-1.221-1) · [§151(d)(5)](https://uscode.house.gov/us/usc/t26/s151/) · [1040 说明第 98 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=98)\n\n(d) 逐笔核订债务用途。借款须专供借款时的本人、配偶或受抚养人的合格高教费用。此处 §152 略去 (b)(1)、(b)(2) 和 (d)(1)(B)，仍有其他条件。费用须在举债前后合理期间内支付或发生，教育须发生在就读者符合 §25A(b)(3) 的期间，含相应项目就读资格和至少半日制学业负荷。联邦高教贷款计划或符合开学前 90 日至学期结束后 90 日拨款等条件的，可直接认定时间合理，否则看具体事实。可用债务专门再融资或合并本人合格债务。关联人债权（§267(b)、§707(b)(1)）及 §72(p)(4)、(5) 的雇主计划或合同贷款排除。[条例 §1.221-1(e)](https://www.ecfr.gov/current/title-26/section-1.221-1) · [§25A(b)(3)、(f)(2)](https://uscode.house.gov/us/usc/t26/s25A/) · [§152](https://uscode.house.gov/us/usc/t26/s152/)\n\n(d)(2) 就学成本采用 1997-08-04 当时《高等教育法》第 472 节。合资格机构包括 §25A(f)(2) 所列机构，并扩及提供实习或住院培训、可获取高等教育机构、医院或提供研究生培训的医疗机构授予学位或证书的机构。成本剔除已据 §§127、135、529、530 排除的有关费用及 §25A(g)(2) 的免税奖助等，同一笔只减一次。[IRS Pub. 970 第 30–33 页](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=30)\n\n(e)(1) 先剔除依据其他本章条款可扣的利息和因雇主代偿而可据 §127 排除的同一金额。再就本人贷款对本年有资格按 §529(c)(9) 免税的分配，扣减假如没有该项优惠本应计入总所得的部分，最低为零。§529(c)(9) 适用于指定受益人及其兄弟姐妹，按借款人累计上限 10,000 美元。该扣减在 2,500 美元上限和收入递减之前。P.L. 116-94 第 O 部第 302 节明定这次修法适用于 2018 年底以后的分配。雇主代偿规则亦在 2025 年有效。[2019 年立法原件](https://www.govinfo.gov/content/pkg/PLAW-116publ94/pdf/PLAW-116publ94.pdf#page=644) · [§529(c)(3)、(9)](https://uscode.house.gov/us/usc/t26/s529/) · [§127](https://uscode.house.gov/us/usc/t26/s127/)\n\n**529 分配用于还本金时，法条和表格说明的范围有差别。** §529(c)(9) 明列本金和利息。§221(e)(1) 及其原制定法按该款因本人贷款而免税的收益额减少扣除。1040 说明和 Pub. 970 只明列用来付学贷利息而免税的收益额。设本人分别有两笔合格贷款，自付第一笔利息 2,000 美元。合格 529 分配 1,000 美元，其中 200 属免税收益，只归还当时无未付利息的第二笔贷款本金。其他条件齐备且收入低于递减起点。按法条直读可扣 1,800 美元，只减说明列举的付息收益则可扣 2,000 美元。未查得 IRS 明准对只还本金的分配采用较高扣除的专门例示。实际办理应核还本付息分配和可归属的免税收益。[1040 说明](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=98) · [Pub. 970 第 33 页](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=33) · [第 50 页](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=50)\n\n(b)、(f) 对净利息取至多 2,500 美元。MAGI 依 §§86、135、137、219、469 处理后，忽略本条及 §§85(c)、911、931、933。§85(c) 的失业补偿特例限 2020 年。适用外国或属地排除者用 IRS Pub. 970 工作表 4-1，对外国项目加回 Form 2555 第 45、50 行。§221(f) 自 2002 年后按 §1(f)(3) 以 2001 年为基准调高法定起点，向下取 5,000 美元倍数。2025 年非合报在 85,000–100,000、合报在 170,000–200,000 间按超出起点的比例递减，起点全额、终点零。合资格遗属用非合报档。缴息 2,750、合报 MAGI 185,000 美元时扣 1,250。工作表步骤先对减幅比例至少保留三位小数，并在 1 处封顶。[Rev. Proc. 2024-40 §2.30](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=16) · [工作表 4-1](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=35) · [Form 2555 第 3 页](https://www.irs.gov/pub/irs-prior/f2555--2025.pdf#page=3)"
  comparison := "**合格贷款及还款额。** `TaxLaw.IndependentLoan.educationInterest` 沿用原 `Borrower` 输入，包括 §7703 家庭记录、申报身份、他人是否依法实际申报本人或合报配偶、贷款及所有初始教育费用、个人 IRA 明细和计算 MAGI 所需的所得。§25A、§152、关联人、雇主计划、计税期间、就学成本、代付利息和 529 免税收益等须事先核实。旧字段 `dependentUnder221d3` 表示 §221(d)(4) 特别定义的受抚养人。合报入参属于同一申报单位。费用、免税奖助与贷款还款逐项分配、去重。[§221](https://uscode.house.gov/us/usc/t26/s221/) · [§529(c)(9)](https://uscode.house.gov/us/usc/t26/s529/)\n\n原 `studentInterest` 只接受有偿息法律义务的账户，已能对这类账户核算本年只还本金、没付利息的情形。收到用于偿还本人免息贷款本金的 529 分配时，旧入口会同时跳过该账户合法免税的还款收益。新入口把合格债务与付息义务分开，依原费用、用途、时间和债权人核查债务，再将两组互斥账户的有关收益合算。有免税还款收益但贷款来源或时间证据不足，转为待核。没有这类补充账户时，`preserves_prior_run` 证明完整返回值与旧入口一致。本人没有借款义务、只是替他人付钱的项目不得作为本人的贷款输入。[制定法第 O 部第 302 节](https://www.govinfo.gov/content/pkg/PLAW-116publ94/pdf/PLAW-116publ94.pdf#page=644) · [条例 §1.221-1(b)、(e)](https://www.ecfr.gov/current/title-26/section-1.221-1)\n\n具体现实背景是州政府也有免息助学计划。以依法合格的两笔本人贷款为例，两笔对应不同就学期，MAGI 为 60,000 美元。第一笔自付 2,000 利息。第二笔为 3,000 的免息贷款，529 分配仅偿还其中 1,000 本金，200 属免税收益，已按 §529 核清资格、限额和收益分摊。旧入口扣 2,000，新入口按法条直读扣 1,800。第二笔若属平时有偿息义务而本年只还本金，两入口均扣 1,800。`section529_principal` 复验这两个界点。两笔模拟数独立于州项目，具体项目是否合格仍须查贷款文件。1040 和 Pub. 970 仅明列因支付利息而免税的收益额，未明准本金还款收益可免冲减。[麻州免息助学贷款计划](https://www.mass.gov/info-details/massachusetts-no-interest-loan-program) · [1040 说明第 98 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=98) · [Pub. 970 第 33 页](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=33)\n\n公开项目交叉复算暴露了旧算法的半美元边界。26 CFR §301.6102-1(c) 区分报送金额与计算该金额所用的中间项目。§301.6313-1 对支付税款规定半美分的取舍，计算税款时仍计入不足一分的部分。2025 年 Pub. 970 工作表 4-1 第 12 行要求比率至少三位小数，第 13 行求削减额，第 14 行相减后转列 Schedule 1 第 21 行。本次采用**精确比率、整美元申报**。在利息、其他项目和修改后收入均以整美元输入的前提下，最终扣除额取最近整美元，恰半美元向上。表格也允许选用三位小数的比率，取整差额或税额须按所选精度复算。[IRC §221(b)](https://uscode.house.gov/us/usc/t26/s221/) · [Pub. 970 第 35 页](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=35) · [2025 年 1040 说明第 23 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=23) · [26 CFR §301.6102-1(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6102-1.pdf#page=2) · [26 CFR §301.6313-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol20/pdf/CFR-2025-title26-vol20-sec301-6312-1.pdf#page=2)\n\n`TaxLaw.IndependentLoan.educationInterest` 沿用原债务与家庭事实，包括 §529 合格还本或付息所对应的免税收益及无利息义务的贷款。`new_rule_agrees` 给出所有输入的复算结果，`household_amount` 把金额与家庭结算的计算函数相接。上游 `A.studentLoanCore` 先取整削减额。`exact_half_only` 证明只要精确的剩余扣除金额恰好落在半美元处，新旧取整法便恰差一美元。其他值完全相同。\n\n单身、净合格利息 2,500 美元、修改后收入 85,003 美元，削减 0.50 美元，保留 2,499.50 美元，整美元申报 2,500 美元。相同家庭收入改为 99,997 美元，利息 2,499 与 2,500 分别保留 0.4998 与 0.5000 美元，应报 0 与 1 美元。`half_dollar_boundaries` 和 `preserve_fractional_cents` 验证了半美元、合报和分以下精度。\n\n**还款范围的结论。** §221(e)(1) 直接引用整项 §529(c)(9)，后者同时列还本和付息。先按每位借款人核实 $10,000 累计限额以及实际享受免税的收益，不能把整笔还款从利息扣除中减掉。IRS 说明只列付息，未授权忽略归还本金的免税收益。本项目按法条计算。本人有合格利息 $2,000，另一笔合格债务只还本金、其中有 $200 免税收益，低于递减起点时扣 $1,800。只冲减付息收益会得到 $2,000，这是用来量化指引遗漏的数值。若 $200 收益中 $120 还本、$80 付息，两列分别为 $1,800 和 $1,920。无法拆分时补充入口要求补证。该结论限于已核定债务归属和免税收益后的直接效果，实际申报须留存分配明细。[§221(e)](https://uscode.house.gov/us/usc/t26/s221/) · [§529(c)(9)](https://uscode.house.gov/us/usc/t26/s529/) · [1040 说明第 98 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=98) · [Pub. 970 第 33、50 页](https://www.irs.gov/pub/irs-prior/p970--2025.pdf#page=33)\n\n工资 $85,005 的查表差额不涉及 §529。第 7 行可保留三位或更多小数。按精确比例，保留美分与整美元的应税所得分别为 $66,749.83 与 $66,750，查表税额为 $9,594 与 $9,605。三位小数时两者同为 $9,594。[2025 工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=99) · [税表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=76)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us221",
         "TaxLaw.IndependentLoan.new_rule_agrees",
         "TaxLaw.IndependentLoan.prior_rule_agrees",
         "TaxLaw.IndependentLoan.preserves_prior_run",
         "TaxLaw.IndependentLoan.section529_principal",
         "TaxLaw.IndependentLoan.unknown_principal_status",
         "TaxLaw.IndependentLoan.earlier_rounding",
         "TaxLaw.IndependentLoan.exact_half_only",
         "TaxLaw.IndependentLoan.household_amount",
         "TaxLaw.IndependentLoan.preserve_fractional_cents",
         "TaxLaw.IndependentLoan.half_dollar_boundaries",
         "TaxLaw.ReturnRounding.borrower_half_dollar",
         "TaxLaw.ReturnRounding.borrower_exact_ratio",
         "TaxLaw.IndependentFederalAlternatives.agreeLoan",
         "TaxLaw.IndependentFederalAlternatives.loan_agrees",
         "TaxLaw.IndependentFederalAlternatives.split_exact",
         "TaxLaw.IndependentFederalAlternatives.principal_and_interest"]

private def us7503Opinion : Opinion where
  analyst := "另一位 AI 此前核过 §221 的境外所得、§7503 的合报退税期限和 §7806 的个别转引。本次按法源写出整条的解释，再对照原有实现。"
  reading := "1954 年制定，1976 年删去代理人用语。2024 年版与现行文字相同。依据国内税收法律要求在指定日之前或指定期间内采取的行为，先取所有适用的授权延期后的最后一日。该日若为周六、周日或法定假日，接续假日逐日跳过，在首个非假日平日办理仍为及时。包括纳税人申报、缴款、请求退税或起诉及税务机关发通知、评税和征收等。邮寄视同提交日、灾害延期、可退税回溯期间和其他特别时点须按其法条另核。[§7503](https://uscode.house.gov/us/usc/t26/s7503/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap77-sec7503.htm) · [条例 §301.7503-1](https://www.ecfr.gov/current/title-26/section-301.7503-1)\n\n全部情形均计哥伦比亚特区法定假日，含法定补假及符合规定的总统指定节日、就职日。在特区外、国内税收辖区内的财政部长办事处或美国政府机关依法办理的，还计该办公室所在州全州假日。条例增列美国领地、属地相应办公室所在地区的普遍法定假日。居民个人可依法在本地交所得税表，Rev. Rul. 2015-13 在其事例中即使邮寄也适用州假日。须向外州办理的预估税期款和联邦税存缴各按办理机构及具体规则。单纯地方休假或私人机构停业不足以认定全州假日。[特区法典 §28-2701](https://code.dccouncil.gov/us/dc/council/code/sections/28-2701) · [Revenue Ruling 2015-13](https://www.irs.gov/pub/irs-drop/rr-15-13.pdf#page=4) · [2025 年 IRS Pub. 509](https://www.irs.gov/pub/irs-prior/p509--2025.pdf#page=3)\n\n历年制 S 公司 2025 税年申报期限原为 2026-03-15，星期日，通常顺至 03-16。P.L. 119-21 §70302(f)(1) 的两项选择分别取 2026-07-04 或 07-03，因周末及补假均顺至 07-06。另受独立的 §6511 期限约束时须取较早期限。既有授权延长期间应自法定原期按其依据计算，再对延后的最后一日作本条判断。[2025 年 Form 1120-S](https://www.irs.gov/pub/irs-prior/i1120s--2025.pdf#page=3) · [Rev. Proc. 2025-28](https://www.irs.gov/irb/2025-38_IRB)"
  comparison := "`TaxLaw.IndependentDeadlines.deadline_agrees` 核对 `TaxLaw.CheckLastDay.deadline`。适用行为、经合法延期的最后一日和各必要节假日已确定时，按顺序取首个合法平日，核对实际完成是否及时。双方日期或有效假日有误时返回待核。原实现最多向后搜索 31 天，找不到合法平日时仅能返回待核。这个上限属于程序的查询范围。州假日清单须符合办理地点规则，领地或属地联邦机关的全境假日可用 `officeCalendar` 启用。在特定州可选择本地交表的个人即使邮寄亦可能适用本州假日。其他付款、预估税、储税及期间起点须各自确定。已核对 2026 年两项研发费用选择顺延至 7 月 6 日，以及 2016 年麻州居民所得税表与预估税期限分别为 4 月 19 日和 18 日。[条例 §301.7503-1](https://www.ecfr.gov/current/title-26/section-301.7503-1) · [Rev. Rul. 2015-13](https://www.irs.gov/pub/irs-drop/rr-15-13.pdf#page=5) · [Rev. Proc. 2025-28](https://www.irs.gov/irb/2025-38_IRB)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us7503",
         "TaxLaw.IndependentDeadlines.deadline_agrees",
         "TaxLaw.IndependentDeadlines.july_elections",
         "TaxLaw.IndependentDeadlines.return_and_estimate",
         "TaxLaw.IndependentDeadlines.possession_office"]

private def us7806Opinion : Opinion where
  analyst := "另一位 AI 此前核过 §221 的境外所得、§7503 的合报退税期限和 §7806 的个别转引。本次按法源写出整条的解释，再对照原有实现。"
  reading := "1954 年制定，2024 年版及现行文字相同。(a) 在第 26 编中，使用 see 引向本编其他位置或其他法律的交叉引文只供查阅，该引用本身无法律效力。被指法条的独立效力、同句载有的实质命令须另读。非此类的定义援引或明令适用另一款等，须按其内容判断。[§7806](https://uscode.house.gov/us/usc/t26/s7806/) · [2024 年版](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap80-subchapA-sec7806.htm)\n\n(b) 不得因任何条款或部分在编内所处的位置或分组推断、暗示或推定其立法解释。目录、引文表和类似提纲、分析、说明文字无法律效力。1954-08-16 制定法在成为法律以前各印本所附旁注与辅助表，也受前句规则约束。例如不能单凭 §4971 编在其他消费税之下，就认定其征收款具有破产法规定的消费税优先权。作为法条正文的实质税率、计算表等仍须查具体规则。[§7806(b) 及编校注](https://uscode.house.gov/us/usc/t26/s7806/) · [Reorganized CF&I，第 223 页](https://www.govinfo.gov/content/pkg/USREPORTS-518/pdf/USREPORTS-518-213.pdf#page=11)"
  comparison := "`TaxLaw.IndependentDeadlines.construction_agrees` 覆盖全部 13 类材料。两类 see 转引仅供查阅。两类编排因素禁止据此推断。七类目录、说明和 1954 年法案制定前印本的旁注及辅助表无法律效力。其他援引与被引法本身交由其他规则解释。该分类表述了完整直接效果。须先识别句中 see 所引的地址和任何独立实质命令。无法仅靠字词出现、章节位置或材料名称代替这一步。[§7806](https://uscode.house.gov/us/usc/t26/s7806/)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us7806",
         "TaxLaw.IndependentDeadlines.construction_agrees"]

private def us2Opinion : Opinion where
  analyst := "另一位 AI 先根据法源写下判断，再重建公式。审读者此前审读过 §7703、§129 和分居家庭算例，熟悉部分申报身份条件和年度金额。"
  reading := "**年度。** 本条最后一次修正为 P.L.109-135 §412(a)，改正 (b)(2)(C) 对非居民配偶的转引。与 P.L.108-311 的有关变动同样适用于 2004 年后开始的税年。§151(d)(5)(B) 使 2025 年个人免税额归零不妨碍判断扣除资格。[§2 正文与沿革](https://uscode.house.gov/us/usc/t26/s2/) · [§151](https://uscode.house.gov/us/usc/t26/s151/)\n\n**(a) 合资格生存配偶。** 适用 §1 税率时，须满足以下全部条件。\n\n- 配偶在之前紧挨着的两个纳税年度之一死亡。普通日历年度申报人 2025 年看 2023 或 2024 年。核定死亡年度依 §6013 可以合报，判断时忽略 (a)(3) 的死亡代表人手续。实际是否合报不影响此项。该配偶死亡后至本税年末始终未再婚。曾再婚后再离婚也会失去就这位死者取得的资格。\n- 申报人在自己家中为符合条件的子女提供全税年的主要居所，并承担该家庭全年维持费的逾半数。亲生、继子女、依法收养或合法安置待收养的子女在内。寄养关系本身不足。判断受扶养子女及 §151 资格时，忽略 §152(b)(1)、(b)(2)、(d)(1)(B)。故申报人可被他人申索、子女合报或达到 2025 年 $5,200 毛收入门槛这三种情况本身不排除资格。出生、死亡、收养或合法安置当年按适用部分计全期，暂时离家和被绑架有专则。\n- 若死者因 §112 战区服役处于 §6013(f)(3) 的失踪状态并持续至法定日期，为 (a)(1)(A) 取较早的日期，即依 37 USC §556 或 5 USC §5566 正式认定其在失踪期间死亡之日，或作战终止指定日满两年之日。后一个日期不适用于越南冲突指定战区。军职或文职失踪身份以法定薪酬津贴资格为据。\n\n符合该身份可用合报税率和相应标准扣除。与已故配偶合报的最后机会在死亡年度，另核 §6013。财政部旧规章 §1.2-2(a)(1) 的“for all purposes”要结合现法和 IRS 对申报身份的区分理解。[§2(a)](https://uscode.house.gov/us/usc/t26/s2/) · [§6013](https://uscode.house.gov/us/usc/t26/s6013/) · [26 CFR §1.2-2(a)](https://www.ecfr.gov/current/title-26/section-1.2-2) · [2025 年 Pub. 501](https://www.irs.gov/publications/p501)\n\n**(b)–(c) 户主。** 本人年度内任何时候为非居民外国人均不能取得该身份。先处理全年度视同居民选择。年末未婚、离婚或分居扶养判决下合法分居、§7703(b) 符合分居例外者，可以进一步判断。若配偶年内曾为非居民且未选择视同居民，(b) 视申报人为未婚，配偶本人不能充当合资格家庭成员。年内丧偶的申报人一般仍按已婚处理，(b)(2)(C) 明示非居民配偶的例外。已符合 (a) 的，排除户主。申报人还须满足以下任一居所条件，并负担对应家庭全年维持费的逾半数。\n\n- 自己的家庭为至少一名合资格人员超过半个税年的主要居所。其一为按 §152(c) 确定、忽略 §152(e) 的合资格子女。年底已婚且因 §152(b)(2) 或 (b)(3) 不能受申索的子女除外。离异父母释放对孩子的申索后，监护方仍可能符合户主。其二为其他受扶养人，申报人有 §151 扣除权。\n- 自己维持的居所是可申索的父亲或母亲全年的主要居所。可以是其另住的住所或护理院。该父母年内死亡的，查在世期间。已经与申报人同住且符合前一条路径的父母，也可按前一项判断。\n\n仅凭 §152(d)(2)(H) 全年非亲属同户或 (d)(3) 多人扶养协议才能成为受扶养人的，不能使申报人取得户主资格。按同一人申索的竞合须查 §152(c)(4) 与适用规章。全日历年度普通同住门槛是 183 天。出生、死亡、合法收养安置、寄养安置、暂时离家和警方推定被家庭以外的人绑架，均要核实个别计日依据。§152(f)(6) 还要求绑架前超半段同住或本属合资格亲属，及相应税年和年龄限制。公共住房、机构住所、临时外派等须看实际家庭安排。同址可以有经济上分开的家庭，IRS 在讨论 *Estate of Fleming* 等案时强调费用及生活共同安排的事实。住房支出和在家消费的食物通常计入维持费，医疗、衣物、教育、交通和本人的劳务价值等剔除。[§152](https://uscode.house.gov/us/usc/t26/s152/) · [§7703](https://uscode.house.gov/us/usc/t26/s7703/) · [IRS 家庭同址案件分析](https://www.irs.gov/pub/irs-sca/1998-041.pdf#page=4) · [2025 年 Pub. 501](https://www.irs.gov/publications/p501)\n\n**旧规章及转引。** §1.2-2(b)(1)(i)、(c)(1) 仍有全年同住要求，(b)(3) 仍载旧亲属条件。1984 年修法已将 §2(b)(1)(A) 改成超过半年，2004 年又引入统一的子女资格定义。本次采用现行 §2(b) 及 IRS 表示的口径。(d) 对非居民外国人的 §§1、55 税仅按 §§871、877 允许的范围适用。§877(h) 排除 2008 年 6 月 17 日及以后弃籍者，更早弃籍者原十年窗口通常已届满。(e) 应税所得按 §63。[§1.2-2](https://www.ecfr.gov/current/title-26/section-1.2-2) · [§871](https://uscode.house.gov/us/usc/t26/s871/) · [§877](https://uscode.house.gov/us/usc/t26/s877/)"
  comparison := "**直接效果可在指定事实下核定。** (a) 独立检验是否存在早于本税年的死亡日，同时所有实在或依法推定的候选日期都不得早于前两个税年的起点。纳入不同年期、战区持续失踪、作战终止满两年及越南例外。判断家庭费用、子女类别与全期同住。(b) 对每人单独检验逾半期同住，并列支持父母另居的全期路径。已符合 (a) 时优先归入合资格生存配偶。(c) 复用已独立核过的 §7703(b) 判断。(d) 非居民期间输出需按 §§871、877 核定的标记。(e) 指向 §63。\n\n**外部界限。** 死者须是当时依法可合报的配偶，离婚或已按分居扶养判决合法分居的关系应剔除。先法律核定各段婚姻及死亡、居民选择、实际税年、军事或文职认定日、家庭费用、依法视同居住日及 §152 争议。可按多人竞争和暂时离家、出生、死亡、合法安置、被绑架专则修正合法日数。提前填定年度资格时，还要区分父母独立住所和本人同住的费用。`none` 表示没有相应事件或可用日期。关键记录失考应先补证据。申报身份的返回值还假定合报有效或已按其他规定依法分报。居民选择、§§871、877 实际课税范围、§6013 合报手续与申报人自主选择均在本条之外。[§2](https://uscode.house.gov/us/usc/t26/s2/) · [§6013](https://uscode.house.gov/us/usc/t26/s6013/) · [§152](https://uscode.house.gov/us/usc/t26/s152/)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us2",
         "TaxLaw.ReviewedFiling.proved",
         "TaxLaw.ReviewedFiling.death_candidates",
         "TaxLaw.ReviewedFiling.order_of_statuses",
         "TaxLaw.FilingDisputes.different_home_periods",
         "TaxLaw.FilingDisputes.joint_rates_ordinary_phaseout"]

private def us63Opinion : Opinion where
  analyst := "另一位 AI 先根据法源写下判断，再重建公式。审读者此前审读过 §7703、§129 和分居家庭算例，熟悉部分申报身份条件和年度金额。"
  reading := "**(a)、(b)、(d) 应税所得。** 一般从毛所得减去第 1 章允许的扣除，剔除标准扣除。对未选择逐项扣除的个人，先由 §62 算调整后毛所得（AGI），再减标准扣除和 (b) 点名的其他项目。逐项扣除本身应排除计算 AGI 所减项目和 (b) 各项，两边不得重复计算。表 1040 第 15 行最低填零。该填表下限与法律中需要保留的负差额须区分。[§63](https://uscode.house.gov/us/usc/t26/s63/) · [§62](https://uscode.house.gov/us/usc/t26/s62/) · [2025 年 Form 1040](https://www.irs.gov/pub/irs-prior/f1040--2025.pdf)\n\n- 2025 年 (b)(2)、(3) 包括 §151 及 §199A 金额。个人免税额为零，§151(d)(5)(C) 的 $6,000 高龄额依资格和收入递减规则另算。(4) 所引 §170(p) 原仅适用 2021 年。P.L.119-21 §70424 于 2026 年开始恢复扩大，2025 年这项是零。(5)–(7) 的合资格小费、加班及个人购车贷款利息从 2025 年开始，分别按 §§224、225、163(h)(4) 核算。计算 §199A 的限额时要避免循环和重复扣除。[P.L.119-21 §§70103、70201–70203、70424](https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm) · [§170](https://uscode.house.gov/us/usc/t26/s170/) · [§199A](https://uscode.house.gov/us/usc/t26/s199A/)\n- 初版 2025 快照只有 (1)–(7)。2026 年 9 月 11 日 P.L.119-108 §2(c) 将 (6) 的连接词移到 (7) 并增 (8)，(d) 明定适用于 2024 年 12 月 31 日后开始的税年，同时排除 P.L.116-260 Div. EE §304(b) 与 P.L.119-21 §70438。2025 年应按新规则另计合资格灾害净损失。总统按 Stafford Act §401 作重大灾害宣布，FEMA 事件期开始日在 2019 年 12 月 28 日至 2026 年 12 月 31 日之间。损失须发生在该区、始日或以后且可归因于该灾害。按适用的 §165(a)、(c)(3)、(h) 先扣赔偿和每次事件 $500，再扣个人灾损收益中尚未抵销 (h)(5)(B)(i) 损失的余额。净额取正部，不减去 AGI 的 10%。其余适用损失另算。应税年递转须核 §165(i) 的上年选择，禁止重复扣除。同一法律 §3 关于野火赔偿的新增条文另有生效日。[P.L.119-108 §2](https://www.govinfo.gov/content/pkg/PLAW-119publ108/html/PLAW-119publ108.htm) · [§165](https://uscode.house.gov/us/usc/t26/s165/) · [原 2025 年 Form 4684 指南](https://www.irs.gov/instructions/i4684) · [IRS 纳税人权益服务处的追溯说明](https://www.taxpayeradvocate.irs.gov/news/nta-blog/congress-extends-disaster-tax-relief-what-taxpayers-should-know/2026/09/)\n\n**(c)、(f)、(g) 标准扣除。** 由基本额加高龄或盲人附加额组成。婚姻按 §7703 判断，户主及合资格生存配偶另核 §2。\n\n- P.L.119-21 §70102 自 2025 年将单身和已婚分报基本额改为 $15,750，户主 $23,625，合报及合资格生存配偶 $31,500。2025 年直接用法定额。以后年度以 2024 年为基期调整前两项，增长额向下取 $50 的整数倍。其他指标仍按 (c)(4) 的适用基期计算。\n- 申报人可由他人在同一日历年开始的税年申索时，基本额另受限。2025 年用 $1,350 与劳动所得加 $450 的较大者，再取适用基本额为上限。合报时任一方可被申索即查此表。收入包括应税奖学金等指定收入。高龄和盲人附加额另加。\n- 本人及符合条件的配偶分别计满 65 岁与失明两项，每项 $1,600。未婚且非合资格生存配偶者每项 $2,000。美国计龄按 65 岁生日前一天达到年龄，2025 年末截止于 1961 年 1 月 1 日出生。年内死亡者以死亡时的年龄、视力为准。失明包括较好眼在矫正后中央视力不高于 20/200，或较好视力但视野最大直径角度不超过 20°。未完全失明要有眼科证明，无法长时间佩戴有效隐形眼镜者另依 IRS 说明。\n- 合报两人分别计数。分报为配偶加计项目时，§151(b) 要配偶在申报人税年开始的日历年无毛收入且不受他人申索，Form 1040 第 12d 行还要求配偶不另报税表。§63(f) 与 §151 的额外高龄扣除各有条件。对于仅因非居民配偶而报户主的人，§2(b) 的未婚处理与 §7703 的婚姻判断要分别检查。\n- 已婚分报且任一方选择逐项扣除、非居民外国人、因变更会计年度按 §443(a)(1) 申报不足 12 个月、遗产或信托、共同信托基金和合伙，标准额为零。双重身份外国人的税年也要核实全年度居民选择。美印税约第 21(2) 条符合条件的学生及商业学徒有例外。死亡造成的短年本身不触发变更会计年度的排除。\n\n2025 年基本额以 2025 年修法后的明确数字为准。受扶养人和高龄、失明的指数化额见 Rev. Proc. 2024-40 §2.15(2)–(3)。美印税约工作表的 $750 分界与法定下限有出入。[§63(c)、(f)、(g)](https://uscode.house.gov/us/usc/t26/s63/) · [修法后的 2025 年基本额](https://www.irs.gov/irb/2025-45_IRB) · [原指数化通知](https://www.irs.gov/irb/2024-45_IRB) · [2025 年 Pub. 501](https://www.irs.gov/publications/p501) · [2025 年 Pub. 519](https://www.irs.gov/publications/p519) · [Form 1040 第 12d 行](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=33)\n\n**(e) 逐项选择与更改。** 个人须在税表上按财政部长规定方式选择才可逐项扣除。判断法律项目本身是否可扣时，忽略这一手续。更改选择可按规定提交修订税表，退税时效仍适用 §6511。若配偶就对应税年分报，另一方须作一致更改，双方书面同意在商定期间就变更导致的欠税核定。对应税年通常指结束于同一日历年的税年，死亡时按生存方涵盖死亡日的税年。§7122 和解已经确定本人或相应配偶责任时，规章禁止更改。[§63(e)](https://uscode.house.gov/us/usc/t26/s63/) · [26 CFR §1.63-1](https://www.ecfr.gov/current/title-26/section-1.63-1) · [IRS 对一方按 §7703(b) 报户主的分析](https://www.irs.gov/pub/irs-sca/0030023.pdf)"
  comparison := "**直接效果可在指定事实下核定。** 实体所得按毛所得减第 1 章扣除。(a)–(b)、(d) 对个人先分开表 1-A、灾损、§199A、计算 AGI 的扣除以及实际采用的标准或逐项扣除，再从毛所得一次性扣除。保留符号，单位为 1/100 美分。(c) 本年基本额依修法。受扶养人先取 $1,350 加劳动所得超出 $900 的部分，再受各身份基本额封顶。(e) 独立判断更改选择与是否须取得配偶配合。(f) 按生日和视野、视力及有效矫正判断高龄和失明，(g) 用 §7703 决定附加额。复用已核过的 §151 高龄人数和修正 AGI，按递减区间剩余长度反算金额。\n\n**版本与外部界限。** 编到 P.L.119-73 的文本缺 (b)(8)。编到 P.L.119-138 的文本含 P.L.119-108 §2(c) 所加灾损及对应连接词。后者明确追溯 2025，现有 `yearBasis`、年度公式及 §165 模型均采用该调整。美印税约资格、本人及配偶申报选择、医疗证明、劳动所得、各项扣除资格、对应年度及和解事实须另核。模型接收已算好的净额，使用者须把灾损与其余逐项额拆开，防止在两处填入同一笔。§151(b) 分报配偶资料与 1040 填写要求有出入时会提示复核。仅因非居民配偶而符合户主时，申报用附加额与 §63(g) 转引之间的差异见争议笔记。[§63](https://uscode.house.gov/us/usc/t26/s63/) · [P.L.119-108 §2](https://www.govinfo.gov/content/pkg/PLAW-119publ108/html/PLAW-119publ108.htm) · [§165](https://uscode.house.gov/us/usc/t26/s165/)\n\n**报表复算。** §63(g) 依 §7703 判断婚姻。先核定配偶识别号、申报与逐项扣除事实。本人未满 65 岁，分报配偶满 65 岁、无毛收入、不能被他人申领，仅为退回预缴而另报。按 §151(b) 读得标准扣除 $17,350，1040 第 12d 行不能勾配偶，得 $15,750。配偶无收入且不另报，两边都是 $17,350。另例中，年满 65 岁的居民因配偶为非居民且未选择居民待遇而可用 §2(b)(2)(B)，另有合格子女，仍属 §7703 已婚。法条附加 $1,600，合计 $25,225，户主表附加 $2,000，合计 $25,625。§151 的合报限制另使本例长者专项扣除为零。只知道户主身份的简表不足以判断。见 [§7703](https://uscode.house.gov/us/usc/t26/s7703/) · [§2(b)](https://uscode.house.gov/us/usc/t26/s2/) · [1040 第 12d 行](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=33) · [2025 Pub. 501 第 23、25 页](https://www.irs.gov/pub/irs-prior/p501--2025.pdf#page=23)。\n\n**印度税约。** 先分别查第 21 条和 §152(b)(3)，一般非居民学生未必能被他人申领。两条件均成立时，Pub. 519 工作表 5-1 第 3 行分界为 $750，一般下限却是 $1,350。劳动所得严格介于 $750 与 $900 时，表格少算 $900 减劳动所得。$800 的例子按 §63 得 $1,350，按表得 $1,250。两端同额。补充入口按美分并列计算，特殊结果不能视作任选金额。[2025 Pub. 519 第 40 页](https://www.irs.gov/pub/irs-prior/p519--2025.pdf#page=40) · [1040 第 35 页](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=35) · [Rev. Proc. 2024-40 §2.15](https://www.irs.gov/pub/irs-drop/rp-24-40.pdf#page=12) · [§152](https://uscode.house.gov/us/usc/t26/s152/)"
  outstanding := ["分报配偶自报、非居民配偶户主及符合印度税约的可被申领者仍有填表差额。已按各项身份和收入定位，申报处理需核实。"]
  lemmas := ["TaxLaw.SectionReviews.us63",
         "TaxLaw.ReviewedStandard.proved",
         "TaxLaw.ReviewedStandard.floor_plus_excess",
         "TaxLaw.ReviewedStandard.corrected_eye_and_field",
         "TaxLaw.FilingDisputes.treaty_dependent_interval",
         "TaxLaw.FilingDisputes.special_head_still_married_under_7703",
         "TaxLaw.FilingDisputes.separate_aged_spouse_checkbox",
         "TaxLaw.FilingDisputes.late_2025_storm_reaches_taxable_income",
         "TaxLaw.StandardFilingDifferences.agrees",
         "TaxLaw.StandardFilingDifferences.amounts_agree",
         "TaxLaw.StandardFilingDifferences.worksheet_window",
         "TaxLaw.StandardFilingDifferences.separate_and_head",
         "TaxLaw.StandardFilingDifferences.limitations",
         "TaxLaw.StandardFilingDifferences.worksheet_5_1",
         "TaxLaw.StandardFilingDifferences.printed_examples"]

private def ca17016Opinion : Opinion where
  analyst := "另一位 AI 此前在其他法案中使用过 §17034 的生效原则。这次先根据加州立法资料审读整条法律，再逐项对照模型。"
  reading := "1955 年第 939 章废旧重订。每个自然人在**同一纳税年度内累计在加州超过九个月**，产生州居民推定。足以证明入州目的属暂时或过渡性质的证据可以推翻该推定。恰好九个月、或仅几次短访，均须另按 §17014 等判断居民身份。税年内完全没有来过加州的人，也可能因住所仍在加州且离州属暂时性而被视为居民。是否严格超过九个月、临时目的的举证是否充分，须分别核实。法条和已查指引未将所有行程折合为统一的 270 天门槛。[§17016](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17016.) · [§17014](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17014.) · [2025 FTB 1031 第 5 页](https://www.ftb.ca.gov/forms/2025/2025-1031-publication.pdf#page=5)\n\n即使一年内停留超过九个月，拍片工作、临时住旅馆、疾病及罢工延迟离开的整体证据也曾支持临时停留。1951 年前身法的该案获 FTB 技术手册 §2400 采用。手册另引 18 CCR §17016 解释州内停留较短的效果。2026 年版 FTB 志愿人员手册第 22 页简写为历年九个月及以上，碰到九个月整或非历年会有口径差异。2025 年判断采用法条、法规和当年 1031 的严格大于。[51-SBE-005 第 4 页](https://ota.ca.gov/wp-content/uploads/sites/54/2022/01/51-sbe-005.pdf#page=4) · [FTB 技术手册 §2400](https://www.ftb.ca.gov/tax-pros/procedures/residency-and-sourcing-technical-manual-disclosure.pdf#page=10) · [2026 志愿人员手册第 22 页](https://www.ftb.ca.gov/help/free-tax-help/5130.pdf#page=22)"
  comparison := "`resident_agrees` 用整月数的两倍加上是否有零头，从而保留与 9 个月的严格大小关系。`nine_months_exactly` 验证九个月整未触发，另有零头时产生推定，反证成立则推定被推翻。三者与正文吻合。须分别核实自然人、同一税年的州内停留和反证。法定推定消失后另做 §17014 分析。\n\n`residence` 对累计超过十二个月的输入要求补核。这是程序数据检查。§17011 对一般财政年规定十二个月，§17551(a) 参照联邦会计期间规则并保留另有规定的情形。若有依 IRC §441(f) 采用五十三周年度的纳税人，应先核适用的州法和期间，特别是全年在州内时多出的几天。[§17011](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17011.) · [§17551](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17551.) · [IRC §441](https://uscode.house.gov/us/usc/t26/s441/)\n\n**有效选择 53 周年度时。** 依 [RTC §17565(a)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17565.)，除 FTB 发起或批准例外，州税年与联邦一致。先核定账簿、联邦选择及州内沿用，排除变更年度形成的过渡期。[FTB 1031 第 5 页](https://www.ftb.ca.gov/forms/2025/2025-1031-publication.pdf#page=5) 要求在同一税年累计超过九个月。九个月整不触发，全年在州内者满足时间条件。反证成立可推翻推定，实际居民身份另核。\n\nIRC §441(f)(2)(A) 规定以指定月初、月末为参照的生效和适用日期换算。财政部条例 §1.441-2(c)(2) 第 3 例明确将按年度内实际第几天计算的事项排除在该换算外。(d) 允许若干收入或扣除项目按十二个月一致计量。§17016 未指定某月首尾，也不在计量收入或扣除项目。依此推得实际在州内的期间应按实际年度划分。尚未找到 FTB 专门针对 53 周居民推定的个案裁示。[IRC §441(e)–(g)](https://uscode.house.gov/us/usc/119-124/t26/s441/) · [2025 年 26 CFR §1.441-2，第 2–4 页](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol8/pdf/CFR-2025-title26-vol8-sec1-441-2.pdf#page=3) · [IRS 538 的周税年说明](https://www.irs.gov/publications/p538)\n\n**复算。** 选每年二月最后一个星期六结账，2025 年 2 月 23 日至 2026 年 2 月 28 日首尾均计共 371 天。全年在州内为十二个月加六天，产生推定，反证获采则推翻。多填到七天、填十四个月、实际只含 52 周却声称超过十二个月、选择未核实或出现州另定期间等均需补核。新入口仅接受名义起始年为 2025 的常规周税年。需核实账簿、联邦初次选择或变更批准、州税年度、各次实际停留的累计整月与零头和证据采信。额外整天数只是已达到十二个月时的期间上限校验，不把零散行程统一按 270 天换算。变更周年度形成的小于七天短期可能并入下一年，另依 IRC §441(f)(2)(B)、RTC §§17552、17565(b) 审查。"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17016",
         "TaxLaw.IndependentCaliforniaTerms.resident_agrees",
         "TaxLaw.IndependentCaliforniaTerms.nine_months_exactly",
         "TaxLaw.CaliforniaRecordPeriods.weekly_agrees",
         "TaxLaw.CaliforniaRecordPeriods.ordinary_presence_unchanged",
         "TaxLaw.CaliforniaRecordPeriods.excess_months_rejected",
         "TaxLaw.CaliforniaRecordPeriods.excess_requires_full_elected_year",
         "TaxLaw.CaliforniaRecordPeriods.fifty_three_weeks"]

private def ca17017Opinion : Opinion where
  analyst := "另一位 AI 此前在其他法案中使用过 §17034 的生效原则。这次先根据加州立法资料审读整条法律，再逐项对照模型。"
  reading := "1961 年第 537 章修订。第 10 部中 United States 用作**地理名称**且上下文无相反要求时，涵盖美国各州、哥伦比亚特区、美国属地。波多黎各或关岛属此列。作为政府主体或国籍使用时，须看具体条文。“包括”的措辞只肯定列明类别，未列明的争议地点须另核地位。§17018 对 State 单独定义。联邦 IRC §7701(a)(9) 的地理定义通常只含各州及特区，不能用它排除本条明列的属地，也不能仅凭本条决定海外收入资格或州居民身份。[§17017](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17017.) · [§17018](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17018.) · [IRC §7701(a)(9)](https://uscode.house.gov/us/usc/119-118/t26/s7701/) · [IRS Pub. 570 的属地实例](https://www.irs.gov/publications/p570)"
  comparison := "`place_agrees` 穷尽地理用法下的三个明列类别、已知外国地点以及其他用法。直接效果吻合。`false` 表示不在明列类别。事先核实地点的法律地位、是否属于第 10 部以及上下文有无特别定义。仅在本定义控制该用法时选地理分支。"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17017",
         "TaxLaw.IndependentCaliforniaTerms.place_agrees"]

private def ca17029Opinion : Opinion where
  analyst := "另一位 AI 此前在其他法案中使用过 §17034 的生效原则。这次先根据加州立法资料审读整条法律，再逐项对照模型。"
  reading := "1991 年第 117 章 §9 修订，同年 7 月 16 日生效。第 10 部任何规定被废止时，废止前已做的行为、正在形成或已经形成的权利、已进行或已开始的民事诉讼或程序均受保全。该法之下的一切权利与责任继续存在，仍可按照废止前同样的方式执行。废止前的责任，废止后才起诉追索，仍可能受第二句保护。某人废止后才首次企图凭新行为取得旧抵免，单凭本条没有授权。须核原权利或责任是否存在、期限、是否有专门过渡规定及行为先后，特别是同日事项。刑事追诉须另查其他依据。[§17029](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17029.) · [§17028](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17028.)\n\nFTB 3540 列明已废止但有结转规定的抵免，列示时另查可用余额、结转办法与期限。这是继续行使旧权利的实务例子。§17030 和 §17031 另管适用历史时期的引文。检索的州税务上诉资料未见直接裁定本条“正在形成的权利”涵盖范围的依据。[2025 FTB 3540 说明](https://www.ftb.ca.gov/forms/2025/2025-3540-instructions.pdf#page=1) · [§17031](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17031.)"
  comparison := "`repeal_agrees` 逐项核对行为、产生中的或已形成的权利、民事诉讼、民事程序和责任。无效日期和同日先后未知均要求补核。`suit_after_repeal` 演示废止后的新诉与废止前已生责任分开判断，后者继续可以原方式执行。直接效果吻合。权利按最早开始形成日，责任按发生日输入，是否存在和是否仍可执行要按原法、时效及废止法核实。新诉无先前事项的结果仅针对该项。"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17029",
         "TaxLaw.IndependentCaliforniaTerms.repeal_agrees",
         "TaxLaw.IndependentCaliforniaTerms.suit_after_repeal"]

private def ca17034Opinion : Opinion where
  analyst := "另一位 AI 此前在其他法案中使用过 §17034 的生效原则。这次先根据加州立法资料审读整条法律，再逐项对照模型。"
  reading := "1993 年第 877 章 §7.1 于 10 月 6 日生效，依该章 §102 自 1994 年 1 月 1 日起施行。先查法案本身的特别安排。没有特别安排时，逐项判断影响。影响税、加征额或罚款的课征或计算，或税款抵免的准许，适用于**自法案生效年份的 1 月 1 日起开始**的纳税年度。其他影响第 10 部的规定，自法案生效当日起适用。通过日、生效日、另定施行日和交易日可能各异。同一法案的税额和程序安排可以有不同起点。[§17034](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17034.) · [州议会委员会说明第 5 页](https://arev.assembly.ca.gov/sites/arev.assembly.ca.gov/files/publications/Chapter_1B.pdf#page=5)\n\n例如法案在 2025 年 10 月生效且无特别规定，税额新规覆盖 2025 历年。始于 2024 年 11 月的财政年度落在门槛之前。一般程序新规自 10 月实际生效日算起。Druyf 曾按该规则处理删除外国税抵免的年度，Rudy 另考虑设备安装年份，说明仍须核实交易本身的条件。[Druyf 第 2 页](https://ota.ca.gov/wp-content/uploads/sites/54/2022/01/64-sbe-033.pdf#page=2) · [Rudy 第 2–3 页](https://ota.ca.gov/wp-content/uploads/sites/54/2022/01/82-sbe-048.pdf#page=2)"
  comparison := "`timing_agrees` 核对 `timing .personalIncome`。特别时段优先，起日计入，截止上界用第一个不计入的日期。默认把五类课税事项归入生效年份，把其他事项归入生效日。`october_retrospective_credit` 同时验证一般抵免、一般程序和推迟至 2026 年的特别安排。`provisionChanged` 在个人所得税法分支不改变结论。\n\n直接效果吻合于依法在 2025 年开始的纳税年度。程序对其他年份、非区间型特别规则和无效日期要求补核。2024 年开始而延续到 2025 年的财政年度应另论。核实事项分类、法案的生效日和特别规定，再输入依法视作的税年起日。五十二或五十三周的专门会计年度尤其要区别实际起日和用于法律生效判断的视同起日。[26 CFR §1.441-2(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol8/xhtml/CFR-2025-title26-vol8-sec1-441-2.html)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17034",
         "TaxLaw.IndependentCaliforniaTerms.timing_agrees",
         "TaxLaw.IndependentCaliforniaTerms.october_retrospective_credit"]

private def ca17038Opinion : Opinion where
  analyst := "另一位 AI 此前在其他法案中使用过 §17034 的生效原则。这次先根据加州立法资料审读整条法律，再逐项对照模型。"
  reading := "1983 年第 323 章 §82.5 修订，1983 年 7 月 1 日生效。第 10 部引用加州消费价格指数时，起始日早于 1984 年 1 月 1 日的税年用全体城市消费者旧序列，(a) 明留另有明文规定的情形。自该日起开始的税年，(b) 指向以等价租金衡量自有住房的全体城市消费者新序列。具体条文如使用别的指标或规定特别的计算方式，先核其指向及 §17002。始于 1983 年末而跨过分界日的税年仍按旧序列。[§17038](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17038.) · [加州产业关系部指数资料](https://www.dir.ca.gov/oprl/capriceindex.htm)\n\n2025 年采用新序列。测量期间、调整和取整方法来自使用指数的各条。FTB 公布 2024 年 6 月至 2025 年 6 月变动 3.0%，例如通常的单身标准扣除由 5,540 美元调为 5,706 美元。§17038 自身只决定序列。[§17073.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17073.5.) · [FTB 2025 年 10 月税务公告](https://www.ftb.ca.gov/about-ftb/newsroom/tax-news/2025/10.html)"
  comparison := "`series_agrees` 根据税年开始年份及控制该项的指数复算，`series_cutoff` 验证 1983、1984、2025。直接效果吻合。`otherIndexGoverns` 需有具体依据，例如被审核的条文确实使用另一指标。(b) 的正文没有重复 (a) 的另有明文规定措辞。2025 年凡仍引用本部加州 CPI 的事项，使用新序列，各项调整方法再查具体条文。"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17038",
         "TaxLaw.IndependentCaliforniaTerms.series_agrees",
         "TaxLaw.IndependentCaliforniaTerms.series_cutoff"]

private def us3Opinion : Opinion where
  analyst := "一位未写过 §3 登记程序的 AI 审读者先整理法源，再检查入口和七个申报条件。这位审读者此前核过累进税率、用过税额程序并见过 IRS 原表的对照脚本。普遍等式由原作者补写。"
  reading := "- §3(a)(1)–(3) 要求财政部长按 §1 税率编制各年度税表，并为各税率类别确定至少 $20,000 的查表上限。一般规定适用于采用标准扣除的个人，也授权扩及分项扣除者。2025 年 1040 第 16 行普通计算对两类个人都按第 15 行的 **§63 应税所得** 选路。低于 $100,000 的按左端包含、右端排除的区间查表，达到 $100,000 的用 Tax Computation Worksheet。合格丧偶者查合报栏。[§3 全文及修订史](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapA-partI-sec3.pdf#page=1) · [2025 年 1040 说明](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=36) · [税表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=68)\n- §3(b) 排除遗产、信托及经批准变更会计年度而按 §443(a)(1) 申报不足 12 个月的个人。仅因死亡申报短年度属于另一个原因。1040-NR 的个人也可有查表所得，遗产或信托按 Schedule W。§3(c) 在本编内将表税视为 §1 税，(d) 指向 §63 税基，(e) 指向 §6014 的 IRS 代算。依 §7806(a)，该“见”引文自身没有独立法效。代算资格和申请按 §6014 另定。[§443](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapE-partI-sec443.pdf) · [1040-NR](https://www.irs.gov/pub/irs-prior/i1040nr--2025.pdf#page=21) · [§7806](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap80-subchapA-sec7806.pdf) · [§6014](https://uscode.house.gov/us/usc/119-142/t26/s6014/)\n- 按 2025 年第 16 行说明，儿童投资收入 Form 8615、合格股息或优待资本收益、Schedule D 特殊收益或投资收入选择、选择 Schedule J 平均农渔收入、Form 2555 境外收入等，均可能转用其他算表。这些算表中的普通税部分仍可调用税表。第 16 行还可能包含 8814、4972 等税额。[第 16 行与两张工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=36)\n- §3(a) 经 1986 年改写。26 CFR §1.3-1 留有以 AGI 低于 $10,000 自选税表的旧文。2025 年依据现行 §3 及该年度税表确定查表义务。单身一般情形，末档税 $16,909，恰达 $100,000 税 $16,914。若有关申报行保留美分，$99,999.50 仍在末档。选择全表按整美元申报且该行取整后为 $100,000 的，应转用工作表。[旧规章](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol1/pdf/CFR-2025-title26-vol1-sec1-3-1.pdf) · [取整说明](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=23) · [末档和工作表](https://www.irs.gov/pub/irs-prior/i1040gi--2025.pdf#page=79)"
  comparison := "现有 `Basis.reported63` 直接接收整美元应税所得。`Basis.deducted` 经 `CheckFederalStandard.assess` 算 §63 所得，将负数归零并把正数取整到美元。`tableOwner` 先执行两类排除。应查表的主体若缺 §63 资料得到 `.needs`。其余在 $100,000 以下得到 `.ordinary` 和 `section1TableDollars`，达到 $100,000 则是 `.outside`。此处 §3 的适用结束，普通工作表由 `ordinary` 承接。登记页逐段标有 §1 税额性质、§63 税基及 §6014 引文。\n\n`CheckFederalOrdinary.agrees` 通过 `Printed.federal` 将所有整美元查表结果与项目保存的 IRS 表行相连。另用 `lean --trust=0` 及 `decide +kernel` 复验七项，涵盖单身和合格丧偶者 $99,999 分别缴 $16,909 和 $11,823、$100,000 转工作表、会计年度变更、遗产及信托。\n\n**可复核范围**为 2025 年采用整美元申报、事先核定身份和普通计税所得的 §3 查表结果。税表发布权和 §1 税额性质属于固定法律解释。会计期间变更的实际原因、保留美分的申报、特殊算表的选择与完整第 16 行税额、§6014 代算申请均需在该入口之外处理。它也没有独立证明其他条文使用本项税额时均落实了 §3(c)。\n\n原作者另用 `TaxLaw.IndependentTables.Federal.table_result` 证明登记入口对每种输入都返回相同的查表结果、排除结论或补资料请求。此等式共用 §63 计算。"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.us3",
         "TaxLaw.IndependentTables.Federal.table_result",
         "TaxLaw.CheckFederalOrdinary.agrees"]

private def ca17048Opinion : Opinion where
  analyst := "先由未编写该条入口的 AI 审读者查加州公开法源及表册，再对照入口、补查例外并证明对照结果。审读者此前用过联邦及加州税额表。"
  reading := "- `RTC17048.198811701`，1988 年第 1170 章 §1 于 9 月 22 日生效。(a) 对 FTB 指定应税额区间内的个人强制以年度税表替代 §17041 税。本编视为 §17041 税。FTB 编表须反映 §17041、婚姻或其他申报身份，并按至少 100 美元递进。2025 年 540、540NR 第 19 行**不超过** 100,000 时普通税查表，超出则用税率表。540NR 随后另算州内应分配税额。表中单身与分报同列，合报与合格遗属同列，户主另列。首、末档截在 1–50 和 99,951–100,000，中间依次为 51–150、151–250 等。端档各覆盖 50 个整数，查表依 FTB 所刊界点。100,000 时合报 3,068 美元，单身 5,736，户主 3,708。[§17048](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17048.) · [FTB 2025 税表](https://www.ftb.ca.gov/forms/2025/2025-540-taxtable.pdf) · [540NR 第 31–37 行](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html)\n- (b) 排除当年适用 §17504(b) 一次性分配税的个人、因变更年度会计期间按 IRC §443(a)(1) 申报不足十二个月的个人、遗产或信托。一次领取退休金还须核定特别税资格及相应选择。§17504(b) 保留转接旧制的规定，2025 年 Schedule G-1 仍有适用场景，特别税单列加收。§17048(b)(1) 按人排除，540 第 31 行一般指引按金额查表，G-1 说明只说另加于其他收入的普通税。符合该例外时须复核其他收入的普通税计算方式。儿童非劳动收入或父母代报还可能另用 FTB 3800、3803。[§17504](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17504.) · [Schedule G-1](https://www.ftb.ca.gov/forms/2025/2025-540-g-1-instructions.html) · [540 第 31 行](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)"
  comparison := "**可核清指定身份和基数下本条的查表资格、普通税额和三项排除。** `TaxLaw.IndependentTables.State.table_result` 将 `CheckStateSchedule.tables.run` 与 `IndependentTables.State.predict` 对齐。符合条件时零收入取零，1 至 100,000 直接依据 FTB 公布的行。超额或除外时返回对应 §17041 税率表按给定税基计算的普通税。FTB 的编表义务及本编视为 §17041 税的效果按年度静态核对。遗产、信托、共同信托基金用 §17041(e) 的个人基本档。短年度应税基数及其通过年化再按期折算的结果、非居民的州内税额和特别分配税等须另算。[§17041(e)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17041.) · [FTB 2025 税额表](https://www.ftb.ca.gov/forms/2025/2025-540-taxtable.pdf) · [FTB 2025 税率表](https://www.ftb.ca.gov/forms/2025/2025-540-tax-rate-schedules.pdf)\n\n`separate_lump_sum` 验证普通应税额 50 美元的差别。单身且无例外，按表得 0。确认 §17504(b) 适用，即按 §17048(b)(1) 排除查表，按税率取整为 1。该数只涵盖其他收入。FTB 540 第 31 行一般指引及 Schedule G-1 未明确讨论这一例外对普通税的影响。程序采取法条的按人排除口径。[§17048](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17048.) · [Schedule G-1](https://www.ftb.ca.gov/forms/2025/2025-540-g-1-instructions.html)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17048",
         "TaxLaw.IndependentTables.State.table_result",
         "TaxLaw.IndependentTables.separate_lump_sum"]

private def ca17043Opinion : Opinion where
  analyst := "先由未编写该条入口的 AI 审读者查加州公开法源及表册，再对照入口、补查例外并证明对照结果。审读者此前用过联邦及加州税额表。"
  reading := "- `RTC17043.200412` 由 2004 年 11 月 2 日 Prop. 63 §12 加入，§16 定自 2005 年 1 月 1 日开始施行。2025 年 FTB 称 Behavioral Health Services Tax。(a) 当年纳税人的应税所得超过 1,000,000 美元，超额部分另征 1%。(b) 在征管编 Part 10.2 中按 §17041 税处理。(c) §17039 的抵免、§17041 的身份及税阶重算、§17045 的合报拆半加倍均不适用。合报仍只有一个门槛，但各自依法分报者以各自应税额计算。适格纳税人税基恰为 1,000,000 时税额为零，1,000,050 时精确税额为 0.50，按整美元申报为 1。合报税基 1,500,000 时附加税 5,000。[§17043](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17043.) · [Prop. 63](https://vigarchive.sos.ca.gov/2004/general/propositions/prop63-title.htm) · [540 第 62 行](https://www.ftb.ca.gov/forms/2025/2025-540-booklet.html)\n- 540 用第 19 行，540NR 用第 35 行的加州应税额。例如 540NR 第 19 行 1,500,000、第 35 行 900,000 时，附加税为零。遗产或信托报 541 第 27 行，合并第 20a 行和第 20b 行 ESBT 应税额后仅减一次门槛。合格和解基金按公司税处理，FTB 明示无此项税负。[540NR 第 72 行](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html) · [541 第 27 行](https://www.ftb.ca.gov/forms/2025/2025-541-booklet.html) · [合格和解基金 FTB Notice 93-8](https://www.ftb.ca.gov/tax-pros/law/ftb-notices/1993-8.pdf)"
  comparison := "**可核清本条对 540、540NR 和 541 的直接征税、征管归属与三项限制。** `TaxLaw.IndependentTables.Health.additional_result` 将 `CheckCalifornia.behavioral.run` 与 `IndependentTables.Health.predict` 对齐。每超一美元新增一美分，余数满五十美分报表税额进一美元。合格和解基金、公司税主体与未达征税条件者返回 `outside`。征管按 §17041 处理以及不适用 §17039 抵免、按身份调整税阶和合报拆半，均为返回值中的明示字段。须先核实税务单位、540 第 19 行、540NR 第 35 行或 541 第 20a、20b 行。541 的 20b 计入 ESBT 所得。[§17043](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17043.) · [FTB 540NR](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html) · [FTB 541](https://www.ftb.ca.gov/forms/2025/2025-541-booklet.html)\n\n**组报有专门的门槛。** `group540NR` 实现 FTB 2025 Pub. 1067 的办理方式。一个合格计税单位在各组申报的加州应税份额合计超过百万时，对每组全部份额加征 1%，以各组美分数返回。应先确定有效组报资格、同一税务单位（含适用的配偶或登记伴侣）的范围、其他加州所得、损失及允许扣除，传入各组最终的非负计税份额。2025 年 §18537(b) 见 AB 2660 §2，其当年文字包含与 §§18535、18536 相同的触发条件。AB 1518 的延长自 2026 年生效。[FTB Pub. 1067 第 17–18 页](https://www.ftb.ca.gov/forms/2025/2025-1067-publication.pdf#page=17) · [§18536](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18536.) · [AB 2660 §2](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200AB2660) · [AB 1518 §2](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260AB1518)\n\nFTB 给出了明确的组报办理方式。2025 年 Schedule 1067A 第 I 部 (e) 列将分得的州内收入扣去合格递延报酬扣除额，同一成员单一实体份额超过一百万时，按全部计税份额的 1% 填 (h) 列。见 `group_and_individual`。假设单身成年合伙人全年非居民，仅有可组报州内份额 1,001,000 美元，无递延报酬扣除或其他调整。选择组报应填 **10,010 美元**。若另报个人 540NR 并扣标准额 5,706 美元，第 35 行为 995,294，附加税为 **0**。§18535(a) 的文字引用单报时的资格，同时授权 FTB 规定条件、限制扣除。目前查到的 FTB 指令均要求本例组报填 10,010 美元。若欲以假设单报的 995,294 免去组报附加税，仍需专门法源支持。组报资格、合并成员及扣除数额先由 §§18535–18537 确定。[§18535(a)](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=18535.) · [附表 (h) 列说明](https://www.ftb.ca.gov/forms/2025/2025-1067-publication.pdf#page=14) · [Schedule 1067A](https://www.ftb.ca.gov/forms/2025/2025-1067a.pdf#page=1) · [个人标准扣除及 540NR 第 72 行](https://www.ftb.ca.gov/forms/2025/2025-540nr-booklet.html)"
  outstanding := []
  lemmas := ["TaxLaw.SectionReviews.ca17043",
         "TaxLaw.IndependentTables.Health.additional_result",
         "TaxLaw.IndependentTables.group_and_individual"]

private def us110Opinion : Opinion where
  analyst := "由未编写该条登记入口的 AI 审读者先查法源、记录各款及施行条件，再检查程序，独立列出预期结果并验证。审读者在查法源时已知供餐输入有额外现金选项。"
  reading := "本条处理承租人从出租人取得的建设补贴。P.L. 105-34 §1213 适用于 1997 年 8 月 5 日后订立的租约。T.D. 8901 的 26 CFR §1.110-1 适用于 2000 年 10 月 5 日起订立的租约。更早签约、延后履行的个案须先核具体适用期。以下以历年制 2025 年收款及适用该规章的租约为例。[§110 全文和生效日](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec110.pdf#page=1) · [26 CFR §1.110-1](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf)\n\n- **(a)、(c) 的资格。** 承租人收取现金或获得租金减免。租约或占用、使用约定依法合并后的期限最多 15 年。营业用地面向公众售卖有形动产或服务，可含仓库、员工休息室等支持空间，也可面向特定客户营销。工程为承租人在该处经营而建造或改良的非住宅不动产，位于该处且租止归出租人。依 §168(e)(2)(B) 核 §1250 财产，排除住宅出租财产、类别寿命少于 27.5 年者和 §1245 财产。用途须在租约中明订，或双方在签约时或租期内、付款前签明补充约定。[规章 (b)(1)–(3)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf#page=1)\n- **(c)(2) 的期限。** 纳入续租选择权、同一或相关交易中涉及同一或实质相似财产的服务合同或类似安排、连续租约。相应不动产以续约时市价续租的选择权除外。还须按实质检查关联人的持续付款或损失风险、微小支付例外和相互重叠的期间。恰满 15 年合格，超过即失去本项短租资格。[§168(i)(3)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partVI-sec168.pdf#page=10) · [租期规章](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol3/pdf/CFR-2025-title26-vol3-sec1-168i-2.pdf)\n- **(a) 的金额。** 取合格用途补贴与承租人合格支出之较小者。可先把支出归给该补贴，保存记录，无须逐笔追款。2025 年内支出以及年终后 8 个半月内支出均可计入。往年支出须本年获报销且承租人从未就该支出申报折旧。历年制 2026 年 9 月 15 日与 16 日分处界点两侧。超额部分需按其他一般所得规则处理。[规章 (b)(4)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf#page=2)\n- **(b) 的资产归属。** 与排除额对应的财产按出租人的非住宅不动产处理。租终时对为该承租人所作改良不可撤销地处置或放弃，按 §168(i)(8)(B) 确认处置时点。出租人须推定相关补贴已全额合格使用，除非承租人书面通知相反情况。例中补贴 $50,000、实际合格支出 $40,000，承租人排除 $40,000。未通知时出租人按 $50,000 处理，有准确书面通知则按 $40,000 处理。承租人的排除额独立于出租人实际如何申报。开始折旧的日期及金额、处置损益和 §109 租终改良价值另核。[规章 (b)(5)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf#page=2)\n- **(d) 的双方申报。** 支付、接收合格补贴的双方分别在支付年、收取年的及时联邦所得税申报表（包括延期）附说明。列本人和适用的集团母公司名称、EIN、税年、对方或其母公司名称、对方地址与 EIN、地点和适用的商场及店名、补贴总额。出租人列按自有非住宅不动产处理的金额，承租人列合格补贴额。允许合表。每份租约漏报单独核 §§6721、6724，包括合理原因。分别核实实际支出和出租人所获通知，避免因其中一方尚无准确金额便免去另一方的申报。[规章 (c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf#page=2) · [§6724(d)(1)(A)(ix)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleF-chap68-subchapB-partII-sec6724.pdf)\n\n#### 加州\n\n个人由 RTC §17131 引入本项，适用州特别规则。公司依 §24309.5 分别将 §110(b)、(c)(2) 改引州 §24349(e)(2)、(3)。后者列续约和关联连续租期，省去了联邦明列的相关服务合同。若零售租期 15 年，另有不重叠的 1 年同物相关服务，且该服务本身未构成租约，也无其他延长期依据，联邦期限为 16 年，州公司依明列期间计算为 15 年。州 §24349(e) 另有 §168(f) 例外。州一般接轨日为 2025 年 1 月 1 日，联邦规章仅在与州法及 FTB 规章相容的范围内适用。[RTC §17131](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=17131.&lawCode=RTC) · [§24309.5](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=24309.5.&lawCode=RTC) · [§24349](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=24349.&lawCode=RTC) · [2025 年 SB 711](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB711)"
  comparison := "`TaxLaw.IndependentWorkplace.lease_result` 逐输入核定承租人排除额、未获本条排除的余额、出租人按非住宅不动产处理的金额、承租人实际有合格金额的标志。把不足一个月的租期计入已开始月份，179 个月加零头和 180 个整月均可，180 个月再加零头即超限。补贴 50,000 美元、合格支出 40,000 美元时，即使出租人依推定按全额处理，承租人仍仅排除 40,000。书面告知后，出租人按 40,000 处理。税年、合并租期、产权、资产分类、约定用途和支出时点都须据原始事实核定。双方在及时申报时须列哪些资料，见各款的文字解释。[规章 (b)、(c)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf#page=2)\n\n**附说明的两方。** (b)(5) 的全额推定限于出租人按自有非住宅不动产处理的前句。(c)(1) 另要求支付和收到合格补贴的双方分别附说明。补充入口区分第 (c)(3) 款的两项金额。补贴 $10,000，合格支出 $7,000，未通知时，承租人列 $7,000，出租人列 $10,000。合格支出降为零时，出租人仍按 $10,000 处理，附说明问题单列为 `needs`。收到准确书面通知后，本例两侧均无合格金额。另查规章前言提及与付款同时签约，最终正文 (b)(3) 要求附加协议早于付款。程序以正文为准，须查实际先后。[§1.110-1(b)–(d)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-110-1.pdf#page=2) · [T.D. 8901 第 6、9–10 页](https://www.irs.gov/pub/irs-regs/td8901.pdf#page=6)"
  outstanding := ["实际合格支出为零、出租人未获相反书面通知时，仍缺对该方附说明义务的明确裁示。"]
  lemmas := ["TaxLaw.SectionReviews.us110",
         "TaxLaw.IndependentWorkplace.lease_result",
         "TaxLaw.IndependentWorkplace.partial_month_and_notice",
         "TaxLaw.WorkplaceReports.attachments_agree",
         "TaxLaw.WorkplaceReports.lessor_has_separate_facts"]

private def us119Opinion : Opinion where
  analyst := "由未编写该条登记入口的 AI 审读者先查法源、记录各款及施行条件，再检查程序，独立列出预期结果并验证。审读者在查法源时已知供餐输入有额外现金选项。"
  reading := "雇主或其代表向雇员本人、配偶或受抚养人实物提供膳宿时，§119 决定雇员总收入的排除。1978 年修法涉及收费等因素及家属。1981 年加入境外营地，1986、1988、1996 年订立和修改校园住宿，1998 年加入过半员工规则。2025 年各款均有效。雇员身份须先核实，S 公司在年度任一天直接或按 §318 视同持有超过 2% 股份或投票权的股东依 §1372 按合伙人处理。加州个人由 RTC §17131 引入此项，2025 年适用 SB 711 的接轨日，州特别规则优先。雇主端能扣多少费用另依 §274 等条文。[§119 及修订史](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec119.pdf) · [2025 年雇主指南](https://www.irs.gov/pub/irs-prior/p15b--2025.pdf#page=17) · [RTC §17131](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=17131.&lawCode=RTC) · [SB 711](https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB711)\n\n#### 供餐及一般住宿\n\n- **(a)、(b)(1)。** 膳食须在雇主营运场所供应并符合雇主便利。住宿还须为适当履职所必需，接受该处住宿是任职条件。合同、州法的报酬标签或雇主单方声称均不能定案。可改选额外薪资的实物福利和现金津贴不享有一般膳宿排除。Kowalski 案中州警现金餐补应税。[最高法院 Kowalski 判决](https://tile.loc.gov/storage-services/service/ll/usrep/usrep434/usrep434077/usrep434077.pdf#page=1) · [2025 年雇主指南](https://www.irs.gov/pub/irs-prior/p15b--2025.pdf#page=17)\n- **(b)(2)–(4)。** 判断供餐是否出于便利时，忽略收费和可否拒餐这两项因素。对员工本人，由雇主为便利供餐且按期强制收固定费用，即使拒餐也须缴付，依 (b)(3) 排除该定额，从工资扣或自行缴付效果相同。这与 (a) 的实物餐值应分别核算，工资台账应避免重复扣减。先独立计数该场所受餐的本雇主员工。超过半数原本符合便利条件时，给该处全体员工的餐食均视为符合便利。5/10 不触发，6/10 触发。此项推定仅及员工，配偶及受抚养人的餐食另核 (a)。[§119(a)–(b)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec119.pdf#page=1)\n- **便利按实际经营理由认定。** 例如确已发生或合理预期的应急待命、业务确需的短用餐时间且来不及外出、附近就餐设施不足、轮班供餐人员和履职导致的延后就餐。仅为提早下班、招聘或士气供餐一般不足。非工作日供餐须核特殊条件，如雇员必须住在场所且获免费供餐。IRS 对 Boyd Gaming 等案的说明区分雇主自行决定经营需要与其是否实际执行相关制度。技术意见本身没有判例约束力。[规章与实例](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-119-1.pdf) · [IRS 技术意见](https://www.irs.gov/pub/irs-wd/201903017.pdf#page=3)\n- 现行规章汇编仍载 §1.119-1(a)(3)(i) 对员工自选付费餐食的否定及 (a)(2)(ii)(e) 的“几乎全体”标准。对 2025 年采较后制定的 §119(b)(2)、(4)。可以拒餐与可以换取额外现金是两项不同事实。[规章旧表述](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-119-1.pdf#page=2) · [雇主指南](https://www.irs.gov/pub/irs-prior/p15b--2025.pdf#page=18)\n\n#### 两种住宿特别规则\n\n- **(c) 境外营地。** 因服务地偏远、公开市场无合适住处而为雇主便利供给。尽实际可能靠近该地，封闭共同区域不向公众开放，通常可住宿至少 10 名员工。合格营地视为雇主营运场所。仍须核履职所需与强制住宿。通常住 9 人时无法据营地条款推定场所，仍可按实际营运场所核定。[§119(c)](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec119.pdf#page=1)\n- **(d) 校园住房。** 先适用 (a)。余下由合格机构或其代表提供、在校园内或附近供雇员及家属居住的住房，检查租额。机构包括 §170(b)(1)(A)(ii) 学校、依州法组建且由此种公立院校组成的实体，以及合格学术医疗中心。中心须符合 §170(b)(1)(A)(iii)，在纳税年度开始所在历年收到社会保障法 §1886(d)(5)(B) 或 (h) 的款项，且以自有教师提供、教授基础及临床医学与研究为其主要目的或职能之一。[§119(d) 及联邦引文对应的 42 USC §1395ww](https://www.govinfo.gov/content/pkg/USCODE-2024-title26/pdf/USCODE-2024-title26-subtitleA-chap1-subchapB-partIII-sec119.pdf#page=2)\n- **(d)(2) 的租金缺口。** 取住宅估价的 5% 与同历年本机构同类住房向本机构员工和学生以外个人实收的平均租金两者中较低者，减员工该历年实付租金。正差额计入所得。估价取纳税年度开始所在历年年末，租期至多一年时也可取租期开始所在历年内时点。IRS 要求独立估价并逐年复核。缺少可比记录时须核实该项，不能直接按零租金处理。IRS 例中估值 $200,000，可比年租 $14,000，付 $11,000 无缺口，付 $8,000 则应计入 $2,000。[2025 年 Publication 525，例 4](https://www.irs.gov/pub/irs-prior/p525--2025.pdf#page=7)"
  comparison := "`TaxLaw.IndependentWorkplace.benefit_result` 核对所有膳宿输入的完整结果。按雇主营运场所备供餐食，雇员拒餐仍须缴付合格定额时，可以只填固定款额，餐食价值为零。家庭成员必须独立符合条件。外国营地通常可容纳 9 人不足，10 人并符合条件时只解决地点问题。一般住宿须接受并符合便利，先于校园特别规则。校园计算按估价的 5% 与可比平均租金的较低金额，再扣实付租金，保留精确分数。`partsPerCent` 为每美分的份数。复算 IRS 的例 4，实付租金 8,000 美元时，6,000 美元的净利益中有 2,000 计入所得。可比租金缺资料时请求补证。雇员及机构资格、便利、估价日和费用事实需先核实。[Pub. 525 例 4](https://www.irs.gov/pub/irs-prior/p525--2025.pdf#page=7) · [IRS 定额餐费说明](https://www.irs.gov/pub/irs-pdf/p5137.pdf#page=34)\n\n**单独核定固定费用。** §119(b) 的引句将后续规则置于 (a) 下。IRS 的膳食说明也要求营运场所。规章谈到统一扣款和膳食价值的不同处理，未直接给出场外强制定额的申报样例。以雇主确有业务需要、提供实物且不能换现金为例，员工餐值净利益 $7、拒餐仍收固定 $2.25，场内分列两笔。换成场外，补充入口对强制定额给 `needs`，没有固定费用或可自由拒付则仍在排除范围外。不得把费用和餐值重复冲减工资。[§119(a)–(b)](https://uscode.house.gov/us/usc/t26/s119/) · [26 CFR §1.119-1(a)(3)(ii)](https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol2/pdf/CFR-2025-title26-vol2-sec1-119-1.pdf#page=2) · [Pub. 15-B 第 18–19 页](https://www.irs.gov/pub/irs-prior/p15b--2025.pdf#page=18)"
  outstanding := ["场外实物餐值按 §119(a) 不排除。雇员另主张场外强制定额餐费排除时，仍缺直接处理该边界的依据。"]
  lemmas := ["TaxLaw.SectionReviews.us119",
         "TaxLaw.IndependentWorkplace.benefit_result",
         "TaxLaw.IndependentWorkplace.campus_rent",
         "TaxLaw.IndependentWorkplace.employees_and_family",
         "TaxLaw.IndependentWorkplace.camp_is_a_location_rule",
         "TaxLaw.IndependentWorkplace.campus_housing_example",
         "TaxLaw.WorkplaceReports.charges_agree",
         "TaxLaw.WorkplaceReports.periodic_meals"]

def entries : List Record := [
  record us1211 us1211Opinion
    "b59abc6ed581e81182e51307049a4d93785494161c981ad7e27eeb7515644a24",
  record us1222 us1222Opinion
    "1c3ebb97446b35eaf80348bc803810cc3ee3b6596c789a1aaa52c3083ab1a19a",
  ofText ReviewedTexts.ca5704 ca5704Opinion
    "c9944fb99312c76f875e75d1c41ef2474f50f87687d1aedb93f146b5837fa72d",
  ofText ReviewedTexts.ca5706 ca5706Opinion
    "45856a33e59148ffc9e03620da2b9fb03589278108acdf9e555798b4475f6233",
  ofText ReviewedTexts.ca5707 ca5707Opinion
    "ff1ca8c43edfb8fbfe1c5d06a886c266fbe918b961e95170d64a40dc32749911",
  ofText ReviewedTexts.ca5719 ca5719Opinion
    "278a5d255a09341e5fa13568bb15df944ece29f7602e2d7ed28aed71727b0bb8",
  ofText ReviewedTexts.ca5720 ca5720Opinion
    "c520a3a276455da6ae82f897d1fc91b8fd47baf3b22a3f128374e2d274648e9a",
  replaceFacts ReviewedTexts.ca5720_6 «CA:5720.6@RTC5720.6.1972665» ⟨rfl, rfl⟩ ca5720_6Opinion
    "d4706b69cdf438ff7e3da233892d29fcd5a6df093f2c2a5e89422fb1384c64b2",
  replaceFacts ReviewedTexts.ca5761 «CA:5761@RTC5761.1972665» ⟨rfl, rfl⟩ ca5761Opinion
    "ad13d88b0767fd867b2c76b6758107524159af441df0afaa8d7b2290218e6f75",
  replaceFacts ReviewedTexts.ca5768 «CA:5768@RTC5768.1972665» ⟨rfl, rfl⟩ ca5768Opinion
    "890b2839cf46b1af6482efae1600d286f0f8b8d0d4764e44956820a1c129f5dd",
  ofText ReviewedTexts.ca5781 ca5781Opinion
    "f19ea18d7ec02135af63c91884da39589ea61c1706040a282b8a5f35966b41fe",
  ofText ReviewedTexts.ca5783 ca5783Opinion
    "ba5f824d308da0f1446c077d48887e4c5268221f24173918fa5d981897eae1aa",
  ofText ReviewedTexts.ca41004 ca41004Opinion
    "ccb7aa87f7651a11a904652bb73d7a295208bcb22ea4e356ba5568d489d61fd0",
  ofText ReviewedTexts.ca41005 ca41005Opinion
    "7732fbb20589104dafdb0ac27acc43a0c0101b845c397f113a4da46b801be35a",
  ofText ReviewedTexts.ca41006 ca41006Opinion
    "0cea4190e9c6f686b3c5b1743c6cd493e727dae889e173808b1794a8f28d8773",
  replaceFacts ReviewedTexts.ca41007_2 «CA:41007.2@RTC41007.2.202351119» ⟨rfl, rfl⟩ ca41007_2Opinion
    "36dd12948d217f3d81a2ce97b21d7d186558dc51990c5ce33c2ca807366e9849",
  ofText ReviewedTexts.ca41007_4 ca41007_4Opinion
    "fa1220280e1efeff90df1aa37035b2a0bcdd9dcd207f92457f4490d081dc2f71",
  ofText ReviewedTexts.ca41008 ca41008Opinion
    "0035f5663d3dc91bc9973723effe56c9a9328ef4b784a4b3ad0796e2a9a60968",
  ofText ReviewedTexts.ca41010 ca41010Opinion
    "d72aa96660391320aadd856ca18e20dd44df6ec3e44c81295efda5063022aae7",
  ofText ReviewedTexts.ca41012 ca41012Opinion
    "c2b84289a4d6896d52802cd7585fa6347623b7a8bcad285da908f4384f7cbcc4",
  ofText ReviewedTexts.ca41013 ca41013Opinion
    "c01808e9fe5dfcd28d643fca6c009c25916f01d069649cdaddaf5a64f99beed5",
  record us11 us11Opinion
    "71a0c624b9af985185a5953344a89317b7e31701454525cbf788a0d57fecefe8",
  record us2002 us2002Opinion
    "6adbebc2f14aa243236926313bda0d9e7792890c453cabbbb2c57a86999e0fc5",
  record us2203 us2203Opinion
    "406ae1ce564ea6c6b30be19c5b8d268e818ab57f8654b1390845aaf1a4c0d19e",
  record us102 us102Opinion
    "fa36bb8999d4fa4c112226a87fda880d232967ced17abbdf1166c98b071af5ae",
  record us280e us280eOpinion
    "a4fe6164a092518ffb788dafa1f774d6e4fcdbcd89300b42e1c7628f30c77acb",
  ofText ReviewedTexts.ca6005 ca6005Opinion
    "4ad7bf3b1ce23410ef70bf1e1542091445fd881ea61e282d67253e7fabc65958",
  ofText ReviewedTexts.ca6013 ca6013Opinion
    "f61fed9c221e934324d0b08d4611f66a4c9ae1a35f383d16bbb30bae4f23864c",
  ofText ReviewedTexts.ca6016 ca6016Opinion
    "376095e705d55bfe307a06a9182414dfc7702c7c58db7eca6e7e56da77bbe605",
  ofText ReviewedTexts.ca6017 ca6017Opinion
    "0a12aa2599b0a023bcfac76394a743c897a9a7a17f4d61e911b0d8dfb71eef71",
  ofText ReviewedTexts.ca13303 ca13303Opinion
    "9314a5c21fce05a2fb4bbac3c8e316a76aec2254fa55daae692dacec4d6e68ca",
  record us1411 us1411Opinion
    "4516a3019de922ca20c4b9ce5b4a2d1328bb177a5460bd6679017677ee6012c7",
  record us1202 us1202Opinion
    "f3596cdde829f0ea3578dc06e10adfe3224575f227b22f10957b65ed55f9c1c4",
  record us7703 us7703Opinion
    "e902a6c4f1a66274b3c054b46eea4f260a366870af36e75e2f9cefc0bdb8054b",
  record us1001 us1001Opinion
    "8a840e79cecc3245d9fd409e1ccd527821401c1e066de6b7f443744c026ffc84",
  record us1011 us1011Opinion
    "0d77d7ea80108351da24a4bf31c8bfed32ac949d4198886396079cbc18175d8d",
  record us1091 us1091Opinion
    "eb5ef4aaf00f7e5a1a446da36d332ecd007c02aa32e1a3958cf478f9919ce3ce",
  record us1012 us1012Opinion
    "7c9929debf36b8ccf54e86f71b4312a12d9211b4741fd0d42d970b897dbc9708",
  record us1212 us1212Opinion
    "3f4b9f0cdd4e3aae4c273c3f1d37182831b4dd8c0f80b117b9f0e127cd37216e",
  record us151 us151Opinion
    "21ce2807ba27e3f3fd5acd84a0cfd983d568e4c4af74db9f974e90cbcb2faaa9",
  record us221 us221Opinion
    "fdae36f0e1fa9d5993935a48ee2c7ac0d49da383034eb977cb045b497bfabe90",
  record us7503 us7503Opinion
    "a6fbcb299e980b8f238305f619610f83c60e2bb3bdb22eb5cbdf2cebc99a65f7",
  record us7806 us7806Opinion
    "25350ddcddbeca2db21afb26274d4d63e6b738a795ca9b6240066f5b98593d6c",
  record us2 us2Opinion
    "c50cb447265051ff7c37272a84ae75b629a7a4386d64da3a4ccd79af53522229",
  record us63 us63Opinion
    "aabe33933c882d95c5691ab4555ac81d17dd66b4b8a43c6be90f010cdbdcd399",
  record ca17016 ca17016Opinion
    "908cb228d4098d2e9f0d30a59d332048179c614f57821440ecb79aa215f57e2f",
  record ca17017 ca17017Opinion
    "27e039bfc1e52d46adb4556b5c180936535f5b1e3f2f9ee8117061181ba9db9a",
  record ca17029 ca17029Opinion
    "fae8826411cd982f774a963159957bf54515fa26f6198b6f296dd980ba627df0",
  record ca17034 ca17034Opinion
    "d689610fa5d94a5621840d123e9e224e030f55f68633dab063336f477c163f7e",
  record ca17038 ca17038Opinion
    "e395e8d5b23be3b7364b94a83a3c53aaa17bc24e5f745ede4ae0169d3bab3094",
  record us3 us3Opinion
    "dee8debc9bb8c70bdb950f78936fd74b2af6dad8a55c2bf901cf0b2231053a14",
  record ca17048 ca17048Opinion
    "83153c5de5cdc94a73b45f9aa60c325d66037cdae2ee0f6c9e96101a9e76f50f",
  record ca17043 ca17043Opinion
    "bbd62874434640d9a62266fe628efd67d04381fd31c1711bbf7e34fc123e2d44",
  record us110 us110Opinion
    "efcb783d0d3c21662132fd0ffbac6a5acbd5560f1b8887078803fa563d606f1b",
  record us119 us119Opinion
    "2d9561121331a39490ed4f53d6104fe740843d6cb0691d04250ad1b6bae4ac35"
]

def theorems : List String := [
  "TaxLaw.CaliforniaRecordPeriods.confirmed_periods",
  "TaxLaw.CaliforniaRecordPeriods.covers_each_year",
  "TaxLaw.CaliforniaRecordPeriods.excess_months_rejected",
  "TaxLaw.CaliforniaRecordPeriods.excess_requires_full_elected_year",
  "TaxLaw.CaliforniaRecordPeriods.fifty_three_weeks",
  "TaxLaw.CaliforniaRecordPeriods.ordinary_presence_unchanged",
  "TaxLaw.CaliforniaRecordPeriods.out_of_state_does_not_erase_prior_duties",
  "TaxLaw.CaliforniaRecordPeriods.records_agree",
  "TaxLaw.CaliforniaRecordPeriods.several_ordinary_levies",
  "TaxLaw.CaliforniaRecordPeriods.weekly_agrees",
  "TaxLaw.IndependentFederalAlternatives.agreeLoan",
  "TaxLaw.IndependentFederalAlternatives.agreeSenior",
  "TaxLaw.IndependentFederalAlternatives.cut_by_remainder",
  "TaxLaw.IndependentFederalAlternatives.housing_and_rounding",
  "TaxLaw.IndependentFederalAlternatives.loan_agrees",
  "TaxLaw.IndependentFederalAlternatives.principal_and_interest",
  "TaxLaw.IndependentFederalAlternatives.reconciliation",
  "TaxLaw.IndependentFederalAlternatives.senior_agrees",
  "TaxLaw.IndependentFederalAlternatives.split_exact",
  "TaxLaw.IndependentResidualWash.agrees",
  "TaxLaw.IndependentResidualWash.all_pairs",
  "TaxLaw.IndependentResidualWash.dealer_and_calendar",
  "TaxLaw.IndependentResidualWash.six_month_edges",
  "TaxLaw.IndependentSYearCarry.agrees",
  "TaxLaw.IndependentSYearCarry.all_years",
  "TaxLaw.IndependentSYearCarry.elapsed_years",
  "TaxLaw.IndependentSYearCarry.fifth_year_and_proration",
  "TaxLaw.IndependentSYearCarry.netting_and_zero",
  "TaxLaw.IndependentSYearCarry.ratable_limit",
  "TaxLaw.IndependentSYearCarry.zero_capacity",
  "TaxLaw.StandardFilingDifferences.agrees",
  "TaxLaw.StandardFilingDifferences.amounts_agree",
  "TaxLaw.StandardFilingDifferences.limitations",
  "TaxLaw.StandardFilingDifferences.printed_examples",
  "TaxLaw.StandardFilingDifferences.separate_and_head",
  "TaxLaw.StandardFilingDifferences.worksheet_5_1",
  "TaxLaw.StandardFilingDifferences.worksheet_window",
  "TaxLaw.WorkplaceReports.attachments_agree",
  "TaxLaw.WorkplaceReports.charges_agree",
  "TaxLaw.WorkplaceReports.lessor_has_separate_facts",
  "TaxLaw.WorkplaceReports.periodic_meals",
  "TaxLaw.CheckFederalUniformBasis.agrees",
  "TaxLaw.CheckFederalUniformBasis.both_uniform_sources",
  "TaxLaw.CheckFederalUniformBasis.direct_term_or_entire_property",
  "TaxLaw.CheckFederalUniformBasis.election_requires_2010",
  "TaxLaw.CheckFederalUniformBasis.listed_obligation",
  "TaxLaw.CheckFederalUniformBasis.supplemental_agrees",
  "TaxLaw.CheckFederalUniformBasis.traded_stock_and_deferred_payment",
  "TaxLaw.CheckFederalUniformBasis.transferred_whole",
  "TaxLaw.CheckWirelineService.agrees",
  "TaxLaw.CheckWirelineService.cases_by_service_and_feature",
  "TaxLaw.CheckWirelineService.feature_cannot_use_site_capability",
  "TaxLaw.CheckWirelineService.mixed_site_extension",
  "TaxLaw.CheckWirelineService.single_endpoint_october",
  "TaxLaw.CheckWirelineService.statutory_text",
  "TaxLaw.FilingDisputes.different_home_periods",
  "TaxLaw.FilingDisputes.joint_rates_ordinary_phaseout",
  "TaxLaw.FilingDisputes.late_2025_storm_reaches_taxable_income",
  "TaxLaw.FilingDisputes.separate_aged_spouse_checkbox",
  "TaxLaw.FilingDisputes.special_head_still_married_under_7703",
  "TaxLaw.FilingDisputes.treaty_dependent_interval",
  "TaxLaw.FilingDisputes.treaty_worksheet_amounts",
  "TaxLaw.IndependentBasis.all_facts",
  "TaxLaw.IndependentBasis.all_methods",
  "TaxLaw.IndependentBasis.amended_declared_lots",
  "TaxLaw.IndependentBasis.complete_comparison",
  "TaxLaw.IndependentBasis.covered_before_enrollment",
  "TaxLaw.IndependentBasis.designated_or_first",
  "TaxLaw.IndependentBasis.disposal_dates",
  "TaxLaw.IndependentBasis.initial_cost",
  "TaxLaw.IndependentBasis.method_agrees",
  "TaxLaw.IndependentBasis.methods_agree",
  "TaxLaw.IndependentBasis.plan_2011",
  "TaxLaw.IndependentBasis.seller_tax",
  "TaxLaw.IndependentBasis.share_price",
  "TaxLaw.IndependentBasis.single_account_protected",
  "TaxLaw.IndependentBasis.transfer_charge",
  "TaxLaw.IndependentCaliforniaTerms.compare_window",
  "TaxLaw.IndependentCaliforniaTerms.nine_months_exactly",
  "TaxLaw.IndependentCaliforniaTerms.october_retrospective_credit",
  "TaxLaw.IndependentCaliforniaTerms.place_agrees",
  "TaxLaw.IndependentCaliforniaTerms.repeal_agrees",
  "TaxLaw.IndependentCaliforniaTerms.resident_agrees",
  "TaxLaw.IndependentCaliforniaTerms.series_agrees",
  "TaxLaw.IndependentCaliforniaTerms.series_cutoff",
  "TaxLaw.IndependentCaliforniaTerms.suit_after_repeal",
  "TaxLaw.IndependentCaliforniaTerms.timing_agrees",
  "TaxLaw.IndependentCapital.all_books",
  "TaxLaw.IndependentCapital.allowed1211",
  "TaxLaw.IndependentCapital.amounts1222",
  "TaxLaw.IndependentCapital.calendar_anniversary",
  "TaxLaw.IndependentCapital.gross1222",
  "TaxLaw.IndependentCapital.long_loss_after_1986",
  "TaxLaw.IndependentCapital.only_paragraph_a1_is_removed",
  "TaxLaw.IndependentCapital.transaction1222",
  "TaxLaw.IndependentCarry.all_books",
  "TaxLaw.IndependentCarry.corporate_before_after",
  "TaxLaw.IndependentCarry.eligible_1256",
  "TaxLaw.IndependentCarry.foreign_loss_and_fund",
  "TaxLaw.IndependentCarry.ordinary_and_elected",
  "TaxLaw.IndependentCarry.signed_income",
  "TaxLaw.IndependentCarry.split_deficit",
  "TaxLaw.IndependentCarry.zero_and_senior",
  "TaxLaw.IndependentCompanyEstate.company_agrees",
  "TaxLaw.IndependentCompanyEstate.company_bases",
  "TaxLaw.IndependentCompanyEstate.connection_agrees",
  "TaxLaw.IndependentCompanyEstate.estate_agrees",
  "TaxLaw.IndependentCompanyEstate.estate_roles",
  "TaxLaw.IndependentCompanyEstate.initial_year_window",
  "TaxLaw.IndependentCompanyEstate.possession_and_individual_qualification",
  "TaxLaw.IndependentCompanyEstate.timely_first_withdrawal",
  "TaxLaw.IndependentDeadlines.calendar_days",
  "TaxLaw.IndependentDeadlines.construction_agrees",
  "TaxLaw.IndependentDeadlines.deadline_agrees",
  "TaxLaw.IndependentDeadlines.july_elections",
  "TaxLaw.IndependentDeadlines.possession_office",
  "TaxLaw.IndependentDeadlines.return_and_estimate",
  "TaxLaw.IndependentGiftExpenses.expense_agrees",
  "TaxLaw.IndependentGiftExpenses.gift_agrees",
  "TaxLaw.IndependentGiftExpenses.no_state_ban",
  "TaxLaw.IndependentGiftExpenses.one_income_one_attribution",
  "TaxLaw.IndependentGiftExpenses.prior_exclusion",
  "TaxLaw.IndependentGiftExpenses.prior_refusal",
  "TaxLaw.IndependentGiftExpenses.property_and_income",
  "TaxLaw.IndependentGiftExpenses.separate_business",
  "TaxLaw.IndependentLoan.all_qualified_repayments",
  "TaxLaw.IndependentLoan.earlier_rounding",
  "TaxLaw.IndependentLoan.exact_half_only",
  "TaxLaw.IndependentLoan.half_dollar_boundaries",
  "TaxLaw.IndependentLoan.household_amount",
  "TaxLaw.IndependentLoan.interest_agrees",
  "TaxLaw.IndependentLoan.interest_debt",
  "TaxLaw.IndependentLoan.interest_exact",
  "TaxLaw.IndependentLoan.kept_amount",
  "TaxLaw.IndependentLoan.new_rule_agrees",
  "TaxLaw.IndependentLoan.preserve_fractional_cents",
  "TaxLaw.IndependentLoan.preserves_prior_run",
  "TaxLaw.IndependentLoan.prior_accounts",
  "TaxLaw.IndependentLoan.prior_net",
  "TaxLaw.IndependentLoan.prior_rule_agrees",
  "TaxLaw.IndependentLoan.rounded_amount",
  "TaxLaw.IndependentLoan.section529_principal",
  "TaxLaw.IndependentLoan.separate_accounts",
  "TaxLaw.IndependentLoan.unknown_principal_status",
  "TaxLaw.IndependentNIIT.all_years",
  "TaxLaw.IndependentNIIT.investment_net",
  "TaxLaw.IndependentNIIT.line13",
  "TaxLaw.IndependentNIIT.line17_or21",
  "TaxLaw.IndependentNIIT.line19",
  "TaxLaw.IndependentNIIT.trust_net",
  "TaxLaw.IndependentNIIT.trust_rate_at_limit",
  "TaxLaw.IndependentSenior.all_people",
  "TaxLaw.IndependentSenior.deduction",
  "TaxLaw.IndependentSenior.housing_only",
  "TaxLaw.IndependentSenior.identical_amounts",
  "TaxLaw.IndependentSenior.individual_numbers",
  "TaxLaw.IndependentStock.all_facts",
  "TaxLaw.IndependentStock.available_gain",
  "TaxLaw.IndependentStock.filing",
  "TaxLaw.IndependentStock.line18_and_6251",
  "TaxLaw.IndependentStock.september_cutoff",
  "TaxLaw.IndependentStock.small_redemption",
  "TaxLaw.IndependentTables.Federal.table_result",
  "TaxLaw.IndependentTables.Health.additional_result",
  "TaxLaw.IndependentTables.State.table_result",
  "TaxLaw.IndependentTables.group_and_individual",
  "TaxLaw.IndependentTables.separate_lump_sum",
  "TaxLaw.IndependentWash.across_accounts",
  "TaxLaw.IndependentWash.all_facts",
  "TaxLaw.IndependentWash.annual_matches",
  "TaxLaw.IndependentWash.retirement_and_overflow",
  "TaxLaw.IndependentWash.short_against_owned_shares",
  "TaxLaw.IndependentWash.trader_and_dealer",
  "TaxLaw.IndependentWorkplace.benefit_result",
  "TaxLaw.IndependentWorkplace.camp_is_a_location_rule",
  "TaxLaw.IndependentWorkplace.campus_housing_example",
  "TaxLaw.IndependentWorkplace.campus_rent",
  "TaxLaw.IndependentWorkplace.employees_and_family",
  "TaxLaw.IndependentWorkplace.lease_result",
  "TaxLaw.IndependentWorkplace.partial_month_and_notice",
  "TaxLaw.LoanRounding.decreasing",
  "TaxLaw.LoanRounding.household_decreasing",
  "TaxLaw.MarriageBoundaries.annual_test_changes_income_tax",
  "TaxLaw.MarriageBoundaries.children_evaluated_individually",
  "TaxLaw.MarriageBoundaries.part_year_separation",
  "TaxLaw.ReturnRounding.borrower_exact_ratio",
  "TaxLaw.ReturnRounding.borrower_half_dollar",
  "TaxLaw.ReturnRounding.three_children_credit",
  "TaxLaw.ReviewedAssetsFamily.Marriage.date_of_measurement",
  "TaxLaw.ReviewedAssetsFamily.Marriage.household_conditions",
  "TaxLaw.ReviewedAssetsFamily.Marriage.proved",
  "TaxLaw.ReviewedAssetsFamily.Marriage.same_child_for_both_tests",
  "TaxLaw.ReviewedAssetsFamily.Sale.deferred_balance",
  "TaxLaw.ReviewedAssetsFamily.Sale.gain_and_loss_accounts",
  "TaxLaw.ReviewedAssetsFamily.Sale.immediate_or_later_gift",
  "TaxLaw.ReviewedAssetsFamily.Sale.independent_worksheet",
  "TaxLaw.ReviewedAssetsFamily.Sale.origin_components",
  "TaxLaw.ReviewedAssetsFamily.Sale.proved",
  "TaxLaw.ReviewedAssetsFamily.Sale.receipt_components",
  "TaxLaw.ReviewedFiling.death_candidates",
  "TaxLaw.ReviewedFiling.majority_of_total",
  "TaxLaw.ReviewedFiling.order_of_statuses",
  "TaxLaw.ReviewedFiling.parents_residing_elsewhere",
  "TaxLaw.ReviewedFiling.personal_household",
  "TaxLaw.ReviewedFiling.proved",
  "TaxLaw.ReviewedFiling.qualifying_home_member",
  "TaxLaw.ReviewedFiling.qualifying_survivor_child",
  "TaxLaw.ReviewedFiling.surviving_priority",
  "TaxLaw.ReviewedFiling.two_prior_years",
  "TaxLaw.ReviewedStandard.both_boxes",
  "TaxLaw.ReviewedStandard.corrected_eye_and_field",
  "TaxLaw.ReviewedStandard.floor_plus_excess",
  "TaxLaw.ReviewedStandard.gross_less_deductions",
  "TaxLaw.ReviewedStandard.original_or_valid_amendment",
  "TaxLaw.ReviewedStandard.proved",
  "TaxLaw.ReviewedStandard.reverse_election",
  "TaxLaw.ReviewedStandard.senior_amount",
  "TaxLaw.ReviewedStandard.spouse_age_and_blindness",
  "TaxLaw.ReviewedStandard.standard_sum",
  "TaxLaw.ReviewedStandard.statutory_zero_cases",
  "TaxLaw.SectionReviews.ca17016",
  "TaxLaw.SectionReviews.ca17017",
  "TaxLaw.SectionReviews.ca17029",
  "TaxLaw.SectionReviews.ca17034",
  "TaxLaw.SectionReviews.ca17038",
  "TaxLaw.SectionReviews.ca17043",
  "TaxLaw.SectionReviews.ca17048",
  "TaxLaw.SectionReviews.cannot_transfer",
  "TaxLaw.SectionReviews.signature_required",
  "TaxLaw.SectionReviews.us1001",
  "TaxLaw.SectionReviews.us1011",
  "TaxLaw.SectionReviews.us1012",
  "TaxLaw.SectionReviews.us102",
  "TaxLaw.SectionReviews.us1091",
  "TaxLaw.SectionReviews.us11",
  "TaxLaw.SectionReviews.us110",
  "TaxLaw.SectionReviews.us119",
  "TaxLaw.SectionReviews.us1202",
  "TaxLaw.SectionReviews.us1211",
  "TaxLaw.SectionReviews.us1212",
  "TaxLaw.SectionReviews.us1222",
  "TaxLaw.SectionReviews.us1411",
  "TaxLaw.SectionReviews.us151",
  "TaxLaw.SectionReviews.us2",
  "TaxLaw.SectionReviews.us2002",
  "TaxLaw.SectionReviews.us2203",
  "TaxLaw.SectionReviews.us221",
  "TaxLaw.SectionReviews.us280e",
  "TaxLaw.SectionReviews.us3",
  "TaxLaw.SectionReviews.us63",
  "TaxLaw.SectionReviews.us7503",
  "TaxLaw.SectionReviews.us7703",
  "TaxLaw.SectionReviews.us7806",
  "TaxLaw.Signed8949.agrees",
  "TaxLaw.Signed8949.annual_agrees",
  "TaxLaw.Signed8949.broker_example",
  "TaxLaw.Signed8949.columns_balance",
  "TaxLaw.Signed8949.nonnegative_matches",
  "TaxLaw.Signed8949.only_legacy_entries",
  "TaxLaw.Signed8949.writer_checks",
  "TaxLaw.Signed8949.writer_net",
  "TaxLaw.WholeRacing.annual_due_agrees",
  "TaxLaw.WholeRacing.annual_levy_iff",
  "TaxLaw.WholeRacing.assessed_collector",
  "TaxLaw.WholeRacing.charge_is_stud_fee",
  "TaxLaw.WholeRacing.copies_and_retention",
  "TaxLaw.WholeRacing.county_projection",
  "TaxLaw.WholeRacing.each_board_duty",
  "TaxLaw.WholeRacing.entire_calendar_year",
  "TaxLaw.WholeRacing.foal_and_comparable_fees",
  "TaxLaw.WholeRacing.has_levy_iff",
  "TaxLaw.WholeRacing.levy_precedes_collection",
  "TaxLaw.WholeRacing.location_agrees",
  "TaxLaw.WholeRacing.owners_records_agree",
  "TaxLaw.WholeRacing.remit_tax_with_copy",
  "TaxLaw.WholeRacing.request_to_third_party",
  "TaxLaw.WholeRacing.scope_matters_for_due_and_records",
  "TaxLaw.WholeRacing.site_edges",
  "TaxLaw.WholeRacing.statutory_home",
  "TaxLaw.WholeRacing.surviving_foal",
  "TaxLaw.WholeRacing.transferred_tax_two_districts"
]

def certificates := entries.filterMap (certify endorsements)

def lookup (key : String) := entries.find? (·.id.key == key)

/-- Select the detailed form only when all its fields round trip.
    All requests still pass the edition, year and input checks in evaluate. -/
def evaluate (req : Json) (proof : Bool) : Except String Json := do
  let key ← (← req.getObjVal? "statute").getObjValAs? String "key"
  let facts ← req.getObjVal? "facts"
  let reviewed := ((lookup key).map (·.site)).filter (·.sourceModule == `TaxLaw.SectionReviews)
  for site in [ReviewQuestions.lookup key, reviewed].filterMap id do
    if let .ok x := site.rule.decode facts then
      if facts == site.rule.encode x then
        return ← StatutoryCheck.evaluate [site] req proof
  StatutoryCheck.evaluate StatutoryCases.sites req proof

end TaxLaw.SectionReviews
