import TaxLaw.HouseholdDataExchange
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure PersonalFormDesign where
  yearBegins : Date
  copyFederalFigures : Bool
  attachFederalReturnOrPortions : Bool
  stateAdjustments : Bool
  comparableFederalSchedulesAppropriate : Bool
  deriving Repr, ToJson, FromJson
def permitsFederalFigures (q : PersonalFormDesign) :=
  (q.copyFederalFigures || q.attachFederalReturnOrPortions) && q.stateAdjustments
def returnDesignRows (src : String) (q : PersonalFormDesign) : Plan Effect :=
  let applies := q.yearBegins.valid && q.yearBegins.year ≥ 1987
  ⟨src,[directRow applies "Provide forms as simple as possible. Taxpayers may copy federal figures or attach federal material or both and make adjustments." ++
      [clause (applies && !permitsFederalFigures q) False (.review "Provide a federal-data route and room for required adjustments.")],
    directRow applies "Maximize reuse of federal figures. Choose paper, ink and design that ease preparation." ++
      directRow (applies && q.comparableFederalSchedulesAppropriate) "Reduce state schedules by attaching federal equivalents."]⟩
theorem federal_copy_or_attachment :
    permitsFederalFigures ⟨⟨2025,1,1⟩,false,true,true,true⟩ ∧
    !permitsFederalFigures ⟨⟨2025,1,1⟩,true,true,false,true⟩ := by decide +kernel

structure ShortFormIncome where
  year : Nat
  wages : Nat
  dividends : Nat
  interest : Nat
  pensions : Nat
  additionalBookletDistributions : Nat
  status : TaxableYear.Filing
  fullYearResidentNotBlind : Bool
  claimedDependents : Nat
  canBeClaimed : Bool
  modifiedStandardRequired : Bool
  onlyListedTypesCreditsAndPayments : Bool
  standardWithoutAdjustments : Bool
  otherBookletChecksConfirmed : Bool
  deriving Repr, ToJson, FromJson
def shortIncomeData (x : ShortFormIncome) : TaxableYear.IncomeType :=
  ⟨x.wages+x.dividends+x.interest+x.pensions,x.additionalBookletDistributions,x.status,x.fullYearResidentNotBlind,
   x.claimedDependents,x.canBeClaimed,x.modifiedStandardRequired,x.onlyListedTypesCreditsAndPayments,
   x.standardWithoutAdjustments,x.otherBookletChecksConfirmed⟩
def shortFormRows (src : String) (x : ShortFormIncome) : Plan Effect :=
  let q := shortIncomeData x
  let band := x.year ≥ 2005 && TaxableYear.legalBand q
  let guide := TaxableYear.shortReturn q
  let row := directRow
  ⟨src,[
    row band "Within the statutory Form 540 2EZ option for filing status and total income." ++
      row (band && x.year == 2025 && guide.toOption.any (·.eligibleUnderTheseInstructions))
        "Also eligible under the 2025 booklet and supplied facts." ++
      [clause (band && (x.year != 2025 || !guide.toOption.any (·.eligibleUnderTheseInstructions))) False
        (.review "Check further form restrictions under the applicable year's instructions.")],
    row true "Statutory total uses taxable wages, dividends, interest and pension income." ++
      [clause True False (.cents (100*q.taxableWagesDividendsInterestAndPension))],
    row true "Legislative Analyst must study with FTB and report to the Legislature." ++
      [clause True False (.deadline ⟨2008,1,1⟩)],
    row true "Report use counts.",row true "Assess simplification for eligible taxpayers.",
    row true "Assess impact on personal income tax administration."]⟩
def shortFormRecord : ShortFormIncome := ⟨2025,98000,1000,500,500,1,.single,true,0,false,false,true,true,true⟩
theorem form_and_instruction_limits :
    let q := shortFormRecord
    TaxableYear.legalBand (shortIncomeData q) ∧ !TaxableYear.filingGuide (shortIncomeData q) ∧
    TaxableYear.filingGuide (shortIncomeData {q with additionalBookletDistributions := 0}) ∧
    TaxableYear.legalBand (shortIncomeData {q with status := .mfj, wages := 198000}) ∧
    !TaxableYear.legalBand (shortIncomeData {q with status := .mfs}) := by decide +kernel

structure PrincipalResidencePeriod where
  first : Date
  last : Option Date
  principalUnder121 : Bool
  county : String
  deriving Repr, ToJson, FromJson
structure ResidenceAtFiling where
  filingDate : Date
  residentPersonalReturn : Bool
  residences : List PrincipalResidencePeriod
  deriving Repr, ToJson, FromJson
def filingResidenceCounty (q : ResidenceAtFiling) : Option String := do
  guard (q.filingDate.valid && q.filingDate.year ≥ 2021 && q.residentPersonalReturn)
  let active := q.residences.filter fun r => r.principalUnder121 && r.first.valid && r.first.stamp ≤ q.filingDate.stamp &&
    r.last.all (fun d => d.valid && q.filingDate.stamp ≤ d.stamp)
  match active with
  | [residence] => return residence.county
  | _ => none
def residenceFormRows (src : String) (q : ResidenceAtFiling) : Plan Effect :=
  let county := filingResidenceCounty q
  ⟨src,[directRow q.residentPersonalReturn "Provide space for principal residence address and county.",
    directRow county.isSome (county.getD "") ++
      [clause (q.residentPersonalReturn && county.isNone) False (.review "Identify a unique principal residence at filing.")],
    directRow q.residentPersonalReturn "Use the IRC section 121 meaning of principal residence."]⟩
def residenceFilingCase : ResidenceAtFiling :=
  ⟨⟨2025,1,1⟩,true,[⟨⟨2024,1,1⟩,some ⟨2024,12,31⟩,true,"Alameda"⟩,⟨⟨2025,1,1⟩,none,true,"Santa Clara"⟩]⟩
theorem move_uses_filing_date :
    filingResidenceCounty residenceFilingCase = some "Santa Clara" ∧
      filingResidenceCounty {residenceFilingCase with filingDate := ⟨2024,12,31⟩} = some "Alameda" := by decide +kernel

structure PaperlessOutreach where
  currentYear : Nat
  eligibleYearsKnownToFTB : List Nat
  choseOtherMethod : Bool
  reportingTaxYear : Nat
  programCostCents : Nat
  paperlessReturns : Nat
  calEITCReturnsAmongThem : Nat
  potentialSavingsCents : Nat
  deriving Repr, ToJson, FromJson
def mandatoryPaperlessNotice (x : PaperlessOutreach) :=
  x.currentYear < 2027 && TaxableYear.historyEITC x.currentYear x.eligibleYearsKnownToFTB
def paperlessRows (src : String) (x : PaperlessOutreach) : Plan DisclosureAnswer :=
  let active := x.currentYear ≥ 2023 && x.currentYear < 2027
  let notify := mandatoryPaperlessNotice x
  let year := active && (x.reportingTaxYear == 2023 || x.reportingTaxYear == 2024)
  let row := recordRow
  ⟨src,[row notify "Notify of FTB paperless options including CalFile, free preparation including VITA, and CalEITC.",
    row notify "FTB chooses form and manner, including electronic communication, to encourage timely federal and state filing.",
    row notify "Coordination with government and nonprofits permitted.",
    row (active && x.choseOtherMethod) "No adverse inference from forgoing CalFile or choosing another filing method.",
    row active "Apply these definitions.",row active "CalEITC is the section 17052 credit.",
    row notify "FTB information shows eligibility in one of the three prior taxable years.",
    row year "Report to the Legislature by tax year under Government Code section 9795." ++
      [clause year False (.fiscalLabel x.reportingTaxYear),clause year False (.due ⟨2026,1,1⟩)],
    [clause year False (.sumCents x.programCostCents)],[clause year False (.people x.paperlessReturns)],
    row year "Analyze discernible notification efficacy and impact.",
    [clause (year && x.calEITCReturnsAmongThem ≤ x.paperlessReturns) False (.people x.calEITCReturnsAmongThem),
     clause (year && x.calEITCReturnsAmongThem > x.paperlessReturns) False (.review "Check the CalEITC subset of FTB paperless returns.")],
    [clause year False (.sumCents x.potentialSavingsCents)],row true "Repealed January 1, 2027."]⟩
def paperlessCase : PaperlessOutreach := ⟨2025,[2022],true,2024,600000,950,300,1200000⟩
theorem three_prior_years_and_sunset :
    mandatoryPaperlessNotice paperlessCase ∧
    !mandatoryPaperlessNotice {paperlessCase with eligibleYearsKnownToFTB := [2021,2025]} ∧
    !mandatoryPaperlessNotice {paperlessCase with currentYear := 2027, eligibleYearsKnownToFTB := [2026]} := by decide +kernel
end TaxLaw.StateProcedureLaw
