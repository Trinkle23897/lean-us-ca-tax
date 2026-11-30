import TaxLaw.MandatoryPlanDistributions
import TaxLaw.NoticeAndPensionRights
import TaxLaw.BenefitsUnderOrdersAndHCE

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

structure EmployeeFundTrust where
  domesticAndExclusiveQualifiedKind : Bool := true
  planContributions : Bool := true
  exclusiveUntilSatisfied : Bool := true
  onlyDiversionMultiemployerMistakeOrWithdrawalExcess : Bool := false
  mistakeOnQualificationOrExemption : Bool := false
  determined : Option Date := none
  refunded : Option Date := none
  minimum410 : Bool := true
  quartersPassing410 : Nat := 0
  nondiscriminatory : Bool := true
  vesting411 : Bool := true
  subject411BeforeE2 : Bool := true
  forfeituresRaiseBenefit : Bool := false
  government : Bool := false
  pre1996Grandfather : Bool := false
  db : Bool := false
  topHeavy : Bool := false
  compensation : Nat := 0
  payNewestFirst : List Nat := []
  employerYears : Nat := 0
  annualEmployerDerivedFederalBenefit : Nat := 0
  deriving Repr, ToJson, FromJson

def refund401Limit (p : EmployeeFundTrust) : Option Date := do
  let d ← p.determined
  guard (d.valid && p.onlyDiversionMultiemployerMistakeOrWithdrawalExcess && !p.mistakeOnQualificationOrExemption)
  return ISO.afterMonths d 6

def protected401Refund (p : EmployeeFundTrust) :=
  (refund401Limit p).any (fun d => p.refunded.any (fun t =>
    t.valid && p.determined.any (fun start => start.stamp ≤ t.stamp) && t.stamp ≤ d.stamp))

def employeeFundLimit (p : EmployeeFundTrust) :=
  if p.government && p.pre1996Grandfather then 520000 else 350000

def trustIntroduction401 (p : EmployeeFundTrust) : List Finding :=
  let rule := instructionIf true
  let lastRefund := refund401Limit p
  let exception := protected401Refund p
  let quarter := p.quartersPassing410 == 4
  let covered := p.government || quarter || p.minimum410
  let base := p.domesticAndExclusiveQualifiedKind && p.planContributions &&
    (p.exclusiveUntilSatisfied || exception) && covered && (p.nondiscriminatory || p.government) &&
    p.vesting411 && !(p.db && p.forfeituresRaiseBenefit)
  let highest := (p.payNewestFirst.take 5).foldl max 0
  let totalOffset := min 35 p.employerYears * p.annualEmployerDerivedFederalBenefit
  [instructionIf base "U.S. stock bonus, pension or profit-sharing exclusive-benefit trust passes initial tests. Additional applicable requirements govern qualification." ++ instructionIf (!base) "Fails initial qualified trust requirements.",
   instructionIf p.planContributions "Include employee or employer funding, eligible §404(a)(3)(B) employer and §664(g) gratuitous transfers for distribution under plan.",
   instructionIf (p.exclusiveUntilSatisfied || exception) "Corpus and income protected through satisfaction." ++ optionalDate lastRefund,
   instructionIf covered "§410 participation and coverage.",
   instructionIf (p.nondiscriminatory || p.government) "Exclude §410(b)(3)(A),(C) employees from HCE comparison.",
   rule "Salaried or clerical class alone is permissible.",
   rule "Uniform relationship to §414(s) compensation alone is permissible.",
   rule "Allow disparity meeting subsection (l).",
   shareIf p.db (highest*35 - totalOffset) 35,
   amountIf p.db highest,
   shareIf p.db totalOffset 35,
   countIf p.db (min 35 p.employerYears),
   rule "Use §414(q)(4) employer compensation.",
   rule "Take final five years including separation year.",
   amountIf p.db highest,
   rule "Test aggregated plans together for discrimination.",
   rule "Different vesting rates permitted on uniform combined deductible employer contributions.",
   rule "Allow differences reflected in regulatory comparable benefit levels.",
   rule "Apply retirement age rules to nondiscrimination test.",
   rule "Treat Social Security retirement age as uniform.",
   rule "Social Security age terms alone do not make subsidized early retirement or survivor annuities unavailable.",
   instructionIf p.government "Government plan exempt from (3) and (4).",
   instructionIf quarter "One qualifying day per quarter suffices for entire year.",
   instructionIf (!p.vesting411) "§411 failure disqualifies trust.",
   instructionIf (p.db && p.forfeituresRaiseBenefit) "Forfeitures increasing employee benefits defeat qualification."]

inductive BenefitOffsetSource where
  | absent | crime | civilERISA | laborOrPBGC
  deriving Repr, ToJson, FromJson, DecidableEq

structure RetentionOfBenefit where
  vested : Nat := 0
  vestedBP : Nat := 0
  planLoanLien : Nat := 0
  spouse : Bool := false
  diedBeforeStart : Bool := false
  old404cPlan : Bool := false
  subject412 : Bool := false
  fullPaymentToSpouseOrPermittedBeneficiary : Bool := false
  lifeAnnuityElected : Bool := false
  coveredTransferAfter1984 : Bool := false
  separatelyUntransferred : Bool := false
  esop : Bool := false
  taxCreditEsop : Bool := false
  portion409h : Bool := false
  waiver : Option BeneficiaryOfWorker := none
  multiTitleIVException : Bool := false
  hypotheticalBefore : Nat := 0
  hypotheticalAfter : Nat := 0
  domesticOrder : Option FamilyPensionOrder := none
  irrevocable19740902 : Bool := false
  securedExemptLoan : Bool := false
  voluntaryRevocableNonadministrative : Bool := false
  payment : Nat := 0
  assigned : Nat := 0
  offsetBasis : BenefitOffsetSource := .absent
  expressOffset : Nat := 0
  owedPlan : Nat := 0
  witnessedConsentOrExcused : Bool := false
  spouseLiable : Bool := false
  retainsMinimumJointAndPreretirement : Bool := false
  actuarialJointAnnual : Nat := 0
  bornYear : Nat := 1950
  enteredYear : Nat := 1980
  normalAge : Nat := 65
  leftYear : Option Nat := none
  calendarYearPlan : Bool := true
  anotherDateElected : Bool := false
  profitSharing : Bool := false
  stockListed : Bool := false
  totalAssets : Nat := 0
  employerStockAssets : Nat := 0
  newspaperPublisher : Bool := false
  deriving Repr, ToJson, FromJson

def benefitStart401 (p : RetentionOfBenefit) : Option Date := do
  let y ← p.leftYear
  guard (!p.anotherDateElected && p.calendarYearPlan)
  let last := max y (max (p.bornYear + min 65 p.normalAge) (p.enteredYear + 10))
  return Statute.plusDays 60 ⟨last,12,31⟩

def dcSpouseRelief (p : RetentionOfBenefit) :=
  p.fullPaymentToSpouseOrPermittedBeneficiary && !p.lifeAnnuityElected &&
    (!p.coveredTransferAfter1984 || p.separatelyUntransferred)

def needsSurvivor401 (x : EmployeeFundTrust) (p : RetentionOfBenefit) :=
  let stock := p.portion409h && (p.taxCreditEsop || p.esop)
  !p.old404cPlan && (x.db || p.subject412 || !dcSpouseRelief p) && !(stock && dcSpouseRelief p)

def allowedBenefitOffset (x : EmployeeFundTrust) (p : RetentionOfBenefit) :=
  p.offsetBasis != .absent && p.expressOffset > 0 && p.owedPlan > 0 &&
    (!needsSurvivor401 x p || !p.spouse || p.waiver.any waiverOfSurvivor ||
      p.witnessedConsentOrExcused || p.spouseLiable || p.retainsMinimumJointAndPreretirement)

def rightsInEmployeePlan (x : EmployeeFundTrust) (p : RetentionOfBenefit) : List Finding :=
  let rule := instructionIf true
  let stock := p.portion409h && (p.taxCreditEsop || p.esop)
  let dcWaiver := dcSpouseRelief p
  let need := needsSurvivor401 x p
  let waived := p.waiver.any waiverOfSurvivor
  let pay := need && p.vested > 0 && !waived
  let order := p.domesticOrder.any qualifyingOrder
  let validOffset := allowedBenefitOffset x p
  let retained := validOffset && p.spouse && p.retainsMinimumJointAndPreretirement
  let allowedAssignment := p.irrevocable19740902 || p.securedExemptLoan ||
    (p.voluntaryRevocableNonadministrative && 10*p.assigned ≤ p.payment) || order || validOffset
  let cap := employeeFundLimit x
  let concentrated := !x.db && !p.profitSharing && !p.stockListed &&
    p.totalAssets > 0 && p.employerStockAssets*10 > p.totalAssets
  [rule "Owner-employee arrangements must also meet subsection (d).",
   instructionIf x.topHeavy "Require §416 compliance.",
   instructionIf (!x.government) "Include contingent top-heavy clauses subject to regulatory exceptions.",
   instructionIf x.topHeavy "Activate contingent terms.",
   instructionIf (!x.government) "Terms must satisfy §416.",
   instructionIf x.government "Exempt from contingent terms."] ++
  whenPlanApplies (x.subject411BeforeE2 && !x.government)
  [instructionIf need "Apply statutory survivor protections except valid §417 election.",
   instructionIf (pay && !p.diedBeforeStart) "Pay vested participant through qualified joint and survivor annuity.",
   instructionIf (pay && p.diedBeforeStart && p.spouse) "Pay spouse qualified preretirement survivor annuity.",
   rule "Determine protection for this separately accounted portion.",
   instructionIf x.db "Defined benefit coverage.",
   instructionIf (!x.db && p.subject412) "Funded contribution coverage.",
   instructionIf (!x.db && !p.subject412 && !dcWaiver) "Other contribution arrangement fails exclusion.",
   amountIf p.fullPaymentToSpouseOrPermittedBeneficiary (p.vested-p.planLoanLien),
   instructionIf dcWaiver "No election of life annuity.",
   instructionIf p.coveredTransferAfter1984 "Protected benefits continue through direct or indirect transfer.",
   instructionIf p.separatelyUntransferred "Apply transfer condition only to segregated transferred amounts and income.",
   instructionIf stock "Stock ownership portion.",
   instructionIf p.taxCreditEsop "§409(a) plan.",
   instructionIf p.esop "§4975(e)(7) plan.",
   instructionIf (stock && dcWaiver) "Exclude qualifying §409(h) benefit portion.",
   instructionIf stock "Require full death payment, no life election, and no covered transfer.",
   rule "One year of marriage through earlier of annuity start or death permissible.",
   instructionIf p.old404cPlan "Approved §404(c) plan substantially limited to pre-1976 former workers.",
   rule "Consult §417.",
   instructionIf waived "Valid participant waiver.",
   rule "Use statutory annuity, spousal consent and valuation definitions.",
   rule "Apply rules of §417.",
   amountIf (!p.multiTitleIVException) (p.hypotheticalBefore-p.hypotheticalAfter) ++ instructionIf (p.hypotheticalAfter < p.hypotheticalBefore && !p.multiTitleIVException) "Post-September 2, 1974 merger or transfer loses required termination benefit.",
   instructionIf (!allowedAssignment) "Bar assignment. Exceptions include preexisting irrevocable rights, specified voluntary payment assignments and exempt secured plan loans.",
   instructionIf order "Honor qualified domestic relations order under §414(p).",
   amountIf validOffset (min p.expressOffset p.owedPlan),
   instructionIf (p.offsetBasis != .absent) "Debt must arise from qualifying judgment or settlement.",
   instructionIf (p.offsetBasis == .crime) "Conviction involving this plan.",
   instructionIf (p.offsetBasis == .civilERISA) "Civil judgment in ERISA fiduciary violation or alleged violation action.",
   instructionIf (p.offsetBasis == .laborOrPBGC) "Labor or PBGC settlement over actual or alleged ERISA fiduciary violation.",
   amountIf (p.expressOffset > 0) p.expressOffset,
   instructionIf (need && p.spouse) "Require independent spouse protection for offset.",
   instructionIf (p.witnessedConsentOrExcused || waived) "Witnessed written consent, established excuse or §417 waiver.",
   instructionIf p.spouseLiable "Judgment or settlement requires spouse to pay plan for violation.",
   instructionIf retained "Reserve both statutory survivor rights.",
   instructionIf validOffset "This offset alone preserves §§401(a),(k),403(b),409(d) qualification.",
   instructionIf retained "Compute retained survivor annuity.",
   instructionIf retained "Assume employment ends at offset.",
   instructionIf retained "Value before offset.",
   instructionIf retained "Assume no commencement before normal retirement.",
   instructionIf retained "Use minimum required joint and survivor annuity.",
   instructionIf retained "Preretirement amount equals survivor portion.",
   shareIf retained p.actuarialJointAnnual 2,
   optionalDate (benefitStart401 p) ++ instructionIf (!p.calendarYearPlan && !p.anotherDateElected) "Begin by day 60 after latest applicable plan-year close.",
   countIf true (min 65 p.normalAge),
   countIf true (p.enteredYear+10),
   countIf p.leftYear.isSome (p.leftYear.getD 0),
   rule "Protect vested separated early retirees meeting service first. At required age pay at least actuarially reduced normal benefit.",
   rule "Protect benefits against later Social Security changes.",
   rule "Protect payments already in progress.",
   rule "Protect separated vested participants.",
   rule "Bar decreases from benefit or wage-base increases after later of September 2, 1974 and earlier applicable receipt or separation."] ++
  [rule "Require §415 benefit and contribution limits.",
   amountIf true (min x.compensation cap),
   amountIf true cap ++ instructionIf true "Ordinary base $200,000 indexed from third quarter 2001 in $5,000 steps.",
   rule "1982 repeal."] ++
  whenPlanApplies (x.subject411BeforeE2 && !x.government)
  [instructionIf (p.vestedBP ≥ 5000) "Employer benefit cannot be forfeited solely for withdrawing own funds except specified §411 pre-1974 proportionate forfeitures.",
   rule "Allow single-year termination distributions or full discontinuance for stock bonus or profit sharing. Defined benefit requires PBGC notice and approval or 90-day nonobjection."] ++
  [rule "1986 repeal.",
   instructionIf concentrated "Test non-profit-sharing defined contribution plan.",
   instructionIf (!p.stockListed) "Employer stock lacks established market.",
   ratioIf concentrated p.employerStockAssets p.totalAssets,
   instructionIf (concentrated && !p.newspaperPublisher) "§409(e) voting required." ++ instructionIf (concentrated && p.newspaperPublisher) "General circulation newspaper exception. Aggregate §414 employers only for market status.",
   rule "Apply §409(h),(o) to stock bonus plans including all employer securities held.",
   rule "Allow group trusts to include §818(a)(6) governmental or plan assets."]

def judgmentAndSpouse (protectedAmount : Bool) : RetentionOfBenefit :=
  { subject412 := true, spouse := true, offsetBasis := .civilERISA, expressOffset := 30000,
    owedPlan := 27000, actuarialJointAnnual := 50000, retainsMinimumJointAndPreretirement := protectedAmount }

theorem participant_judgment_requires_separate_spousal_safeguard :
    allowedBenefitOffset {} (judgmentAndSpouse false) = false ∧
    allowedBenefitOffset {} (judgmentAndSpouse true) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
