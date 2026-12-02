import TaxLaw.MarketEntries
import TaxLaw.CoalDefault

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for AgencyFunds.Relation
deriving instance Repr, ToJson, FromJson for AgencyFunds.Premium
inductive BargainingTerms where
  | national | retiree | contributions | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Agreement1988 where
  | national | equivalent | funded | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive MinerAssignment where
  | recentTwo | recent | longest | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure MiningSecurity where
  contributedDuring1988 : Bool := false
  inactiveJuly2005 : Bool := false
  controlledJuly1992 : Bool := false
  parentPublicUS : Bool := false
  parentSolidary : Bool := false
  parentPayment : Nat := 0
  capitalized : Nat := 0
  signedActuaryFiling : Bool := false
  daysSinceFiling : Nat := 0
  laborDisapproved : Bool := false
  balanceWithEarnings : Nat := 0
  completed : Bool := false
  eligibleSecurityFormPurposeAndTerm : Bool := false
  security : Nat := 0
  oneYear : Nat := 0
  fiveYearsElapsed : Bool := false
  deriving Repr, ToJson, FromJson
structure MineFunding where
  plan : AgencyFunds.PlanCheck
  premium : AgencyFunds.Premium
  relation : AgencyFunds.Relation
  agreement : Agreement1988
  useDate : California.Date
  planBeginYear : Nat
  dueFailure : AgencyFunds.CoalDelay
  security : MiningSecurity := {}
  bargaining : BargainingTerms := .national
  plan404c : Bool := true
  pension : Bool := false
  bcoaCeased : Bool := false
  legalSignatoryPeriods : Bool := true
  jobMostRecentTwoYears : Bool := false
  jobMostRecent : Bool := false
  prior1978Longest : Bool := false
  successorTransfer : Bool := false
  revoked : Bool := false
  relatedGuarantee : Bool := false
  assigned : Bool := false
  reviewPending : Bool := false
  /-- The Commissioner found an assignment error on review under §9706(f)(2). -/
  reviewError : Bool := false
  reviewNotice : Option California.Date := none
  workInformation : Option California.Date := none
  providerQualified : Bool := true
  costContainmentStandards : Bool := false
  successorLast : Bool := false
  lastSignatory : Bool := true
  collateralChapterClaim : Bool := false
  adjustment : Int := 0
  firstPlanFebruary : Bool := false
  unassigned : Nat := 0
  legacyContribution : Nat := 0
  priorAvailableCredits : Nat := 0
  precedingFebruaryPremium : Nat := 0
  basePaidNet1991 : Nat := 0
  baseIndividuals1991 : Nat := 0
  medicalIncreaseBps : Nat := 0
  replacement : Nat := 0
  allAnnualPremiums : Nat := 0
  administrationReserve : Nat := 0
  transferReduction : Nat := 0
  carryElected : Nat := 0
  interestElected : Nat := 0
  required1992 : Nat := 0
  received1992 : Nat := 0
  monthly1992 : Nat := 0
  enrolled1992 : Nat := 0
  sharePotential : Nat := 0
  totalPotential : Nat := 1
  collateral1992 : Nat := 0
  deriving Repr, ToJson, FromJson

def historicParent (x : MineFunding) :=
  let s := x.security
  x.agreement == .none && s.contributedDuring1988 && s.inactiveJuly2005 &&
    s.controlledJuly1992 && s.parentPublicUS
def combinedParent (x : MineFunding) :=
  let s := x.security
  historicParent x && s.parentSolidary && s.parentPayment ≥ s.capitalized &&
    s.signedActuaryFiling && s.daysSinceFiling ≥ 90 && !s.laborDisapproved
def individualParent (x : MineFunding) :=
  let s := x.security
  historicParent x && s.parentSolidary && s.eligibleSecurityFormPurposeAndTerm && s.security == s.oneYear
def miningClass (x : MineFunding) : MinerAssignment :=
  if !AgencyFunds.combined x.plan.beneficiary || !x.legalSignatoryPeriods ||
     !x.plan.beneficiary.qualifyingOperatorOrRelatedInBusiness || x.revoked ||
     (AgencyFunds.reassess x.planBeginYear (x.agreement != .none)).1 then .none
  else if x.jobMostRecentTwoYears then .recentTwo
  else if x.jobMostRecent then .recent
  else if x.prior1978Longest then .longest
  else .none

-- The premium/share inputs come from the official, corrected assignment rolls.
-- When historic totals are supplied, recompute the CPI-adjusted beneficiary amount.
def miningPremium (x : MineFunding) : AgencyFunds.Premium :=
  let p := x.premium
  let unit := if x.baseIndividuals1991 == 0 then p.perEligible else
    x.basePaidNet1991*(10000+x.medicalIncreaseBps)/(x.baseIndividuals1991*10000)+x.replacement
  if x.planBeginYear < 2006 then
    {p with perEligible := unit, required402 := unit*x.unassigned, transferred9705b := 0}
  else {p with perEligible := unit}

structure MineBudget where
  coverage : Option AgencyFunds.PlanAnswer
  related : Bool
  assignment : MinerAssignment
  revokedFractionPercent : Nat
  annualPremium : Nat
  monthlyNumerator : Nat
  deductible : Nat
  maximumHealthBenefits : Nat
  allowedReserve : Nat
  lastMonthly : Nat
  backstop : Nat
  lastSecurity : Nat
  combinedParentAlone : Bool
  individualParentAlone : Bool
  commonBalanceRefund : Nat
  securityReleasable : Bool
  reviewRequest : Option California.Date
  penalty : Option AgencyFunds.CoalInvoice
  deriving Repr, DecidableEq, ToJson

def minerBudget (x : MineFunding) : MineBudget :=
  let enrolled := (AgencyFunds.classifyPlan x.plan).toOption
  let p := miningPremium x
  let signed := x.agreement != .none
  let (total,denom) := AgencyFunds.annual p
  let death := p.shareNumerator*p.deathActuarial
  let fraction := (AgencyFunds.reassess x.planBeginYear signed).2
  let amount := if x.firstPlanFebruary then ((total-death)*67+100*death)/(denom*100)
    else total*fraction/(denom*100)
  let adjusted := ((amount : Int)+x.adjustment).toNat
  let annual := if x.assigned && fraction != 0 then adjusted-x.priorAvailableCredits else 0
  let monthly := if x.firstPlanFebruary then 0 else annual+x.precedingFebruaryPremium
  let reserve := min x.administrationReserve (x.allAnnualPremiums/20)
  let benefits := x.allAnnualPremiums+x.transferReduction+x.carryElected+x.interestElected-p.deathActuarial-reserve
  let last := x.lastSignatory || x.successorLast
  let alternative := if last then x.monthly1992*x.enrolled1992 else 0
  let backstop := if last && signed then (x.required1992-x.received1992)*x.sharePotential/x.totalPotential else 0
  let parent := individualParent x
  ⟨enrolled,AgencyFunds.related x.relation,miningClass x,fraction,annual,monthly,annual+alternative*12+backstop,
    benefits,reserve,alternative,backstop,if last && signed then x.collateral1992 else 0,
    combinedParent x,parent,
    if combinedParent x && x.security.completed then x.security.balanceWithEarnings else 0,
    parent && (x.security.completed || x.security.fiveYearsElapsed),
    x.workInformation.map (California.Statute.plusDays 30),(AgencyFunds.penalty x.dueFailure).toOption⟩

def miningLiabilities (x : MineFunding) : Option MineBudget := do
  let a := minerBudget x
  guard (a.coverage.isSome && a.penalty.isSome && x.useDate.valid &&
    x.premium.shareDenominator > 0 && x.premium.shareNumerator ≤ x.premium.shareDenominator &&
    x.totalPotential > 0 && x.sharePotential ≤ x.totalPotential)
  return a

def survivorBill : MineFunding :=
  {plan := AgencyFunds.retire 9 30, premium := ⟨1200,4,600,4000,3200,1,4⟩,
    relation := ⟨true,false,false,false,false,false⟩, agreement := .national,
    useDate := ⟨2025,10,25⟩,planBeginYear := 2025,assigned := true,
    dueFailure := AgencyFunds.missed 30 false,allAnnualPremiums := 18000,administrationReserve := 940,
    monthly1992 := 135,enrolled1992 := 1,required1992 := 2000,received1992 := 1800,
    sharePotential := 1,totalPotential := 4}

theorem plan_backstop_and_cure :
    (minerBudget survivorBill).annualPremium = 5150 ∧
    (minerBudget survivorBill).allowedReserve = 900 ∧
    (minerBudget survivorBill).backstop = 50 ∧
    ((minerBudget survivorBill).penalty.map (·.liableLike4980B)) = some 0 ∧
    ((minerBudget {survivorBill with dueFailure := AgencyFunds.missed 31 false}).penalty.map (·.liableLike4980B)) =
      some 6200 := by decide +kernel

def mineActorsRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let q := x.plan.beneficiary
  let r := x.relation
  let signed := x.agreement != .none
  let last := x.lastSignatory || x.successorLast
  let a := x.assigned
  let health := v.coverage.any (·.combinedHealth)
  let gap := v.coverage.any (·.alternative1992)
  let parent := historicParent x
  let onset : California.Date := ⟨1992,10,24⟩

  List.flatten
    [[[ok (x.bargaining != .none)]],
     List.replicate 3 [ok (x.plan404c && !x.pension)],
     [[ok (x.plan404c && !x.pension && q.retirementDate.year < 1976)],
      [ok (x.plan404c && !x.pension && q.retirementDate.year ≥ 1976)],
      [ok (x.plan404c && x.pension && q.retirementDate.year < 1976)],
      [ok (x.plan404c && x.pension && q.retirementDate.year ≥ 1976)],
      [ok gap],
      [ok health],
      [ok (x.bargaining != .none)],
      [ok (x.bargaining != .none)],
      [ok (x.bargaining == .national)],
      [ok (x.bargaining == .retiree || x.bargaining == .contributions)],
      [ok (x.bargaining == .retiree)],
      [ok (x.bargaining == .contributions)],
      [traceIf true "UMWA and BCOA"],
      [ok (x.bargaining == .national)],
      [ok (x.bargaining != .none)],
      [ok (x.bargaining != .none)],
      [ok v.related],
      [ok (v.related && r.group52a)],
      [ok (v.related && r.commonControl52b)],
      [ok (v.related && r.coalVentureWithEligibleEmployees && !r.limitedPartnerOnly)],
      [ok (v.related && r.succeededToSpecifiedPerson)],
      [checkIf v.related "July 20, 1992 or immediately before cessation"],
      [ok signed],
      [ok (x.agreement == .national)],
      [ok (x.agreement == .equivalent)],
      [ok (x.agreement == .funded)],
      [ok last],
      [ok a],
      [ok x.successorTransfer],
      [ok q.qualifyingOperatorOrRelatedInBusiness]],
     List.replicate 4 [ok r.specialPurchaserExceptionEstablished],
     [[ok parent],
      [dateIf true onset]]]

def combinedTrusteesRows (x : MineFunding) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let first := x.firstPlanFebruary
  let onset : California.Date := ⟨1992,10,24⟩

  List.flatten
    [[[dateIf true (California.Statute.plusDays 60 onset)],
      [dateIf true ⟨1993,2,1⟩]],
     List.replicate 4 [traceIf true "Welfare and multiemployer plan"],
     [[traceIf true "§501(a) exemption"],
      [countIf true 7],
      [countIf true 2],
      [countIf true 2],
      [countIf true 3],
      [traceIf true "Same appointment process"],
      [ok x.bcoaCeased],
      [dateIf first ⟨1993,9,30⟩]]]

def combinedBenefitBudgetRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let q := x.plan.beneficiary
  let p := miningPremium x
  let health := v.coverage.any (·.combinedHealth)
  let death := v.coverage.any (·.combinedDeath)

  List.flatten
    [[[ok health],
      [ok health],
      [ok death],
      [ok health]],
     List.replicate 4 [val true v.maximumHealthBenefits],
     [[val true p.deathActuarial],
      [val true v.allowedReserve],
      [val true v.maximumHealthBenefits],
      [val true x.transferReduction]],
     List.replicate 3 [val true x.carryElected],
     [[val true x.interestElected],
      [ok x.providerQualified],
      [dateIf health ⟨1993,2,1⟩],
      [ok death],
      [ok death],
      [val true v.allowedReserve],
      [ok health],
      [ok health],
      [ok (health && !q.relatedBeneficiary)],
      [ok (health && q.relatedBeneficiary)]]]

def minePremiumRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let p := miningPremium x
  let t := x.security
  let signed := x.agreement != .none
  let a := x.assigned
  let f := x.dueFailure
  let rate (b : Bool) (n : Nat) := ratioIf b (n*p.shareNumerator : Nat) p.shareDenominator
  let premium (b : Bool) := val b v.annualPremium
  let before := x.planBeginYear < 2006
  let first := x.firstPlanFebruary
  let transition := signed && x.planBeginYear ≤ 1994
  let parent := historicParent x
  let upfront := v.combinedParentAlone
  let late := AgencyFunds.activeFailure f
  let onset : California.Date := ⟨1992,10,24⟩

  List.flatten
    [[[premium a],
      [val a (p.perEligible*p.eligibleAssigned)],
      [rate a p.deathActuarial],
      [rate a (p.required402-p.transferred9705b)],
      [ok (a && v.related && !upfront)],
      [premium a],
      [val a (p.perEligible*p.eligibleAssigned)],
      [val true p.perEligible],
      [ratioIf (x.baseIndividuals1991 > 0) x.basePaidNet1991 x.baseIndividuals1991],
      [val true x.basePaidNet1991],
      [countIf true x.baseIndividuals1991],
      [ratioIf true x.medicalIncreaseBps 10000],
      [val true x.replacement],
      [rate a p.deathActuarial],
      [rate (a && before) (p.perEligible*x.unassigned)],
      [rate (a && !before) (p.required402-p.transferred9705b)],
      [rate (a && !before) (p.required402-p.transferred9705b)],
      [countIf true 3],
      [checkIf true "Allocate by prior nonadministrative expenditures"],
      [val true x.interestElected],
      [valueIf a x.adjustment],
      [val true x.carryElected],
      [val true x.carryElected],
      [val true x.interestElected],
      [val true v.maximumHealthBenefits],
      [rate a 1],
      [rate a 1]],
     List.replicate 3 [rate (a && x.planBeginYear ≥ 1994) 1],
     [[rate (a && x.planBeginYear ≥ 2007) 1],
      [ratioIf (a && !first) v.monthlyNumerator 12, countIf a 25],
      [premium a],
      [dateIf true (California.Statute.plusDays 60 onset)],
      [val (signed && first) x.legacyContribution],
      [val transition x.legacyContribution],
      [ok (transition && late)],
      [val (signed && first) x.priorAvailableCredits]],
     List.replicate 4 [val signed x.priorAvailableCredits],
     [[premium first],
      [premium first],
      [checkIf first "Initial contributions and funding"],
      [checkIf first "Initial contributions and funding"],
      [ok upfront],
      [ok upfront],
      [ok (a && upfront)],
      [ok (v.related && upfront)],
      [ok t.parentSolidary],
      [premium upfront],
      [ok parent],
      [ok parent],
      [ok t.contributedDuring1988],
      [ok (!signed)],
      [ok t.inactiveJuly2005],
      [ok t.controlledJuly1992],
      [ok t.parentPublicUS],
      [ok (parent && x.successorTransfer)],
      [ok t.controlledJuly1992],
      [val (t.parentPayment ≥ t.capitalized) t.parentPayment],
      [val (t.parentPayment ≥ t.capitalized) t.parentPayment]],
     List.replicate 3 [ok t.signedActuaryFiling],
     [[ok (t.daysSinceFiling ≥ 90 && !t.laborDisapproved)]],
     List.replicate 4 [val upfront t.balanceWithEarnings],
     [[val (upfront && t.completed) v.commonBalanceRefund]]]

def mineTransfersRows (x : MineFunding) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n
  let p := miningPremium x
  let first := x.firstPlanFebruary
  let trans := AgencyFunds.initialAmount x.useDate
  let onset : California.Date := ⟨1992,10,24⟩

  List.flatten
    [[[val (trans > 0) trans],
      [val (x.useDate.stamp == 19930201) trans],
      [val (x.useDate.stamp == 19931001) trans],
      [val (x.useDate.stamp == 19941001) trans],
      [val (x.useDate == onset) 210000000],
      [val (trans > 0) trans],
      [val (x.useDate.stamp == 19930201) trans],
      [val (trans > 0 && !first) trans],
      [checkIf (trans > 0) "Restricted use"],
      [val (trans > 0) 0]],
     List.replicate 4 [traceIf (trans > 0) "Protected transfer with no employer income or reversion"],
     [[val true p.transferred9705b],
      [val true p.transferred9705b]]]

def minerAssignmentRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let q := x.plan.beneficiary
  let signed := x.agreement != .none
  let a := x.assigned
  let premium (b : Bool) := val b v.annualPremium
  let onset : California.Date := ⟨1992,10,24⟩

  List.flatten
    [[[ok (v.assignment != .none)]],
     List.replicate 3 [ok (v.assignment == .recentTwo)],
     List.replicate 3 [ok (v.assignment == .recent)],
     [[ok (v.assignment == .longest)],
      [ok v.related],
      [ok v.related]],
     List.replicate 4 [ok (!x.legalSignatoryPeriods || !q.qualifyingOperatorOrRelatedInBusiness)],
     [[ok x.successorTransfer, ok x.relatedGuarantee],
      [dateIf true (California.Statute.plusDays 20 onset)]],
     List.replicate 4 [traceIf a "Restricted disclosure and interagency verification"],
     [[day x.reviewNotice],
      [day x.reviewNotice],
      [day (x.reviewNotice.map (California.Statute.plusDays 30))],
      [day v.reviewRequest]],
     [[traceIf x.reviewError "Notify and reconsider assignment"],
      [traceIf x.reviewError
        "Notify the operator and Combined Fund trustees. The trustees must offset all premiums paid for the beneficiary under section 9704 against the operator's premiums or repay them if none are due."],
      [traceIf x.reviewError "Notify and reconsider assignment"]],
     [[ok (!x.reviewError && !x.reviewPending && x.workInformation.isSome)],
      [ok (!x.reviewPending && x.workInformation.isSome)],
      [premium x.reviewPending],
      [checkIf a "Independent civil rights"],
      [traceIf a "Restricted disclosure and interagency verification"]],
     List.replicate 3 [ok (x.planBeginYear ≥ 2007 && !signed)],
     [[ok x.successorTransfer, ok x.relatedGuarantee],
      [countIf (!signed) v.revokedFractionPercent],
      [countIf (!signed && x.planBeginYear == 2007) 55],
      [countIf (!signed && x.planBeginYear == 2008) 40],
      [countIf (!signed && x.planBeginYear == 2009) 15]]]

def minerPenaltyRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let f := x.dueFailure
  let late := AgencyFunds.activeFailure f

  List.flatten
    [[[ok (late && !x.collateralChapterClaim)],
      [ok (late && x.collateralChapterClaim)],
      [val late (AgencyFunds.fullCharge f)]],
     List.replicate 3 [countIf late (f.dueToPaidDayDifference+1)],
     [[countIf late f.approvedIgnorancePeriodDays],
      [ok (late && AgencyFunds.cured f)],
      [ok (AgencyFunds.canWaive f)],
      [ok (late && AgencyFunds.cured f)],
      [val (AgencyFunds.canWaive f) f.discretionaryWaiverGrantedDollars],
      [val v.penalty.isSome (AgencyFunds.net f)],
      [val v.penalty.isSome (AgencyFunds.net f)]]]

def employerMinerPlanRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let q := x.plan.beneficiary
  let t := x.security
  let last := x.lastSignatory || x.successorLast
  let company := v.coverage.any (·.employerDuty)
  let parent := historicParent x
  let secured := v.individualParentAlone

  List.flatten
    [[[ok (company && q.inEmployerPlanFeb1_1993)],
      [ok (company && !q.inEmployerPlanFeb1_1993)],
      [ok company],
      [ok (company && v.related && !secured)],
      [ok secured],
      [ok secured],
      [ok (last && parent)],
      [ok (last && v.related && parent)],
      [ok t.parentSolidary],
      [traceIf secured "Common parent exclusively liable"]],
     List.replicate 4 [ok t.eligibleSecurityFormPurposeAndTerm],
     [[val (t.security == t.oneYear) t.security],
      [ok t.eligibleSecurityFormPurposeAndTerm],
      [ok t.eligibleSecurityFormPurposeAndTerm],
      [val v.securityReleasable t.balanceWithEarnings],
      [ok (v.securityReleasable && t.completed)],
      [ok (v.securityReleasable && t.fiveYearsElapsed)],
      [ok x.costContainmentStandards],
      [checkIf company "Level and duration protections"],
      [ok company],
      [ok x.successorLast],
      [ok x.successorLast],
      [ok x.successorTransfer, ok x.relatedGuarantee]]]

def alternativeMinerPlanRows (x : MineFunding) : TradeRows :=
  let v := minerBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let q := x.plan.beneficiary
  let signed := x.agreement != .none
  let last := x.lastSignatory || x.successorLast
  let company := v.coverage.any (·.employerDuty)
  let gap := v.coverage.any (·.alternative1992)
  let secured := v.individualParentAlone

  List.flatten
    [List.replicate 5 [traceIf gap "Separate multiemployer welfare plan"],
     List.replicate 4 [val true x.received1992],
     [[ok gap],
      [ok gap],
      [ok (gap && q.eligibleButForChapterBasedOn1993Service)],
      [ok (gap && !q.actuallyReceivesRequiredCoverage)],
      [ok (gap && q.relatedBeneficiary)],
      [ok gap]],
     List.replicate 9 [ok x.costContainmentStandards],
     [[ok (last && company && x.costContainmentStandards)]],
     List.replicate 4 [ok x.costContainmentStandards],
     [[ok (last && signed)],
      [val (last && signed) v.lastMonthly],
      [val (last && signed) v.lastSecurity],
      [val signed v.backstop],
      [val last x.monthly1992],
      [val last x.monthly1992],
      [val signed v.backstop],
      [val (last && !signed) v.lastMonthly],
      [ok (last && v.related && !secured), ok secured],
      [val last (12*v.lastMonthly+v.backstop)],
      [ok (last && signed)]]]

def coalClaimsRows (x : MineFunding) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[checkIf true "ERISA §4301 civil enforcement"],
   [ok (!x.collateralChapterClaim)],
   [ok x.collateralChapterClaim]]

def mineBenefitsCalcRule (k : String) (x : MineFunding) : Option (Resolution MineBudget) := do
  guard (["US:9701","US:9702","US:9703","US:9704","US:9705","US:9706","US:9707","US:9711","US:9712","US:9721"].contains k)
  let r ← miningLiabilities x
  return .onlyWhen true r r

theorem mineBenefitsCalc_exact (k : String) (x : MineFunding) (r : MineBudget) :
    resolve (mineBenefitsCalcRule k) x = some r ↔ permits (mineBenefitsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MineBenefitsQuestion where
  | mineActors (facts : MineFunding)
  | combinedTrustees (facts : MineFunding)
  | combinedBenefitBudget (facts : MineFunding)
  | minePremium (facts : MineFunding)
  | mineTransfers (facts : MineFunding)
  | minerAssignment (facts : MineFunding)
  | minerPenalty (facts : MineFunding)
  | employerMinerPlan (facts : MineFunding)
  | alternativeMinerPlan (facts : MineFunding)
  | coalClaims (facts : MineFunding)
  deriving Repr, ToJson, FromJson

def mineBenefitsPlan : MineBenefitsQuestion → Plan TradeEffect
  | .mineActors x => ⟨"US:9701",mineActorsRows x⟩
  | .combinedTrustees x => ⟨"US:9702",combinedTrusteesRows x⟩
  | .combinedBenefitBudget x => ⟨"US:9703",combinedBenefitBudgetRows x⟩
  | .minePremium x => ⟨"US:9704",minePremiumRows x⟩
  | .mineTransfers x => ⟨"US:9705",mineTransfersRows x⟩
  | .minerAssignment x => ⟨"US:9706",minerAssignmentRows x⟩
  | .minerPenalty x => ⟨"US:9707",minerPenaltyRows x⟩
  | .employerMinerPlan x => ⟨"US:9711",employerMinerPlanRows x⟩
  | .alternativeMinerPlan x => ⟨"US:9712",alternativeMinerPlanRows x⟩
  | .coalClaims x => ⟨"US:9721",coalClaimsRows x⟩

abbrev mineBenefitsRule := readPlan mineBenefitsPlan
theorem mineBenefits_cases (k : String) (x : MineBenefitsQuestion) (v : Judgments TradeEffect) :
    resolve (mineBenefitsRule k) x = some v ↔ permits (mineBenefitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
