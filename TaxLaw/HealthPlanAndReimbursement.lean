import TaxLaw.MarketEntries
import TaxLaw.ReimbursementCredit
import TaxLaw.ExemptAndPlanReturns

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive ServiceOrg where
  | none | federalHMO | stateHMO | comparableHMO
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ContinuationBasis where
  | none | code | erisa | phs
  deriving Repr, DecidableEq, ToJson, FromJson

inductive MedicalFact where
  | ordinary | longTerm | longTermInsurance
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EligibilityRecord where
  | ownTest | familyTest | familyHistory | serviceInquiry | familyService | ageOrSex | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive GeneticProcedure where
  | qualifying | notDetecting | currentIllness | counseling | education | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive UnderwritingAct where
  | enrollment | pricing | exclusion | renewal | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ArrangementOffer where
  annualStart : California.Date
  firstEligible : California.Date
  coveredMonths : Nat
  family : Bool
  offeredAnnualOrPart : Nat
  smallEmployer : Bool := true
  noGroupOffer : Bool := true
  eligibleEmployee : Bool := true
  employerSoleFunder : Bool := true
  proofAndMedical : Bool := true
  sameTerms : Bool := true
  onlyPermittedVariation : Bool := false
  singleReferencePolicy : Bool := false
  writtenComplete : Option California.Date := none
  causeWithoutNeglect : Bool := false
  affected : Nat := 1
  earlierSameYearFailures : Nat := 0
  household2025 : Option HealthPlans.CoveredInput := none
  deriving Repr, ToJson, FromJson

-- Rev. Procs. 2024-40 §2.63 and 2025-32 §4.63.
def allowanceCeiling (x : ArrangementOffer) : Option Nat :=
  match x.annualStart.year with
  | 2025 => some (if x.family then 12800 else 6350)
  | 2026 => some (if x.family then 13100 else 6450)
  | _ => none

def uniformOffer (x : ArrangementOffer) :=
  x.sameTerms || (x.onlyPermittedVariation && x.singleReferencePolicy)
def validReimbursement (x : ArrangementOffer) :=
  x.coveredMonths > 0 && x.coveredMonths ≤ 12 && x.smallEmployer && x.noGroupOffer &&
    x.eligibleEmployee && x.employerSoleFunder && x.proofAndMedical && uniformOffer x &&
    (allowanceCeiling x).any (fun n => 12*x.offeredAnnualOrPart ≤ n*x.coveredMonths)
def timelyPlanNotice (x : ArrangementOffer) :=
  x.writtenComplete.any fun n => if x.firstEligible.stamp > x.annualStart.stamp
    then n.stamp ≤ x.firstEligible.stamp
    else (California.Statute.plusDays 90 n).stamp ≤ x.annualStart.stamp
def noticeShortfall (x : ArrangementOffer) : Nat :=
  let paid (count : Nat) := (returnFailureCharge
    {kind := .reimbursement, dueYear := x.annualStart.year, failures := count}).primaryCents
  if validReimbursement x && !timelyPlanNotice x && !x.causeWithoutNeglect
  then paid (x.earlierSameYearFailures+x.affected)-paid x.earlierSameYearFailures else 0

structure BenefitTaxPolicy where
  scope : HealthPlans.Scope
  publicHealthSection : Nat := 2704
  conflict : Bool := false
  selfFunded : Bool := false
  offer : Option ArrangementOffer := none
  provision : Nat := 9801
  coveredMedicalBenefits : Bool := true
  issuerLicensedRegulatedDistinct : Bool := true
  network : Bool := false
  hmo : ServiceOrg := .none
  cobra : ContinuationBasis := .none
  medical : MedicalFact := .ordinary
  placement : Bool := false
  dependent : Bool := false
  relativeDegree : Nat := 0
  information : EligibilityRecord := .other
  procedure : GeneticProcedure := .none
  pricing : UnderwritingAct := .other
  deriving Repr, ToJson, FromJson

def operativeScope (x : BenefitTaxPolicy) : HealthPlans.Scope :=
  match x.offer with
  | none => x.scope
  | some a => {x.scope with qualifiedSmallEmployerReimbursement := validReimbursement a}
def family9832 (x : BenefitTaxPolicy) :=
  x.dependent || (0 < x.relativeDegree && x.relativeDegree ≤ 4)
def record9832 (x : BenefitTaxPolicy) :=
  match x.information with
  | .ownTest | .serviceInquiry => true
  | .familyTest | .familyHistory | .familyService => family9832 x
  | _ => false
def phsReform (x : BenefitTaxPolicy) :=
  HealthPlans.applies 9815 (operativeScope x) && HealthPlans.phsApplies x.selfFunded x.publicHealthSection

structure EmployerBenefitsTax where
  generallySubject : Bool
  phsPartAApplies : Bool
  phsControlsConflict : Bool
  qualifiedArrangement : Bool
  annualCeiling : Option Nat
  proratedWholeDollarLimit : Option Nat
  reportedPermittedBenefit : Option Nat
  incrementalNoticeChargeCents : Nat
  household : Option HealthPlans.CoveredOutput
  family : Bool
  protectedInformation : Bool
  underwriting : Bool
  deriving Repr, DecidableEq, ToJson

def benefitPolicy (x : BenefitTaxPolicy) : Option EmployerBenefitsTax := do
  let s := operativeScope x
  let phs := phsReform x
  let mut h := none
  if let some a := x.offer then
    guard ((allowanceCeiling a).isSome && a.coveredMonths > 0 && a.coveredMonths ≤ 12 &&
      a.annualStart.valid && a.firstEligible.valid && !(a.writtenComplete.any (fun d => !d.valid)))
    if let some q := a.household2025 then
      guard (a.annualStart.year == 2025 && validReimbursement a &&
        q.arrangement.family == a.family && q.ffActualPermittedBenefit == a.offeredAnnualOrPart &&
        (q.selfSilverIfQSEHRA.filterMap id).length == a.coveredMonths)
      let t ← (HealthPlans.calculateBenefit q).toOption
      h := some t
  return ⟨HealthPlans.applies x.provision s,phs,phs && x.conflict,s.qualifiedSmallEmployerReimbursement,
    x.offer.bind allowanceCeiling,x.offer.bind (fun a => (allowanceCeiling a).map (fun n => n*a.coveredMonths/12)),
    if s.qualifiedSmallEmployerReimbursement then x.offer.map (·.offeredAnnualOrPart) else none,
    (x.offer.map noticeShortfall).getD 0,h,family9832 x,record9832 x,x.pricing != .other⟩

def sixMonthOffer : ArrangementOffer :=
  {annualStart := ⟨2025,1,1⟩,firstEligible := ⟨2025,7,1⟩,coveredMonths := 6,
    family := false,offeredAnnualOrPart := 3000,earlierSameYearFailures := 49,affected := 3}
def hrAccount : BenefitTaxPolicy :=
  {scope := HealthPlans.ordinary 30,
    offer := some {sixMonthOffer with household2025 := some (HealthPlans.qualifiesAt 500 6)}}
def planTermsExample : BenefitTaxPolicy :=
  {scope := HealthPlans.ordinary 80, conflict := true, relativeDegree := 4, information := .familyHistory}
theorem half_year_allowance :
    validReimbursement {sixMonthOffer with offeredAnnualOrPart := 3175} ∧
    !validReimbursement {sixMonthOffer with offeredAnnualOrPart := 3176} ∧
    noticeShortfall sixMonthOffer = 5000 ∧
    noticeShortfall {sixMonthOffer with writtenComplete := some ⟨2025,7,1⟩} = 0 := by
  decide +kernel

def incorporatedMarketReformRows (x : BenefitTaxPolicy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[countIf (phsReform x) x.publicHealthSection],
   [countIf (phsReform x) x.publicHealthSection],
   [traceIf (phsReform x && x.conflict) "Part A controls"],
   [ok (x.selfFunded && [2716,2718].contains x.publicHealthSection)]]

def reimbursementClassificationRows (x : BenefitTaxPolicy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let s := operativeScope x
  let present := x.offer.isSome
  let a := x.offer.getD sixMonthOffer
  let ceiling := (allowanceCeiling a).getD 0
  let reimbursement := s.qualifiedSmallEmployerReimbursement
  let b := s.benefit
  let k := HealthPlans.category b
  let exempt := HealthPlans.excepted s

  List.flatten
    [[[ok (!HealthPlans.applies x.provision s)],
      [ok s.governmental],
      [ok (s.participatingEmployeesFirstDay < 2 && x.provision != 9826)],
      [ok (k == 1)],
      [ok (k == 2 && exempt)],
      [ok (k == 2 && s.separateInstrument)],
      [ok (k == 2 && s.nonintegral)],
      [ok (k == 3 && exempt)],
      [ok (k == 3 && s.separateInstrument)],
      [ok (k == 3 && s.uncoordinated)],
      [ok (k == 3 && s.eventPaymentIndependent)],
      [ok (k == 4 && exempt)]],
     List.replicate 4 [ok reimbursement],
     [[ok (present && uniformOffer a)],
      [ok reimbursement],
      [ok (present && a.employerSoleFunder)],
      [ok (present && a.proofAndMedical)],
      [val present ceiling]],
     List.replicate 3 [ok (present && a.onlyPermittedVariation)],
     [[ok (present && a.singleReferencePolicy)],
      [ratioIf present (ceiling*a.coveredMonths : Nat) 12]],
     List.replicate 4 [val present ceiling],
     [[ok (present && a.eligibleEmployee)],
      [ok (present && a.eligibleEmployee)],
      [ok (present && a.smallEmployer && a.noGroupOffer)],
      [ok (present && a.smallEmployer)],
      [ok (present && a.noGroupOffer)],
      [val (present && reimbursement) a.offeredAnnualOrPart],
      [pay present (noticeShortfall a)],
      [ok (present && timelyPlanNotice a)],
      [val (present && reimbursement) a.offeredAnnualOrPart],
      [ok (present && timelyPlanNotice a)],
      [ok (present && timelyPlanNotice a)]]]

def groupPlanVocabularyRows (x : BenefitTaxPolicy) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := operativeScope x
  let reimbursement := s.qualifiedSmallEmployerReimbursement
  let b := s.benefit
  let k := HealthPlans.category b
  let g := record9832 x

  [[ok (s.isGroup5000b1 && !reimbursement)],
   [ok (x.coveredMedicalBenefits && k != 1)],
   [ok (x.coveredMedicalBenefits && k != 1)],
   [ok (k == 1)],
   [ok x.issuerLicensedRegulatedDistinct],
   [ok (x.hmo != .none)],
   [ok (x.hmo == .federalHMO)],
   [ok (x.hmo == .stateHMO)],
   [ok (x.hmo == .comparableHMO)],
   [ok (k != 0)],
   [ok (b == .accidentDisabilityOnly)],
   [ok (b == .liabilitySupplement)],
   [ok (b == .liability)],
   [ok (b == .workersComp)],
   [ok (b == .autoMedical)],
   [ok (b == .creditOnly)],
   [ok (b == .onSiteClinic)],
   [ok (b == .regulatoryIncidental)],
   [ok (b == .limitedDentalVision)],
   [ok (b == .longTermNursingHomeOrRelated)],
   [ok (b == .regulatoryLimited)],
   [ok (b == .onlySpecifiedIllness)],
   [ok (b == .fixedIndemnity)],
   [ok (k == 4)],
   [ok (x.cobra != .none)],
   [ok (x.cobra != .none)],
   [ok (x.cobra == .code)],
   [ok (x.cobra == .erisa)],
   [ok (x.cobra == .phs)],
   [ok s.governmental],
   [ok (x.medical == .ordinary)],
   [ok (x.medical == .longTerm)],
   [ok (x.medical == .longTermInsurance)],
   [ok x.network],
   [ok x.placement],
   [ok (family9832 x)],
   [ok x.dependent],
   [ok (0 < x.relativeDegree && x.relativeDegree ≤ 4)],
   [ok g],
   [ok (g && x.information == .ownTest)],
   [ok (g && x.information == .familyTest)],
   [ok (g && x.information == .familyHistory)],
   [ok (g && (x.information == .serviceInquiry || x.information == .familyService))],
   [ok (x.information == .ageOrSex)],
   [ok (x.procedure == .qualifying)],
   [ok (x.procedure == .notDetecting || x.procedure == .currentIllness)],
   [ok (x.procedure == .notDetecting)],
   [ok (x.procedure == .currentIllness)],
   [ok ([.qualifying,.counseling,.education].contains x.procedure)],
   [ok (x.procedure == .qualifying)],
   [ok (x.procedure == .counseling)],
   [ok (x.procedure == .education)],
   [ok (x.pricing != .other)],
   [ok (x.pricing == .enrollment)],
   [ok (x.pricing == .pricing)],
   [ok (x.pricing == .exclusion)],
   [ok (x.pricing == .renewal)]]

def planClassificationCalcRule (k : String) (x : BenefitTaxPolicy) : Option (Resolution EmployerBenefitsTax) := do
  guard (["US:9815","US:9831","US:9832"].contains k)
  let r ← benefitPolicy x
  return .onlyWhen true r r

theorem planClassificationCalc_exact (k : String) (x : BenefitTaxPolicy) (r : EmployerBenefitsTax) :
    resolve (planClassificationCalcRule k) x = some r ↔ permits (planClassificationCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PlanClassificationQuestion where
  | incorporatedMarketReform (facts : BenefitTaxPolicy)
  | reimbursementClassification (facts : BenefitTaxPolicy)
  | groupPlanVocabulary (facts : BenefitTaxPolicy)
  deriving Repr, ToJson, FromJson

def planClassificationPlan : PlanClassificationQuestion → Plan TradeEffect
  | .incorporatedMarketReform x => ⟨"US:9815",incorporatedMarketReformRows x⟩
  | .reimbursementClassification x => ⟨"US:9831",reimbursementClassificationRows x⟩
  | .groupPlanVocabulary x => ⟨"US:9832",groupPlanVocabularyRows x⟩

abbrev planClassificationRule := readPlan planClassificationPlan
theorem planClassification_cases (k : String) (x : PlanClassificationQuestion) (v : Judgments TradeEffect) :
    resolve (planClassificationRule k) x = some v ↔ permits (planClassificationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
