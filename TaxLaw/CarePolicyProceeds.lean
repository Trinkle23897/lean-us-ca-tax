import TaxLaw.MarketEntries
import TaxLaw.LongTermCare
import TaxLaw.HealthAccountLevies

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
deriving instance Repr, ToJson, FromJson for Conform.CareCoverage
deriving instance Repr, ToJson, FromJson for Conform.Rider
deriving instance Repr, ToJson, FromJson for Conform.Chronic
inductive RiderLimit where
  | trust401 | purchased401 | plan403a | contract403b | lifeEmployees | individualAccount | employerPlan | esopDividend | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CareStandard where
  | renewal | limits | extension | continuation | replacement | lapse | disclosure | underwriting | minimum | inflation | initialConditions | conditions | hospitalization
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DefaultCoverage where
  | paidUp | extended | shortened | similar | absent
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PublicCarePlan where
  | employee | spouse | relative | ineligible | privatePolicy
  deriving Repr, DecidableEq, ToJson, FromJson

structure CareContract where
  terms : Conform.CareCoverage
  patient : Conform.Chronic
  period : Conform.CarePeriod
  year : Nat := 2025
  listedStandardFailures : List CareStandard := []
  equivalentStateStandards : Bool := false
  properDisclosure : Bool := true
  levelPremium : Bool := false
  offeredNonlapse : DefaultCoverage := .absent
  captionedAndPermittedAdjustments : Bool := true
  publicEnrollment : PublicCarePlan := .privatePolicy
  planPublicAndRestricted : Bool := false
  secondaryPayerOnly : Bool := false
  employer : Bool := false
  personalCare : Bool := false
  necessary : Bool := true
  prescribed : Bool := true
  rider : Conform.Rider := .none
  ppa844Applies : Bool := true
  exclusion : RiderLimit := .none
  premiumDollars : Nat := 0
  againstCashValue : Bool := false
  surrenderOrCancellation : Bool := false
  deathRefund : Bool := false
  refund : Nat := 0
  totalPremiums : Nat := 0
  allowableExclusionOrDeduction : Nat := 0
  faultHistory : LongCareFaults := ⟨[],0⟩
  deriving Repr, ToJson, FromJson

def coveredNonlapse (x : CareContract) :=
  !x.levelPremium || (x.offeredNonlapse != .absent && x.captionedAndPermittedAdjustments)
def careConsumer (x : CareContract) :=
  x.equivalentStateStandards || (x.listedStandardFailures.isEmpty && x.properDisclosure && coveredNonlapse x)
def publicCare (x : CareContract) :=
  x.publicEnrollment != .privatePolicy && x.publicEnrollment != .ineligible && x.planPublicAndRestricted

def qualifiedCarePlan (x : CareContract) :=
  Conform.approved x.terms && careConsumer x &&
   (!(x.surrenderOrCancellation || x.deathRefund) || x.refund ≤ x.totalPremiums) &&
   (x.publicEnrollment == .privatePolicy || publicCare x)
def careRider (x : CareContract) : Conform.Rider :=
  if x.rider == .eligibleAnnuity && x.exclusion != .none then .excludedAnnuity else x.rider

def annualCareLimit (y : Nat) : Option Nat :=
  if y == 2025 then some 420 else if y == 2026 then some 430 else none

structure CareTreatment where
  eligibleContract : Bool
  federalSeparateRider : Bool
  californiaSeparateRider : Bool
  chronic : Bool
  eligibleService : Bool
  premiumBefore213Limit : Nat
  benefitLimit : Option Conform.LimitedCare
  surrenderIncome : Nat
  dutiesTax4980C : Nat
  deriving Repr, DecidableEq, ToJson

def careTreatment (x : CareContract) : CareTreatment :=
  let ok := qualifiedCarePlan x
  let chronic := Conform.ill x.patient
  let rider := careRider x
  let us := Conform.separateRider x.ppa844Applies rider
  let ca := Conform.separateRider false rider
  let refund := if ok && x.surrenderOrCancellation then
    Conform.onSurrenderOrCancellation x.refund x.allowableExclusionOrDeduction else 0
  let limit := if ok && chronic && Conform.validCare x.period then
    (annualCareLimit x.year).map (fun n => Conform.limitCare n x.period) else none
  ⟨ok,us,ca,chronic,Conform.service x.patient x.necessary x.prescribed,
    if ok && !(us && x.againstCashValue) then x.premiumDollars else 0,
    limit,refund,longCareCharge x.faultHistory⟩

def carePolicy (x : CareContract) : Option CareTreatment := do
  guard ((annualCareLimit x.year).isSome && !(x.deathRefund && x.surrenderOrCancellation))
  return careTreatment x
def retirementCoverage : CareContract :=
  {terms := ⟨true,false,true,false,true,true,[.eating,.toileting,.transferring,.bathing,.dressing]⟩,
   patient := ⟨true,[.eating,.bathing],90,false,false⟩,
   period := Conform.careYear 110000,rider := .eligibleAnnuity,premiumDollars := 1000,againstCashValue := true}

theorem care_annual_and_rider :
    ((careTreatment retirementCoverage).benefitLimit.map (·.taxableOthers)) = some 8075 ∧
    ((careTreatment {retirementCoverage with year := 2026}).benefitLimit.map (·.taxableOthers)) = some 4425 ∧
    (careTreatment retirementCoverage).premiumBefore213Limit = 0 ∧
    !(careTreatment retirementCoverage).californiaSeparateRider := by decide +kernel

def longCareTestsRows (x : CareContract) : TradeRows :=
  let v := careTreatment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := v.eligibleContract
  let c := x.terms
  let p := x.patient
  let t := x.period
  let total := t.periodicIncludingChronic101gToInsured+t.periodicIncludingChronic101gToOthers
  let q := v.benefitLimit
  let supplied (s : CareStandard) := ok (x.equivalentStateStandards || !x.listedStandardFailures.contains s)
  let paid (f : Conform.LimitedCare → Nat) := val q.isSome ((q.map f).getD 0)

  List.flatten
    [List.replicate 3 [ok a],
     [[ok (x.employer && a)],
      [val a v.premiumBefore213Limit]],
     List.replicate 3 [ok a],
     [[ok c.onlyQualified],
      [ok (!c.paysPrimaryMedicareExpenseOtherThanPeriodicBenefit)],
      [ok c.guaranteedRenewable]],
     List.replicate 4 [ok (!c.prohibitedCashOrBorrowing)],
     [[ok c.dividendsAndRefundsRestrictedExceptPermittedCappedRefunds],
      [ok (careConsumer x && c.consumerStandardsDisclosureAndNonforfeiture)],
      [val (a && total > 0) total],
      [ok x.secondaryPayerOnly],
      [ok x.secondaryPayerOnly],
      [val x.surrenderOrCancellation v.surrenderIncome],
      [ok v.eligibleService],
      [ok v.eligibleService],
      [ok v.chronic],
      [ok x.prescribed],
      [ok v.chronic],
      [ok (p.substantialAssistanceNeeded.eraseDups.length ≥ 2 && p.inabilityFromFunctionalLossDays ≥ 90)],
      [ok p.equivalentDisability],
      [ok p.severeCognitionSubstantialSupervision],
      [ok p.licensedCertificationLast12Months],
      [countIf true p.substantialAssistanceNeeded.eraseDups.length],
      [ok (p.substantialAssistanceNeeded.contains .eating)],
      [ok (p.substantialAssistanceNeeded.contains .toileting)],
      [ok (p.substantialAssistanceNeeded.contains .transferring)],
      [ok (p.substantialAssistanceNeeded.contains .bathing)],
      [ok (p.substantialAssistanceNeeded.contains .dressing)],
      [ok (p.substantialAssistanceNeeded.contains .continence)],
      [ok (c.evaluated.eraseDups.length ≥ 5)],
      [ok (x.personalCare && v.eligibleService)],
      [ok p.licensedCertificationLast12Months]],
     List.replicate 3 [val q.isSome total],
     [[paid (·.taxableInsured), paid (·.taxableOthers)],
      [paid (·.limitAfterReimbursement)],
      [paid (·.limitAfterReimbursement)],
      [paid (·.perDiem)],
      [val q.isSome t.incurredCosts],
      [val q.isSome t.reimbursed],
      [val q.isSome total],
      [val q.isSome total],
      [paid (·.exemptInsured), paid (·.exemptOthers)],
      [val q.isSome ((annualCareLimit x.year).getD 0)],
      [val q.isSome ((annualCareLimit x.year).getD 0)],
      [val q.isSome total],
      [ok v.federalSeparateRider],
      [ok v.federalSeparateRider],
      [val (a && v.federalSeparateRider && x.againstCashValue) 0],
      [ok v.federalSeparateRider],
      [ok (careRider x == .excludedAnnuity)],
      [ok (x.exclusion == .trust401)],
      [ok (x.exclusion != .none)],
      [ok (x.exclusion == .purchased401)],
      [ok (x.exclusion == .plan403a)],
      [ok (x.exclusion == .contract403b)],
      [ok (x.exclusion == .lifeEmployees)],
      [ok (x.exclusion == .individualAccount)],
      [ok (x.exclusion == .employerPlan)],
      [ok (x.exclusion == .esopDividend)]],
     List.replicate 4 [ok (publicCare x && a)],
     [[ok x.planPublicAndRestricted],
      [ok x.planPublicAndRestricted],
      [ok (x.planPublicAndRestricted && c.onlyQualified)],
      [ok x.planPublicAndRestricted],
      [ok (x.publicEnrollment == .employee)],
      [ok (x.publicEnrollment == .spouse)],
      [ok (x.publicEnrollment == .relative)],
      [ok (careConsumer x)],
      [ok (careConsumer x)],
      [ok x.properDisclosure],
      [ok (coveredNonlapse x)],
      [ok (careConsumer x)],
      [ok (careConsumer x)],
      [supplied .renewal],
      [supplied .limits],
      [supplied .extension],
      [supplied .continuation],
      [supplied .replacement],
      [supplied .lapse],
      [supplied .disclosure],
      [supplied .underwriting],
      [supplied .minimum],
      [supplied .inflation],
      [supplied .initialConditions],
      [ok (careConsumer x)],
      [supplied .conditions],
      [supplied .hospitalization]],
     List.replicate 4 [checkIf true "Applicable model provisions and Secretary's determination"],
     [[ok x.properDisclosure],
      [ok (coveredNonlapse x)],
      [ok (coveredNonlapse x)],
      [ok (x.levelPremium && x.captionedAndPermittedAdjustments)],
      [ok (x.levelPremium && x.captionedAndPermittedAdjustments)],
      [ok (coveredNonlapse x)],
      [ok (x.offeredNonlapse == .paidUp)],
      [ok (x.offeredNonlapse == .extended)],
      [ok (x.offeredNonlapse == .shortened)],
      [ok (x.offeredNonlapse == .similar)],
      [val true v.dutiesTax4980C, ok x.equivalentStateStandards]]]

def carePolicyLawCalcRule (k : String) (x : CareContract) : Option (Resolution CareTreatment) := do
  guard (["US:7702B"].contains k)
  let r ← carePolicy x
  return .onlyWhen true r r

theorem carePolicyLawCalc_exact (k : String) (x : CareContract) (r : CareTreatment) :
    resolve (carePolicyLawCalcRule k) x = some r ↔ permits (carePolicyLawCalcRule k) x r :=
  prescribed_effect _ _ _

inductive CarePolicyLawQuestion where
  | longCareTests (facts : CareContract)
  deriving Repr, ToJson, FromJson

def carePolicyLawPlan : CarePolicyLawQuestion → Plan TradeEffect
  | .longCareTests x => ⟨"US:7702B",longCareTestsRows x⟩

abbrev carePolicyLawRule := readPlan carePolicyLawPlan
theorem carePolicyLaw_cases (k : String) (x : CarePolicyLawQuestion) (v : Judgments TradeEffect) :
    resolve (carePolicyLawRule k) x = some v ↔ permits (carePolicyLawRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
