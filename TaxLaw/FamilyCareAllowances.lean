import TaxLaw.PlacementCreditReading
import TaxLaw.CareProof
import TaxLaw.EffectiveCare

namespace TaxLaw.BusinessCreditsLaw
open Lean JointCondition
open TaxCode.Individual (Filing)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for JointCondition.Possession

/-- Optional independent 2021 or 2026 §21 / §129 computation. All
    income is measured in that year, with §21 marital categories and
    providers, care expenses, plan usage, the credit's earned income
    and AGI after assistance already established. Excludes arrears,
    multi-year plan balances and 2020 benefit carryforward relief. -/
structure OtherCareYear where
  afterAssistanceAGI : Int
  plan : PersonalCredit.Plan
  eligiblePeople : Nat
  lesserEarnings21 : Nat
  afterForeignTax : Nat
  domesticHomeOverHalf : Bool
  territory : JointCondition.Possession := .neither
  sameYearFullFactsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def assistanceIncomeLimit (p : PersonalCredit.Plan) :=
  if p.effectiveFiling == .mfj || p.effectiveFiling == .mfs then min p.earned p.spouseEarned else p.earned
def assistanceForYear (y : Nat) (p : PersonalCredit.Plan) :=
  if p.qualifiedPlanAndProvider then min p.qualifiedCost
    (min p.paidByPlan (min (assistanceIncomeLimit p) (assistanceCap y p.effectiveFiling))) else 0

theorem assistance_matches_original (p : PersonalCredit.Plan) :
    assistanceForYear 2025 p = PersonalCredit.excludable p := by
  unfold assistanceForYear
  rw [(benefit_years p.effectiveFiling).1]
  rfl

structure AnnualCareBenefit where
  exclusion : Nat
  addedWages : Nat
  creditExpenses : Nat
  applicablePercent : Nat
  used : Nat
  refund : Nat
  grant : Nat
  deriving DecidableEq, Repr, ToJson

def additionalCare (year : Nat) (q : OtherCareYear) : Option AnnualCareBenefit := do
  let p := q.plan
  guard (q.sameYearFullFactsConfirmed && (year == 2021 || year == 2026) &&
    (q.eligiblePeople > 0 || p.qualifiedCost == 0))
  let f := p.effectiveFiling
  let excluded := assistanceForYear year p
  let base := if f == .mfs then 0 else
    min q.lesserEarnings21 (min (p.qualifiedCost-excluded) (limitCare false year q.eligiblePeople excluded))
  let rate := (pctUS year (f == .mfj) q.afterAssistanceAGI).toNat
  let amount := DRD.ratio rate 100 base
  let (grant,refund,ordinary) := if year == 2021 then
    allocate2021 q.territory q.domesticHomeOverHalf amount else (0,0,amount)
  return ⟨excluded,p.paidByPlan-excluded,base,rate,min q.afterForeignTax ordinary,refund,grant⟩

/-- The dated, independently auditable 2025 file supplies the current
    claim. Optional other-year estimates never enter the return. -/
structure CareCostFacts where
  currentFile : CareFile
  prior2021 : Option OtherCareYear := none
  amendment2026 : Option OtherCareYear := none
  employeeOwnsWholeBusiness : Bool := false
  partnershipMember401c1 : Bool := false
  onsiteUsesAndValue : List (Nat × Nat) := []
  regulationValue : Option Nat := none
  deriving Repr, ToJson, FromJson

structure FamilyCarePosting where
  employerAward : Award
  federalExpenseByService : List Nat
  caExpenseByService : List Nat
  requestedUS : Nat
  requestedCA : Nat
  usedCA : Nat
  taxes : FamilyClaimAccount
  deriving Repr, DecidableEq, ToJson

abbrev FacilityReturn := CareFile × Option Payments.Prepaid

def withCarePayments (q : FacilityReturn) : Option FamilyCarePosting := do
  let w ← (taxCare q.1).toOption
  let income := withAssistance q.1 w.benefits
  let paid ← q.2.mapM (fun n => (Payments.reconcile income w.owner n).toOption)
  let r ← personalClaimAccount w.owner paid
  return ⟨w.benefits,w.serviceAmountsUS,w.serviceAmountsCA,w.usRequested.toNat,w.caRequested.toNat,
    w.stateUsedBeforeOtherCredits.toNat,r⟩

def familyCareRule (k : String) (q : FacilityReturn) : Option (Resolution FamilyCarePosting) := do
  guard (["US:21","US:21@GPO2024","US:129","US:129@GPO2024"].contains k)
  let r ← withCarePayments q
  return .onlyWhen true r r

theorem familyCare_exact (k : String) (q : FacilityReturn) (a : FamilyCarePosting) :
    resolve (familyCareRule k) q = some a ↔ permits (familyCareRule k) q a :=
  prescribed_effect _ _ _

def yearsOfCare (assistance : Nat) : OtherCareYear :=
  {afterAssistanceAGI := 75000,plan := ⟨.single,true,64000,0,16000,assistance⟩,
   eligiblePeople := 2, lesserEarnings21 := 64000,afterForeignTax := 5000,
   domesticHomeOverHalf := true,sameYearFullFactsConfirmed := true}

def careYears : CareCostFacts :=
  {currentFile := workerBenefit false,prior2021 := some (yearsOfCare 8000),
   amendment2026 := some (yearsOfCare 8000)}

def childCareFiling (highPaidFails : Bool) : FacilityReturn :=
  (workerBenefit highPaidFails,some (familyPayments 4200 1200))

theorem service_year_changes :
    additionalCare 2021 (yearsOfCare 8000) = some ⟨8000,0,8000,50,0,4000,0⟩ ∧
    additionalCare 2026 (yearsOfCare 8000) = some ⟨7500,500,0,35,0,0,0⟩ ∧
    additionalCare 2026 {yearsOfCare 0 with afterAssistanceAGI := 75001} =
      some ⟨0,0,6000,34,2040,0,0⟩ ∧
    assistanceForYear 2025 (yearsOfCare 8000).plan = 5000 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem failed_average_reprices_both :
    (withCarePayments (childCareFiling false)).map
      (fun x => (x.employerAward.excluded,x.taxes.usAGI,x.taxes.dependentCare,x.requestedCA)) =
      some (5000,66000,200,86) ∧
    (withCarePayments (childCareFiling true)).map
      (fun x => (x.employerAward.excluded,x.taxes.usAGI,x.taxes.dependentCare,x.requestedCA)) =
      some (0,71000,1200,408) ∧
    (withCarePayments (singleHistory,none)).map (·.federalExpenseByService) = some [2200,0] :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
