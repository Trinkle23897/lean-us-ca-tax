import TaxLaw.MinimumItems

namespace TaxLaw.Issue
open Lean SourceReading
open Alt (Purpose)

def percentAtLeast (floor cost net : Nat) := floor*net ≤ 100*cost && cost ≤ net && net > 0

structure TenantPeriod where
  units : Nat
  countedAtOrBelowHalf : Nat
  countedAtOrBelowSixty : Nat
  deriving Repr, FromJson, ToJson

/-- Counts after income, continuing resident, vacancy, deep skewing
    and student rules. Intervals tile the statutory project period
    through the applicable date. At issuance use reasonable expectations. -/
def affordable (electHalf fiveBoroughLarge : Bool) (x : TenantPeriod) :=
  if electHalf then percentAtLeast 20 x.countedAtOrBelowHalf x.units
  else percentAtLeast (if fiveBoroughLarge then 25 else 40) x.countedAtOrBelowSixty x.units

def projectEnd (fifteenYearsAfterHalf allRedeemed section8Ends : Nat) :=
  max fifteenYearsAfterHalf (max allRedeemed section8Ends)

def yearlyCertificate (missing reasonableCauseWithoutWillfulNeglect : Bool) : Nat :=
  if missing && !reasonableCauseWithoutWillfulNeglect then 100 else 0

def certificates : Article "US:6652" := ⟨direct (fun _ => true)
  (fun failures : List Bool => (failures.map (yearlyCertificate true)).sum)⟩

inductive Facility where
  | airport | spaceport | docks | commuting | water | sewage | solidWaste
  | residential (electHalf fiveBoroughLarge : Bool) (periods : List TenantPeriod)
  | power | districtHeat | hazardousWaste | fastRail | hydroEnhancement
  | education | green | highway | broadband | carbon
  deriving Repr, ToJson, FromJson

def classNumber : Facility → Nat
  | .airport | .spaceport => 1
  | .docks => 2 | .commuting => 3 | .water => 4 | .sewage => 5 | .solidWaste => 6
  | .residential .. => 7 | .power => 8 | .districtHeat => 9 | .hazardousWaste => 10
  | .fastRail => 11 | .hydroEnhancement => 12 | .education => 13 | .green => 14
  | .highway => 15 | .broadband => 16 | .carbon => 17

def ownedLease (months lifeMonths : Nat) (waste146 noDepreciationOrCredit noBargainOption : Bool) :=
  noDepreciationOrCredit && noBargainOption && (5*months ≤ 4*lifeMonths || (waste146 && months ≤ 240))

structure Project where
  kind : Facility
  qualifiedCosts : Nat
  allGovernmentOwned : Bool
  remainingClassRequirementsMet : Bool
  deriving Repr, FromJson, ToJson

def classTest (x : Project) (issued : Nat) :=
  x.remainingClassRequirementsMet &&
  (![1,2,3,12].contains (classNumber x.kind) || x.allGovernmentOwned) &&
  (match x.kind with
  | .spaceport => issued > 20250704
  | .residential e large periods => !periods.isEmpty && periods.all (affordable e large)
  | _ => true)

def qualifies (x : Project) (issued net : Nat) : Purpose :=
  if classTest x issued && percentAtLeast 95 x.qualifiedCosts net then
    .exemptFacility (if classNumber x.kind == 7 then 10000*x.qualifiedCosts/net else 0)
  else .unqualified

def facilityProject : Article "US:142" := ⟨direct (fun i : Project × Nat × Nat =>
  i.2.1/10000 == 2025 && i.2.2 > 0) (fun i => qualifies i.1 i.2.1 i.2.2)⟩

theorem insufficient_use (x : Project) (d n : Nat) (low : 100*x.qualifiedCosts < 95*n) :
    qualifies x d n = .unqualified := by simp [qualifies,percentAtLeast,Nat.not_le.mpr low]

theorem unit_boundary :
    affordable false true ⟨100,20,25⟩ = true ∧
    affordable false false ⟨100,20,25⟩ = false ∧
    affordable true false ⟨100,20,25⟩ = true := by decide +kernel

/-- New 2025 issues. Expense and prior-issue amounts already
    aggregated per §144, net of special exclusions except (a)(4)(G). -/
structure Small where
  aggregateFace : Nat
  sixYearCountedCapex : Nat
  largerLimitElected : Bool
  largestBeneficiaryTotal : Nat
  landOrDepreciableFacility : Nat
  manufacturingOrNewFarmerUse : Nat
  listedServices : Nat
  barredUse : Bool

def smallLimit (x : Small) :=
  if x.largerLimitElected then decide (x.aggregateFace + (x.sixYearCountedCapex-10000000) ≤ 10000000)
  else decide (x.aggregateFace ≤ 1000000)

def small (x : Small) (net : Nat) :=
  smallLimit x && x.largestBeneficiaryTotal ≤ 40000000 && !x.barredUse &&
    4*x.listedServices ≤ net && percentAtLeast 95 x.landOrDepreciableFacility net &&
    percentAtLeast 95 x.manufacturingOrNewFarmerUse net

inductive CreditUse where
  | manufacturing (s : Small)
  | education (eligibleLoans : Nat) (higherEducationAct compliantProgram privateTestsAfter501Treatment : Bool)
  | redevelopment (qualifyingCosts limitedUses : Nat)
      (barredUse stateLawPriorPlanAndDesignation generalTaxes reservedIncrements
       fmvTransfers noSurcharge : Bool)

def creditPurpose (net : Nat) : CreditUse → Purpose
  | .manufacturing s => if small s net then .smallIssue else .unqualified
  | .education use hea eligible privateTests =>
    if eligible && !privateTests && percentAtLeast (if hea then 90 else 95) use net
    then .studentLoan else .unqualified
  | .redevelopment use limited barred plan taxes reserved fmv ordinary =>
    if percentAtLeast 95 use net && 4*limited ≤ net && !barred && plan && (taxes || reserved) &&
      fmv && ordinary then .redevelopment else .unqualified

def otherCredit : Article "US:144" := ⟨direct (fun i : Nat × CreditUse => i.1 > 0)
  (fun i => creditPurpose i.1 i.2)⟩

theorem capex_election (x : Small) (elect : x.largerLimitElected)
    (within : x.sixYearCountedCapex ≤ 10000000) :
    smallLimit x = decide (x.aggregateFace ≤ 10000000) := by
  simp [smallLimit,elect,Nat.sub_eq_zero_of_le within]

structure ExemptOrganization where
  allExemptOrGovernmentOwners : Bool
  adjustedPrivateUse : Nat
  adjustedSecurity : Nat
  remaining141TestsCausePrivateStatus : Bool
  largestNonhospitalAggregate : Nat
  hospitalCosts : Nat
  postEnactmentCapitalCosts : Nat
  rentalNotExcepted : Bool
  validElectionOut : Bool

def charitable (x : ExemptOrganization) (net : Nat) :=
  x.allExemptOrGovernmentOwners && 20*min x.adjustedPrivateUse x.adjustedSecurity ≤ net &&
    !x.remaining141TestsCausePrivateStatus && !x.rentalNotExcepted && !x.validElectionOut &&
    (x.largestNonhospitalAggregate ≤ 150000000 || percentAtLeast 95 x.hospitalCosts net ||
      percentAtLeast 95 x.postEnactmentCapitalCosts net)

def charitableIssue : Article "US:145" := ⟨direct (fun i : Nat × ExemptOrganization => i.1 > 0)
  (fun i => charitable i.2 i.1)⟩

theorem bad_rental (x : ExemptOrganization) (net : Nat) (disallowed : x.rentalNotExcepted) :
    charitable x net = false := by simp [charitable,disallowed]

end TaxLaw.Issue
