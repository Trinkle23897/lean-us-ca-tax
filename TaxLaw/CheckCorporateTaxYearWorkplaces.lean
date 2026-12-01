import TaxLaw.CheckCorporateSalesDates
import TaxLaw.ExemptFacility
import TaxLaw.EmployersCoveringLeave

namespace TaxLaw.CheckCorporate.Workplaces2025
open Lean StatutoryCheck
open California (Date)

namespace Port

open FinancingLaw
structure Facts where
  facility : Space
  totalNetProceeds : Nat
  allocableEligibleUses : Nat
  governmentPaysOnlyUseCharges : Bool
  deriving Repr, ToJson, FromJson

structure Result where
  qualifyingSpaceportUse : Bool
  meetsIssueProceedsTest : Bool
  exceptionToC2E : Bool
  federalUsePaymentsAloneDisregarded : Bool
  deriving Repr, DecidableEq, ToJson

def Spaceport (x : Space) :=
  x.issued.valid ∧ x.issued.stamp ≥ 20250705 ∧ x.atOrNearLaunchOrReentrySite ∧ x.useOfSite ≠ .other

def Owned (x : Space) :=
  x.governmentOwnsOrLeasesFederalLand ∧
    ∀ lease ∈ x.relevantLeasesAndAgreements, treatAsOwner false lease

def valid (x : Facts) : Bool :=
  salesYear x.facility.issued && 0 < x.totalNetProceeds && x.allocableEligibleUses ≤ x.totalNetProceeds &&
    x.facility.relevantLeasesAndAgreements.all (fun l => l.lifeMonths > 0)

def missing := "2025 issue date, net proceeds and economic lease life"

def result (x : Facts) : Result :=
  let basis := x.facility.issued.valid && x.facility.issued.stamp > 20250704 &&
    x.facility.atOrNearLaunchOrReentrySite && x.facility.useOfSite != .other
  ⟨basis, openSpace x.facility && x.allocableEligibleUses * 20 ≥ x.totalNetProceeds * 19,
    basis && x.facility.useOfSite == .assemblyOrRepairIncludingComponents,
    basis && x.governmentPaysOnlyUseCharges⟩

def Terms (x : Facts) (z : Result) : Prop :=
  (z.qualifyingSpaceportUse ↔ Spaceport x.facility) ∧
  (z.meetsIssueProceedsTest ↔ z.qualifyingSpaceportUse ∧ Owned x.facility ∧
    100 * x.allocableEligibleUses ≥ 95 * x.totalNetProceeds) ∧
  (z.exceptionToC2E ↔ z.qualifyingSpaceportUse ∧
    x.facility.useOfSite = .assemblyOrRepairIncludingComponents) ∧
  (z.federalUsePaymentsAloneDisregarded ↔ z.qualifyingSpaceportUse ∧ x.governmentPaysOnlyUseCharges)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  have f := ((post_enactment_spaceport x.facility (useSpace x.facility)).mp rfl).1
  simp only [useSpace] at f
  have al : 100*x.allocableEligibleUses ≥ 95*x.totalNetProceeds ↔
      x.allocableEligibleUses * 20 ≥ x.totalNetProceeds * 19 := by omega
  rcases z with ⟨a,b,c,d⟩
  simp only [result,Terms,Spaceport,Owned,al,Result.mk.injEq,ExclusionLaw.sameAnswer a,
    ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c,ExclusionLaw.sameAnswer d]
  simp [f]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨launchSite 5,500000,475000,true⟩
theorem issuance_and_use :
    (result ⟨launchSite 4,1000,950,true⟩).meetsIssueProceedsTest = false ∧
    (result ⟨launchSite 5,1000,950,true⟩).meetsIssueProceedsTest = true ∧
    (result ⟨launchSite 5,1000,949,true⟩).meetsIssueProceedsTest = false := by decide +kernel

end Port


namespace Leave

open BusinessCreditsLaw
structure Result where
  creditDollarsTimes40000 : Nat
  premiumMethodAvailable2025 : Bool
  deriving Repr, DecidableEq, ToJson
def employer (q : FamilyLeavePolicy) :=
  q.writtenPolicyInForce ∧
    (∀ a ∈ requiredEmployees q, sufficientLeave a ∧ a.voluntaryReplacementRateBps ≥ 5000) ∧
    (addedEmployer q → q.noninterference ∧ q.noDischargeOrDiscrimination)

theorem eligible (x : FamilyLeavePolicy) : writtenCoverage x ↔ employer x := by
  simp [employer,writtenCoverage]; grind

def valid (x : FamilyLeavePolicy) : Bool :=
  leaveKnown x

def missing := "Complete aggregated employee, wage and voluntary coverage records"

def result (x : FamilyLeavePolicy) : Result :=
  ⟨leaveCredit x,false⟩

def Terms (x : FamilyLeavePolicy) (z : Result) : Prop :=
  ¬z.premiumMethodAvailable2025 ∧
  ((employer x ∧ leaveKnown x ∧ ¬x.electOut ∧ z.creditDollarsTimes40000 = (x.employees.map leaveWeight).sum) ∨
   ((x.electOut ∨ ¬employer x ∨ ¬leaveKnown x) ∧ z.creditDollarsTimes40000 = 0))

theorem effect (x : FamilyLeavePolicy) (z : Result) : result x = z ↔ Terms x z := by
  have := eligible x
  cases z; simp [result,Terms,leaveCredit]; grind

def run (x : FamilyLeavePolicy) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : FamilyLeavePolicy) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : FamilyLeavePolicy) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees (partTimer 300)
theorem no_twenty_hour_floor (x : CoveredLeave)
    (h : x.flsaEmployee ∧ x.monthsEmployed ≥ 12 ∧ x.priorCompensationCents ≤ 9300000) :
    qualifyingEmployee {x with customaryHours := 16} := by simpa [qualifyingEmployee,and_assoc] using h

end Leave

end TaxLaw.CheckCorporate.Workplaces2025
