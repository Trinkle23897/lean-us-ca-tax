import TaxLaw.PublicProgramDuty
import TaxLaw.UtilityPayments
namespace TaxLaw.ExclusionLaw
open Lean
open Recovery
deriving instance Repr,ToJson,FromJson for Conservation,Forest,Land,EnergyGrant,Customer
deriving instance Repr,ToJson for TaxEffect
-- Amounts prevented are expenditures affected, not estimates
-- of foregone credits or tax liability. §1255 recapture may
-- attach to a §126 portion that the taxpayer did not elect out.
def landRule (x : Land) : Option TaxEffect :=
 if x.portionMeetingBothDepartmentDeterminations > x.payment ||
   x.assignedToAllowedCurrentDeduction > x.portionMeetingBothDepartmentDeterminations ||
   (x.electionTimelyIncludingExtensions && x.electedOut+x.assignedToAllowedCurrentDeduction >
      x.portionMeetingBothDepartmentDeterminations) then none
 else let n := if x.program = .other then 0 else portion x
      some ⟨n,n,n,n,0⟩
def ConservationAmount (x : Land) (a : TaxEffect) : Prop :=
 let accounted := x.assignedToAllowedCurrentDeduction+(if x.electionTimelyIncludingExtensions then x.electedOut else 0)
 accounted ≤ x.portionMeetingBothDepartmentDeterminations ∧
 x.portionMeetingBothDepartmentDeterminations ≤ x.payment ∧
 (if x.program = .other then a.excluded = 0 else
     accounted+a.excluded=x.portionMeetingBothDepartmentDeterminations) ∧
 a.reduceBasis=0 ∧ a.omitBasisIncrease=a.excluded ∧
 a.preventsDeduction=a.excluded ∧ a.preventsCredit=a.excluded
theorem keep_allowed_cost (x : Land) (a : TaxEffect) :
 landRule x = some a ↔ ConservationAmount x a := by
 cases a; cases h : x.electionTimelyIncludingExtensions <;>
   simp [landRule,ConservationAmount,portion,h] <;> grind
def forestShare (x : Bool × Forest × Nat) : TaxEffect :=
 let n := if x.1 && x.2.1 != .other then x.2.2 else 0
 ⟨n,n,0,n,0⟩
theorem omit_for_basis (x : Bool × Forest × Nat) (a : TaxEffect) :
 some (forestShare x) = some a ↔
 (if x.1 ∧ x.2.1 ∈ [Forest.stateForestryImprovement,.usStewardship,.incentives] then a.excluded=x.2.2
   else a.excluded=0) ∧ a.preventsDeduction=a.excluded ∧ a.omitBasisIncrease=a.excluded ∧
   a.preventsCredit=0 ∧ a.reduceBasis=0 := by
 cases a;cases h : x.2.1 <;> simp [forestShare,h] <;> grind
-- Incorporation of PL 98-369 §1078 except (f)(2), for
-- payments made in years starting on or after 1 January 1985.
def forestWaters (x : Nat × Bool) := x.1 ≥ 1985 && !x.2
theorem limited1078 (x : Nat × Bool) (v : Bool) :
 some (forestWaters x) = some v ↔ (v=false ↔ x.1<1985 ∨ x.2) := by
 simp [forestWaters];grind
-- Federal §136 actually reduces basis. State Treasury grants
-- apply the measured reduction under §50(c) and §1603(f).
def power136 (x : Customer) : TaxEffect :=
 let n := if x.sellerOfPowerOrGasToPurchaserOrIndirect &&
     x.dwellingInstallReducesUseOrImprovesDemand then energyRelief x else 0
 ⟨n,n,n,0,n⟩
theorem lower_basis (x : Customer) (v : TaxEffect) :
 some (power136 x) = some v ↔
 (if x.dwellingInstallReducesUseOrImprovesDemand ∧ x.sellerOfPowerOrGasToPurchaserOrIndirect ∧
       ¬x.qualifyingFacility210PURPA then v.excluded=x.amount else v.excluded=0) ∧
   v.preventsDeduction=v.excluded ∧ v.preventsCredit=v.excluded ∧ v.reduceBasis=v.excluded ∧
   v.omitBasisIncrease=0 := by
 cases v;simp [power136,energyRelief];grind
def received1603 (x : EnergyGrant) :=
 if x.treasury1603SpecifiedPropertyPlacedInService then (x.dollars,x.dollars,x.basisAdjustment50cAnd1603f) else (0,0,0)
theorem gross_and_amt (x : EnergyGrant) (v : Nat × Nat × Nat) :
 some (received1603 x) = some v ↔
 v.2.1=v.1 ∧ (if x.treasury1603SpecifiedPropertyPlacedInService then
    v.1=x.dollars ∧ v.2.2=x.basisAdjustment50cAnd1603f else v.1=0 ∧ v.2.2=0) := by
 rcases v with ⟨a,b,c⟩;simp [received1603];grind
end TaxLaw.ExclusionLaw
