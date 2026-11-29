import TaxLaw.SchoolAndPlacement
namespace TaxLaw.ExclusionLaw
open Lean
open PersonalCredit
theorem both_claims (x : PersonalCredit.Request) (r : PersonalCredit.Application)
 (h : applyAdoption x=.ok r) :
 r.usByChild = x.cases.map (adoption23 r.owner.federal.line.agi.toNat) ∧
 r.caByChild = x.cases.map adoptionCA ∧
 r.owner.netTax = r.owner.federal.line.netTax+r.owner.california.netTax := by
 unfold applyAdoption at h
 obtain ⟨_,_,h⟩:=successfulStep h
 obtain ⟨a,_,h⟩:=successfulStep h
 obtain ⟨p,_,h⟩:=successfulStep h
 dsimp only at h
 split at h
 · contradiction
 split at h
 · contradiction
 cases Except.ok.inj h
 exact ⟨rfl,rfl,rfl⟩

def quotedAmounts (r : ReportedPlacement) : OrderedBenefits :=
 ⟨r.finalClaims.owner.federal.line.agi,0,0,r.usExcluded,r.excludedBond⟩
def educationSheet (x : PlacedAndPaid) : AnnualBond :=
 ⟨x.bond,.hoh,firstAmount x⟩
def CoherentPlacement (x : PlacedAndPaid) (v : ReportedPlacement) : Prop :=
 interestForSchool (educationSheet x)=some v.excludedBond ∧
 v.caTreasurySubtraction+v.excludedBond=x.bond.unreportedInterest ∧
 exclusion137 (secondWorksheet x v.excludedBond)=v.usExcluded ∧
 Norms.localBenefits (secondWorksheet x v.excludedBond) x.placement.stateTribalConformity=some v.caExcluded ∧
 incomes (quotedAmounts v) =
     ((v.line9form8815:Int),(v.worksheet137MAGI:Int),v.finalClaims.owner.federal.line.agi) ∧
 v.finalClaims.owner.california.worldAGI+v.caExcluded=(x.placement.ordinaryWages+x.placement.currentT:Nat) ∧
 applyAdoption (wagesAndInterest x v.excludedBond v.usExcluded v.caExcluded)=.ok v.finalClaims

theorem independent_claims (x : PlacedAndPaid) (v : ReportedPlacement)
 (h : statedPlacement x=.ok v) : CoherentPlacement x v := by
 unfold statedPlacement at h
 dsimp only at h
 split at h
 · contradiction
 rename_i g
 split at h
 · rename_i s d
   obtain ⟨r,e,h⟩:=successfulStep h
   split at h
   · contradiction
   rename_i j
   cases Except.ok.inj h
   have a:=Education.interest_split x.bond .hoh (firstAmount x)
   have b : validBond x.bond := by simp [allowPlacement] at g;grind
   refine ⟨?_,a,rfl,d,?_,?_,e⟩
   · simp [interestForSchool,educationSheet,b]
   · simp [incomes,quotedAmounts,secondWorksheet,firstAmount] at *;omega
   · simp at j;grind
 · contradiction
end TaxLaw.ExclusionLaw
