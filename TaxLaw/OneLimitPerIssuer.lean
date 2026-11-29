import TaxLaw.TwoDatesForShares
import TaxLaw.IssuerCaps
namespace TaxLaw.StockExclusionLaw
open Lean
open Assets (IssuerLimits)
deriving instance Repr,FromJson,ToJson for IssuerLimits, Norms.IssueValue

def adds (q : Norms.IssueValue × Nat × Nat) :=
 if q.1.decreasesInIssueBasis > q.1.atIssue then none
 else some (Norms.allowedBasis q.1,Norms.capitalFloor q.2.1 q.2.2)
theorem later_addition (q : Norms.IssueValue × Nat × Nat) (v : Nat × Nat) :
 adds q=some v ↔
  v.1+q.1.decreasesInIssueBasis=q.1.atIssue ∧ v.2=max q.2.1 q.2.2 := by
 rcases v with ⟨a,b⟩;simp [adds,Norms.allowedBasis,Norms.capitalFloor];grind

/-- Both limits are reported on the *gain taken into account* before
    applying the vintage percentage. Never sum the two limits. The
    inflation adjustments must be supplied and verified for the year. -/
structure Terms where
 earlier : IssuerLimits
 acquiredAfterJulyFourth : Bool
 increaseVerified : Bool
 indexedIncreaseOn75M : Nat
 eligibleForThisGroup : Nat
 deriving Repr,FromJson,ToJson
structure Limits where
 remainingDollar : Nat
 singleBasisLimb : Nat
 /-- Modern column applies only to stock issued after July 4, 2025. -/
 sizeForPostChangeIssue : Nat
 exceedsNewDollarLimit : Bool
 deriving DecidableEq,Repr,ToJson
def later (current : Bool) (x : Terms) :=
 current && x.acquiredAfterJulyFourth && x.earlier.start>20250704
def dollars (current : Bool) (x : Terms) := Assets.applicableDollar x.earlier (later current x)
def inflation (x : Terms) := x.earlier.start<20270101 || x.increaseVerified
def terms (modern : Bool) (x : Terms) :=
 if !modern || inflation x then
    some (Limits.mk (dollars modern x) (10*x.earlier.totalBasisIgnoringLaterAdds)
       (if modern then Assets.indexedLimit x.earlier.start 75000000 x.indexedIncreaseOn75M else 50000000)
       (later modern x && x.eligibleForThisGroup>dollars modern x))
 else none

def left (newer : Bool) (t : IssuerLimits) :=
 if !newer then (if t.separate then 5000000 else 10000000)-t.previousEitherVintage
 else if t.earlierNewEligibleExceededApplicableDollarLimit then 0 else
    Assets.indexedLimit t.start 15000000 t.indexedIncreaseOn15M/(if t.separate then 2 else 1) -
        t.previousEitherVintage - t.takenOnOldThisYear
theorem remaining_by_vintage (m : Bool) (x : Terms) :
 dollars m x=left (later m x) x.earlier := by
 simp only [dollars,left,Assets.applicableDollar]
 have g:later m x → x.earlier.start>20250704:=by simp [later]
 grind
theorem both_tests (m : Bool) (x : Terms) (v : Limits) :
 terms m x=some v ↔
  (m → inflation x) ∧ v.remainingDollar=left (later m x) x.earlier ∧
  v.singleBasisLimb=10*x.earlier.totalBasisIgnoringLaterAdds ∧
  v.sizeForPostChangeIssue=(if m then Assets.indexedLimit x.earlier.start 75000000 x.indexedIncreaseOn75M else 50000000) ∧
  (v.exceedsNewDollarLimit=true ↔ later m x ∧ x.eligibleForThisGroup>v.remainingDollar) := by
 cases v;simp [terms,remaining_by_vintage];grind
def separateHistory (q : Norms.PastUse × Nat) :=
 let h:=Norms.nextJoint q.1 q.2
 (Norms.ownUse2 h,Norms.spouseUse2 h)
theorem split_odd (q : Norms.PastUse × Nat) (v : Nat × Nat) :
 some (separateHistory q)=some v ↔ v.1=2*q.1.ownSeparate+q.1.together+q.2 ∧
    v.2=2*q.1.spouseSeparate+q.1.together+q.2 := by
 cases v;simp [separateHistory,Norms.nextJoint,Norms.ownUse2,Norms.spouseUse2];omega
def hypothetical (exhausted : Bool) : Terms :=
 ⟨⟨20290101,false,6000000,3000000,exhausted,305000,820000⟩,true,true,1525000,6310000⟩
end TaxLaw.StockExclusionLaw
