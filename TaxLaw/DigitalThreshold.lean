import TaxLaw.DigitalSitus
import TaxLaw.SalesAmendments
namespace TaxLaw.GoodsLaw
open Lean
open SalesAct (Party Digital)
deriving instance Repr,ToJson,FromJson for Digital
deriving instance Repr,ToJson for Party
def EligibleSoftwarePair (sale : Bool) (x : Digital) :=
   x.remoteOrElectronic ∧ (¬sale ∨ ¬x.insurerArticleXIII28)
def OnePairExceeds (q : Digital) (t : Nat) :=
    (q.currentOnePairIncludingTransactionCents > t ∨
       (q.year ≥ 2028 ∧ q.priorOnePairCents > t))
def Crossed (sale : Bool) (q : Digital) :=
   2027 ≤ q.year ∧ EligibleSoftwarePair sale q ∧
           ∃ n, SalesAct.threshold q = some n ∧ OnePairExceeds q n
def ShiftDuty (sale : Bool) (q : Digital) : Party → Prop
 | .inactive => q.year < 2027
 | .unaffected => 2027 ≤ q.year ∧ (¬EligibleSoftwarePair sale q ∨
                          ∃ n, SalesAct.threshold q = some n ∧ ¬OnePairExceeds q n)
 | .buyerSelfAssessWithPermit => Crossed sale q ∧ ¬q.departmentGrantedEfficientWaiver
 | .retailerAfterWaiver => Crossed sale q ∧ q.departmentGrantedEfficientWaiver ∧
         q.applicationIncludingLocations ∧ q.furnishedLocationsToRetailer
 | .requireReview =>
     (2027 ≤ q.year ∧ EligibleSoftwarePair sale q ∧ SalesAct.threshold q = none) ∨
     (Crossed sale q ∧ q.departmentGrantedEfficientWaiver ∧
              (¬q.applicationIncludingLocations ∨ ¬q.furnishedLocationsToRetailer))
theorem crossing_order_itself (sale : Bool) (q : Digital) (r : Party) :
    some (SalesAct.remote sale q) = some r ↔ ShiftDuty sale q r := by
   cases r <;> cases t : SalesAct.threshold q <;>
    simp [SalesAct.remote,t,ShiftDuty,Crossed,OnePairExceeds,EligibleSoftwarePair] <;> grind
-- Candidate in millions from the CPI index ratio, rounded half up. A
-- published threshold, not this estimate, is needed from 2032.
structure CPI where
  determinationYear : Nat
  allUrbanCAIndexOctober2026 : Nat
  indexAtComputationByOctober1 : Nat
  deriving Repr,ToJson,FromJson
def reindex (a : CPI) :=
  SalesAct.candidateLimitDollars a.determinationYear a.allUrbanCAIndexOctober2026 a.indexAtComputationByOctober1
theorem every_fifth_october (a : CPI) (r : Nat × Nat × Nat) :
    reindex a = some r ↔ 2031 ≤ a.determinationYear ∧
       (a.determinationYear-2031)%5 = 0 ∧ 0 < a.allUrbanCAIndexOctober2026 ∧
       r.1 = a.determinationYear+1 ∧ r.2.1=r.1+4 ∧
       r.2.2 = 1000000*((10*a.indexAtComputationByOctober1+a.allUrbanCAIndexOctober2026)/
                            (2*a.allUrbanCAIndexOctober2026)) := by
   obtain ⟨_,_,_⟩ := r
   simp [reindex,SalesAct.candidateLimitDollars]; grind
end TaxLaw.GoodsLaw
