import TaxLaw.DirectAssignment
import TaxLaw.CouponCode
import TaxLaw.ExemptDividends
namespace TaxLaw.ProtectedLaw
open Lean
open Coupon
def directDebt (q : Issuer × Alt.Bond) :=
 if municipal q.1 q.2=some true then some q.2.interest else none
theorem three_bond_bars (x : Issuer × Alt.Bond) (v : Nat) :
 directDebt x=some v ↔
 (∃ a, x.1=.government a ∨ x.1=.subdivision a) ∧
 (Alt.isPrivate x.2.uses → Alt.privateQualified x.2) ∧
 ¬x.2.arbitrage ∧ x.2.meets149 ∧ v=x.2.interest := by
 rcases x with ⟨i,p⟩
 cases i <;> simp [directDebt,municipal_exclusion,place,Alt.bars103] <;> grind
def stateDebt (x : StateQuestion) := caRule x.issuer x.everStrippedAfterOriginal
 x.privatePayment x.privateSecurity x.publicImprovements x.reading
theorem local_issue (x : StateQuestion) (v : CaliforniaResult) :
 some (stateDebt x)=some v ↔
 if place x.issuer≠some .california then v=.otherBasisRequired
 else if ¬x.everStrippedAfterOriginal then v=.exemptInterest
 else if x.reading=.formerTextConfirmed then v=.formerD
 else if x.reading=.unresolved then v=.unresolved else v=.definitionsOnly := by
 cases h : x.reading <;> simp [stateDebt,caRule,target,from1286_d,h] <;> grind
def ignoreMunicipal (n : Nat) := if Mutual.exemptByFederalRule n then some false else none
theorem ignore_103_141_150 (n : Nat) (v : Bool) :
 ignoreMunicipal n=some v ↔ v=false ∧ (n=103 ∨ (n>140 ∧ n<151)) := by
 simp [ignoreMunicipal,Mutual.exemptByFederalRule];grind
-- Transfer proceeds must still be reduced by the separately
-- established basis. The blanket phrase alone removes no gain or loss.
def signedGain (x : Bool × Nat × Nat) :=
 if x.1 then some ((x.2.1:Int)-x.2.2) else none
theorem includes_loss (x : Bool × Nat × Nat) (v : Int) :
 signedGain x=some v ↔ x.1 ∧ v+x.2.2=x.2.1 := by simp [signedGain];grind
def energyIncome (x : Bool × Nat) := if x.1 then some x.2 else none
theorem from_authority52000 (x : Bool × Nat) (v : Nat) :
 energyIncome x=some v ↔ x.1 ∧ v=x.2 := by simp [energyIncome];grind
def obligation (stripped : Bool) : StateQuestion :=
 ⟨.subdivision .california,stripped,true,true,false,112000,.unresolved,none⟩
def terminal (arbitrage : Bool) : Issuer × Alt.Bond :=
 (.subdivision .california,{Alt.airport 2020 true with arbitrage})
end TaxLaw.ProtectedLaw
