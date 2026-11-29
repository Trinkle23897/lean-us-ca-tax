import TaxLaw.OtherDividendRecipients
import TaxLaw.OtherExchanges
import TaxLaw.SelectedStateBasis
namespace TaxLaw.ReplacementLaw
open Lean
/-- Distinguish no rule here, missing dollar value, and a zero-value
    inclusion. The inclusion test is whether the item belonged in the
    last inventory even when the taxpayer in fact omitted it. -/
structure Merchandise where
 belongs : Bool
 recorded : Bool
 latestValue : Option Nat
 deriving Repr,ToJson,FromJson
def heldGoods (q : Merchandise) : Option (Option Nat) :=
 if q.belongs then q.latestValue.map some else some none
theorem last_inventory (x : Merchandise) (v : Option Nat) :
 heldGoods x=some v ↔ (x.belongs ∧ v.isSome ∧ x.latestValue=v) ∨ (¬x.belongs ∧ v=none) := by
 cases b:x.belongs <;>cases g:x.latestValue <;>cases v <;>simp [heldGoods,b,g,eq_comm]
theorem omitted_goods (x : Merchandise) :
 heldGoods x=heldGoods {x with recorded:= !x.recorded} := by simp [heldGoods]

def soldAnnuity (p : Bool × Int) :=
 if p.1 then some p.2.toNat else none
theorem annuity_floor (p : Bool × Int) (b : Option Nat) :
 some (soldAnnuity p)=some b ↔
 (¬p.1 ∧ b=none) ∨ (p.1 ∧ ∃ n,b=some n ∧ (n:Int)=max 0 p.2) := by
 cases h:p.1 <;>cases b <;>simp [soldAnnuity,h,eq_comm];omega

inductive ReferenceEvent where
 | distributionReducingBasis | newVessels | transferMARAD573
 deriving Repr,ToJson,FromJson,DecidableEq
def crossTo (recognition : Bool) (e : ReferenceEvent) : Option (Nat × String) :=
 match e with
 | .distributionReducingBasis=> if recognition then none else some (26,"301(c)(2)")
 | .newVessels=>some (46,"ch.533")
 | .transferMARAD573=>if recognition then some (46,"57307") else none
theorem two_destinations (recognition : Bool) (e : ReferenceEvent) (v : Nat × String) :
 crossTo recognition e=some v ↔
 (e=.newVessels ∧ v=(46,"ch.533")) ∨
 (¬recognition ∧ e=.distributionReducingBasis ∧ v=(26,"301(c)(2)")) ∨
 (recognition ∧ e=.transferMARAD573 ∧ v=(46,"57307")) := by
 cases e <;>cases recognition <;>simp [crossTo,eq_comm]

-- The first component ties both mortgage treatments to the same test.
-- Use the no-enactment value supplied by the caller only when no
-- consideration for the reserved rent had been taken into account.
open Disposition (Ground Loan)
deriving instance Repr,ToJson,FromJson for Ground,Loan
def mortgage (p : Ground) : Option (String × Option Nat) :=
 if Disposition.asMortgage p then some ("mortgage and burden, 163(c)",
     if p.createdByHolderAtTransferBeforeOrOn04101963 then some (p.considered.getD p.priorBasis) else none)
 else none
def Redeemable (p : Ground) := p.assignableWithoutConsent ∧ p.termWithOptionsExceeds15 ∧
 p.statutoryRightToRedeemWholeAtDeterminablePrice ∧ p.primarilySecurity ∧ p.taxYearEnds≥19630411
theorem both_mortgage (p : Ground) (v : Option (String × Option Nat)) :
 some (mortgage p)=some v ↔
 (v.isSome ↔ Redeemable p) ∧
 (∀ t b,v=some (t,b) → t="mortgage and burden, 163(c)" ∧
    (b.isSome ↔ p.createdByHolderAtTransferBeforeOrOn04101963) ∧
    (∀ n,b=some n → n=p.considered.getD p.priorBasis)) := by
 have k:Disposition.asMortgage p ↔ Redeemable p:=by simp [Disposition.asMortgage,Redeemable];grind
 rw [←k]
 cases v with
 | none=>simp [mortgage]
 | some r=>
   rcases r with ⟨t,_|b⟩ <;>simp [mortgage] <;>grind

def loanExchange (p : Loan) : Option (Int × Nat) :=
 if Disposition.lends p then some (0,p.basis) else none
theorem nonrecognition_and_basis (p : Loan) (v : Option (Int × Nat)) :
 some (loanExchange p)=some v ↔
 (v.isSome ↔ p.security1236cAndEitherCoveredExchange ∧ p.identicalReturn ∧
  p.substituteAllDistributions ∧ ¬p.riskOrOpportunityReduced ∧ p.meetsFurtherRegulations) ∧
 (v.isSome → v=some (0,p.basis)) := by
 cases v <;>simp [loanExchange,Disposition.lends] <;>grind
def oldLease : Ground := ⟨20251231,true,true,true,true,true,none,28000⟩
def lending : Loan := ⟨true,true,true,false,true,100000⟩
end TaxLaw.ReplacementLaw
