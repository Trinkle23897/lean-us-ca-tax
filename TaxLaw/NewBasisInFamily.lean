import TaxLaw.TimingOfDivorce
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Farm Spousal)
deriving instance Repr,ToJson,FromJson for Farm
structure Deed where
 personConveyingProperty : Bool
 status : Family
 spouseNonresidentAlien : Bool
 deed : California.Date
 toHolder : Recipient
 debtsAssumed : Nat
 debtsSecuredNotAlreadyAssumed : Nat
 totalBasis : Nat
 deriving Repr,ToJson,FromJson
def owed (q : Deed) := q.debtsAssumed+q.debtsSecuredNotAlreadyAssumed
def covered (x : Deed) : Option Bool :=
 if !x.deed.valid then none else
 if !x.personConveyingProperty || x.spouseNonresidentAlien then some false else
    (relation x.deed x.status).bind fun r=>if r then authorized x.toHolder else some false
def Incidental (p : Deed) :=
 p.deed.valid ∧ p.personConveyingProperty ∧ ¬p.spouseNonresidentAlien ∧
 relation p.deed p.status=some true ∧ authorized p.toHolder=some true
theorem can_transfer (q : Deed) : covered q=some true ↔ Incidental q := by
 cases k:relation q.deed q.status <;>simp [covered,Incidental,k] <;>grind
/-- This is the spousal leg only. A deemed second transfer to an
    outside recipient is not protected by §1041. -/
structure TreatGift where
 gain : Nat
 basisAsGift : Nat
 deemedSecondTransferOutside1041 : Bool
 deriving Repr,DecidableEq,ToJson
def basisOn (q : Deed) :=
 let e:=if trust q.toHolder then owed q-q.totalBasis else 0
 TreatGift.mk e (q.totalBasis+e) (third q.toHolder)
def spouses (p : Deed) := (covered p).map fun b=>if b then some (basisOn p) else none
def TermsOfTransfer (p : Deed) (v : Option TreatGift) :=
 match v with
 | none=>covered p=some false
 | some k=>Incidental p ∧ k.gain+p.totalBasis=k.basisAsGift ∧
      k.basisAsGift=(if trust p.toHolder then max p.totalBasis (owed p) else p.totalBasis) ∧
      k.deemedSecondTransferOutside1041=third p.toHolder
theorem debt_limit (p : Deed) (v : Option TreatGift) :
 spouses p=some v ↔ TermsOfTransfer p v := by
 have c:=can_transfer p
 cases v with
 | none=>simp [spouses,TermsOfTransfer,Option.map_eq_some_iff]
 | some r=>rcases r with ⟨g,b,m⟩;cases t:trust p.toHolder <;>
     simp [spouses,TermsOfTransfer,Option.map_eq_some_iff,basisOn,t] <;>grind

/-- Absence of protection here does not determine ordinary
    recognition or basis under other transfer provisions. -/
def specialUse (ca : Bool) (p : Farm) :=
 if !ca && p.executorOrCoveredTrusteeToQualifiedHeir && p.election2032A then
    some (Disposition.farm p) else none
theorem executor_delivery (ca : Bool) (p : Farm) (v : Option (Nat × Option Nat)) :
 some (specialUse ca p)=some v ↔
 (v.isSome ↔ ¬ca ∧ p.executorOrCoveredTrusteeToQualifiedHeir ∧ p.election2032A) ∧
 (∀ g b,v=some (g,b) → g=min p.gain (p.current-p.estateValueWithoutElection) ∧
      b=(if g<p.gain then some (p.priorBasis+g) else none)) := by
 cases v with
 | none=>simp [specialUse]
 | some x=>rcases x with ⟨n,b⟩;simp [specialUse,Disposition.farm];grind
def familyDebt (r : Recipient) : Deed := ⟨true,.current,false,⟨2025,5,1⟩,r,52000,38000,65000⟩
def farms : Farm := ⟨true,true,350000,300000,650000,570000⟩
end TaxLaw.ExchangeGainLaw
