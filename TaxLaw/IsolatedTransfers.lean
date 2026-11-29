import TaxLaw.SaleAndPurchase
namespace TaxLaw.GoodsLaw
open Lean
open Leases (Occasional Election)
open Transport (Asset Transfer)
deriving instance Repr,ToJson,FromJson for Occasional, Election
def OccursOnce (p : Occasional) :=
   (¬p.propertyHeldInPermitActivityHereOrIfHere ∧ ¬p.seriesWouldRequirePermit) ∨
   (∃ q, p.inActivityAndTransfer = some q ∧ q.allOrSubstantiallyAllBusinessProperty ∧
      q.similarUltimateOwnershipAfterLookThrough) ∨
   (p.producerOfHaySellingOtherProperty ∧ ¬p.seriesWouldRequirePermitWithoutHay)
theorem statutory_occasional (p : Occasional) (v : Bool) :
    some (Leases.occasional p) = some v ↔ Identifies (OccursOnce p) v := by
    apply answers
    cases q : p.inActivityAndTransfer <;> simp [Leases.occasional,Leases.isolated,q,OccursOnce,or_assoc,Transport.intact]
structure Conveyed where
  property : Asset
  circumstances : Occasional
  deriving Repr,ToJson,FromJson
def exemptSale (t : Conveyed) := Leases.section6367 t.property t.circumstances
def specificTransfer (t : Conveyed) :=
  t.circumstances.inActivityAndTransfer.any (Transport.qualifyingTransfer t.property)
def registrableOrCraft (a : Asset) := Transport.registered a ∨ Transport.identified a ∨ Transport.craft a
def NotListed (t : Conveyed) :=
    OccursOnce t.circumstances ∧ ¬registrableOrCraft t.property ∧ ¬Transport.trailer t.property
def KeptBusiness (t : Conveyed) :=
    registrableOrCraft t.property ∧
     ∃ s, t.circumstances.inActivityAndTransfer = some s ∧ s.allOrSubstantiallyAllBusinessProperty ∧
           s.similarUltimateOwnershipAfterLookThrough
theorem occasional_exemption (p : Conveyed) (v : Bool) :
    some (exemptSale p) = some v ↔ Identifies (NotListed p) v := by
  have s := (statutory_occasional p.circumstances _).mp rfl
  apply answers
  unfold Identifies at s
  simp [exemptSale,Leases.section6367,NotListed,registrableOrCraft,Transport.listed,Transport.land,s];grind
theorem qualifying_transfer_kept (p : Conveyed) (v : Bool) :
    some (specificTransfer p) = some v ↔ Identifies (KeptBusiness p) v := by
  apply answers;cases q : p.circumstances.inActivityAndTransfer <;>
    simp [specificTransfer,KeptBusiness,Transport.qualifyingTransfer,Transport.intact,registrableOrCraft,q,or_assoc]
theorem trailer_only (r : Occasional) :
    let t := Conveyed.mk (.vehicle false false true) r
    exemptSale t = false ∧ specificTransfer t = false := by
   have m := (occasional_exemption ⟨.vehicle false false true,r⟩ _).mp rfl
   have n := (qualifying_transfer_kept ⟨.vehicle false false true,r⟩ _).mp rfl
   simp [Identifies,NotListed,KeptBusiness,registrableOrCraft,Transport.trailer,Transport.registered,
         Transport.identified,Transport.craft] at m n
   exact ⟨m,n⟩
structure OptionToPay where
   basis : Election
   chemicalToiletLease : Bool
   deriving Repr,ToJson,FromJson
def optionAtFirstLease (x : OptionToPay) :=
   if Leases.allowed x.basis && !x.chemicalToiletLease then some x.basis.originalPurchasePrice else none
def ElectionAtCost (q : OptionToPay) (b : Option Nat) :=
   let act := ¬q.chemicalToiletLease ∧ ¬q.basis.videoDisqualified ∧
    q.basis.originalPurchaseUnder6006point5a ∧ q.basis.originalPurchaserOrTransfereeUnderB ∧
     q.basis.firstLeasingByThisPersonAfterEffective
   (act ∧ b = some q.basis.originalPurchasePrice) ∨ (¬act ∧ b = none)
theorem original_buyer_price (x : OptionToPay) (v : Option Nat) :
   some (optionAtFirstLease x) = some v ↔ ElectionAtCost x v := by
   unfold optionAtFirstLease Leases.allowed ElectionAtCost;grind
end TaxLaw.GoodsLaw
