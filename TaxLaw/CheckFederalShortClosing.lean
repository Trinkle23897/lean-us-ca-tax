import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShortCharacter

namespace TaxLaw.CheckFederalShortClosing
open Lean StatutoryCheck

open California (Date)
open CheckFederalShortPositions
open CheckFederalShortCharacter (Closing)

inductive Identification where
  | unrecorded | inContract (lot : Nat) | inBooks (lot : Nat) (entered : Date)
  deriving Repr, ToJson, FromJson

def Identification.recognized (opened : Date) : Identification → Option Nat
  | .unrecorded => none
  | .inContract i => some i
  | .inBooks i d =>
    if d.stamp ≥ opened.stamp && (civilDay d ≤ civilDay opened+15 || d.stamp < 19561117) then some i
    else none

inductive Contract where
  | shortSale | futureToSell1234B | fixedPut (premiumCents : Nat) (identification : Identification)
  deriving Repr, ToJson, FromJson

def put : Contract → Bool | .fixedPut .. => true | _ => false

def premium : Contract → Nat | .fixedPut cost _ => cost | _ => 0

inductive End where
  | delivered (lot netReceiptsCents adjustedBasisCents : Nat)
  | futureSettled (netGainCents : Int) (capital : Bool)
  | putSold (netReceiptsCents : Nat) (capital : Bool)
  | putExpired (capital : Bool)
  deriving Repr, ToJson, FromJson

def disposed : End → Option Nat | .delivered id .. => some id | _ => none

def findLot (s : Scope) (id : Nat) := s.holdings.find? (fun x => x.id == id)

def identifiedLot (s : Scope) (c : Contract) (endType : End) : Option Nat := do
  let .fixedPut _ info := c | none
  guard (s.opened.stamp > 19540816)
  let id ← info.recognized s.opened
  let lot ← findLot s id
  guard (lot.acquired == s.opened && !lot.spouse && lot.units ≥ s.units &&
    (disposed endType).all (fun x => x == id))
  return id

def exception (s : Scope) (c : Contract) (t : End) (id : Nat) : Prop :=
  match c with
  | .fixedPut _ info =>
    s.opened.stamp ≥ 19540817 ∧ info.recognized s.opened = some id ∧
      ∃ lot, findLot s id = some lot ∧ lot.acquired = s.opened ∧ lot.spouse = false ∧
      lot.units ≥ s.units ∧ (disposed t = none ∨ disposed t = some id)
  | _ => False

theorem same_day_identified (s : Scope) (c : Contract) (t : End) (id : Nat) :
    identifiedLot s c t = some id ↔ exception s c t id := by
  cases c <;> simp [identifiedLot,exception, Option.bind_eq_some_iff,guard]
  cases disposed t <;> simp <;> grind

def designationValid (s : Scope) : Contract → Bool
  | .fixedPut _ (.inBooks id d) => d.valid && (findLot s id).isSome
  | .fixedPut _ (.inContract id) => (findLot s id).isSome
  | _ => true

def follows : Contract → End → Bool
  | _,.delivered .. => true
  | .shortSale,.futureSettled .. | .futureToSell1234B,.futureSettled .. => true
  | .fixedPut ..,.putExpired .. | .fixedPut ..,.putSold .. => true
  | _,_ => false

structure Settlement where
  -- Enter actual discharge/delivery to the broker. Opening and
  -- borrowed delivery to the purchaser do not themselves close.
  day : Date
  event : End
  resetUnitsAmongOverridden : Option Nat
  deriving Repr, ToJson, FromJson

def validClose (s : Scope) (c : Contract) (z : Settlement) :=
  z.day.valid && s.opened.stamp ≤ z.day.stamp && follows c z.event &&
    match z.event with
    | .delivered id .. => (findLot s id).any (fun x => !x.spouse && x.disposed == some z.day &&
        x.units == s.units && x.holdingStartWithoutThisShort.stamp ≤ z.day.stamp)
    | .futureSettled .. => s.property.commodityFuture || (match c with | .futureToSell1234B => true | _ => false)
    | _ => true

def ordinaryTerm (c : Contract) (start finish : Date) :=
  match c with
  | .futureToSell1234B => false
  | _ => decide ((Procedure.months start 12).stamp < finish.stamp)

-- Exercising a put reduces sale proceeds by the premium. Without
-- exercise an identified married put instead adjusts its stock basis.
def closing (s : Scope) (c : Contract) (z : Settlement) : Option Closing :=
  let term := ordinaryTerm c s.opened z.day
  let trace := z.resetUnitsAmongOverridden
  match z.event with
  | .delivered id receipts basis => (findLot s id).map (fun x =>
      ⟨(receipts:Int)-premium c-basis,x.capital,ordinaryTerm c x.holdingStartWithoutThisShort z.day,some id,trace⟩)
  | .futureSettled n validCapital => some ⟨n,validCapital,term,none,trace⟩
  | .putExpired capital => some ⟨-(premium c : Int),capital,term,none,trace⟩
  | .putSold receipts capital => some ⟨(receipts:Int)-premium c,capital,term,none,trace⟩

theorem identification_window :
    Identification.recognized ⟨2025,3,12⟩ (.inBooks 4 ⟨2025,3,27⟩) = some 4 ∧
    Identification.recognized ⟨2025,3,12⟩ (.inBooks 4 ⟨2025,3,28⟩) = none := by decide +kernel

end TaxLaw.CheckFederalShortClosing
