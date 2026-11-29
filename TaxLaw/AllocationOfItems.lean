import TaxLaw.OperatingAsPartners
namespace TaxLaw.MembersLaw
open Lean
open FirmPartner

def numbers (p : Assignment) := p.interestBP ≤ 10000 && !p.agreedBP.any (· > 10000)
def ShareOf (p : Assignment) (r : Nat) :=
    (∀ z, p.agreedBP=some z → p.substantialEconomicEffect → r=z) ∧
    ((p.agreedBP=none ∨ ¬p.substantialEconomicEffect) → r=p.interestBP)
theorem economic_share (p : Assignment) (r : Nat) : portion p = r ↔ ShareOf p r := by
  unfold portion ShareOf
  cases p.agreedBP <;> simp <;> grind

structure Item where
  share : Assignment
  classification : Kind
  value : Int
  deriving Repr,ToJson,FromJson
structure Assigned where
  chosenBP : Nat
  partnerShare : Int
  category : Kind
  directSourceCharacter : Bool
  deriving Repr,ToJson,DecidableEq
def itemRoll (x : Item) :=
  if numbers x.share then some (Assigned.mk (portion x.share)
    (allocated x.share x.value) x.classification (x.classification != .ordinary)) else none

def OwnItem (x : Item) (v : Assigned) :=
  numbers x.share ∧ ShareOf x.share v.chosenBP ∧
    v.partnerShare = California.portion x.value v.chosenBP ∧ v.category=x.classification ∧
    (v.directSourceCharacter ↔ x.classification ≠ .ordinary)
theorem amount_and_character (x : Item) (v : Assigned) :
    itemRoll x = some v ↔ OwnItem x v := by
  unfold itemRoll OwnItem allocated
  rw [←economic_share];cases v;grind

def grossForPartner (s : Assignment × Nat × Nat) :=
  if numbers s.1 then some (s.2.2 + (allocated s.1 s.2.1).toNat) else none
theorem gross_with_share (s : Assignment × Nat × Nat) (v : Nat) :
    grossForPartner s = some v ↔ numbers s.1 ∧ ∃ rate, ShareOf s.1 rate ∧
      v = s.2.2 + (California.portion s.2.1 rate).toNat := by
  simp [grossForPartner,allocated,←economic_share];grind

/-- Whether this item is *barred by* §703(a)(2) as modified by §17853.
    "trade" presumes a deduction allowed under the ordinary rules. -/
def barredHere (ca : Bool) (x : Cost) := !partnershipDeduction ca x
theorem not_an_entity_deduction (ca : Bool) (x : Cost) (v : Bool) :
    some (barredHere ca x) = some v ↔ (v ↔ x=.personal ∨ x=.foreign901 ∨ x=.charity ∨
    x=.operatingLoss172 ∨ x=.individual211 ∨ x=.oilGas611 ∨ (ca ∧ x=.otherState18006)) := by
  cases ca <;> cases x <;> simp [barredHere,partnershipDeduction] <;> grind

inductive Choice where | cod108b5OrC3 | mining617 | foreign901 | depreciation | other
  deriving Repr,ToJson,FromJson,DecidableEq
def separateChoice : Choice → Bool
  | .cod108b5OrC3 | .mining617 | .foreign901 => true
  | .depreciation | .other => false
theorem elected_individually (q : Choice) (v : Bool) :
    some (separateChoice q) = some v ↔ (v ↔ q=.cod108b5OrC3 ∨ q=.mining617 ∨ q=.foreign901) := by
  cases q <;> simp [separateChoice] <;> grind

def fromEntity (s : Assignment × Nat) :=
  if numbers s.1 then some (separateChoice .depreciation,(allocated s.1 s.2).toNat) else none
theorem cannot_re_elect (s : Assignment × Nat) (v : Bool × Nat) :
    fromEntity s = some v ↔ numbers s.1 ∧ v.1=false ∧
      ∃ rate, ShareOf s.1 rate ∧ v.2 = (California.portion s.2 rate).toNat := by
  rcases v with ⟨_,_⟩
  simp [fromEntity,separateChoice,allocated,←economic_share]
  grind

def assigned (effect : Bool) : Assignment := ⟨4000,some 7500,effect⟩
def oneItem (effect : Bool) : Item := ⟨assigned effect,.shortGain,-6300⟩
end TaxLaw.MembersLaw
