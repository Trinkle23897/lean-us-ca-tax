import TaxLaw.IndirectRepurchase
import TaxLaw.LoanExempt
import TaxLaw.CorporateGiving
namespace TaxLaw.Sections
open Lean
open California (Date)
open SalesAct
-- One item. "Kept" means only retention, demonstration or
-- display in the regular course of business while held for sale.
-- Donation is of resale inventory. Verify separately that
-- the seller had no specific intent to donate at acquisition.
inductive Withdrawal where
  | kept | qualifiedSchoolLoan | nonresaleStorage | ownUse
  | given (donee : Shops.Donate)
  deriving Repr,ToJson,FromJson
structure Event where
  onDate : Date
  asUsed : Withdrawal
  deriving Repr,ToJson,FromJson
def personalUse (includeStorage : Bool) : Withdrawal → Bool
  | .kept | .qualifiedSchoolLoan => false
  | .ownUse => true
  | .nonresaleStorage => includeStorage
  | .given d => !Shops.eligibleDonee d

-- Liability arising from §§6094 and 6244, not tax generally.
def applicableUse (sec6244 cert bought : Bool) (e : Event) :=
  (cert || (sec6244 && bought)) && personalUse sec6244 e.asUsed
theorem resale_and_storage (cert bought : Bool) (e : Event) :
    (applicableUse false cert bought e → applicableUse true cert bought e) ∧
    (applicableUse false cert bought ⟨e.onDate,.ownUse⟩ ↔ cert) ∧
    (applicableUse true cert bought ⟨e.onDate,.nonresaleStorage⟩ ↔ cert ∨ bought) ∧
    (¬applicableUse false cert bought ⟨e.onDate,.nonresaleStorage⟩) := by
  cases e with | mk d u => cases u <;> simp [applicableUse,personalUse] <;> grind

def firstTaxable (cert resale : Bool) (history : List Event) :=
  history.find? (fun e => applicableUse false cert resale e || applicableUse true cert resale e)
theorem no_such_use (a b : Bool) (xs : List Event) :
    firstTaxable a b xs = none ↔ ∀ e ∈ xs, ¬applicableUse true a b e := by
  unfold firstTaxable
  have h := resale_and_storage a b
  simp only [List.find?_eq_none];grind

theorem taxable_once (a b : Bool) (before after : List Event) (x : Event)
    (clear : ∀ e ∈ before, !applicableUse true a b e) (hit : applicableUse true a b x) :
    firstTaxable a b (before++x::after) = some x := by
  have prev : firstTaxable a b before = none := (no_such_use ..).mpr (by simpa using clear)
  unfold firstTaxable at *
  simp [List.find?_append,prev,hit]

-- §6403 incorporates only subdivision (c) of the museum
-- definition in §6366.4, not the named sites in (d).
def museum6403 (nonprofit space sixHoursPerOpenMonth population : Bool) :=
  nonprofit && (space || sixHoursPerOpenMonth || population)
theorem display_purpose (q : Shops.Donate) (m : q.museum) :
    (!personalUse true (.given q)) ↔ q.fromSellerToCalifornia170b1A ∧
       q.qualifies6366_4c ∧ q.exclusivelyDisplayed := by
  simp [personalUse,Shops.eligibleDonee,m]
theorem first_uses_different (price other n : Nat) (loans : List Nat) :
    (measure price (.deliveryOrRepairAccommodation (n::loans))).1 =
       n+(measure price (.deliveryOrRepairAccommodation loans)).1 ∧
    (measure price (.frequentDemoMixed other)).1 = other ∧
    (measure price .other).1 = price ∧
    (measure price .holdsForSaleRetentionDisplayOnly).1 = 0 := by simp [SalesAct.measure]
end TaxLaw.Sections
