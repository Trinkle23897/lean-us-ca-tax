import TaxLaw.TradingPartnershipEnergy
namespace TaxLaw.ConstructionLaw
open Lean
structure Rent where
  interestByValue : Nat
  whole : Nat
  qualifiesIgnoring856d2CAndWithout318a3A : Bool
  qualifiesIgnoring856d2CButAttributingStock : Bool
  deriving Repr,ToJson,FromJson
def rentAttribution (q : Rent) : Option (Bool × Bool) :=
  if q.whole=0 ∨ q.interestByValue>q.whole then none else
    if q.whole ≤ 20*q.interestByValue then some (true,q.qualifiesIgnoring856d2CButAttributingStock)
    else some (false,q.qualifiesIgnoring856d2CAndWithout318a3A)
theorem at_least_five (q : Rent) (v : Bool × Bool) :
 rentAttribution q=some v ↔ q.whole>0 ∧ q.interestByValue≤q.whole ∧
   (v.1=true ↔ 5*q.whole ≤ 100*q.interestByValue) ∧
   v.2=(if v.1 then q.qualifiesIgnoring856d2CButAttributingStock else q.qualifiesIgnoring856d2CAndWithout318a3A) := by
    cases v;unfold rentAttribution;grind

abbrev Flow := Item7704 × Nat
def countGross (p : Flow) :=
 match p.1 with
 | .ordinaryCourseRealSale cost => Conform.inventoryRealRevenue p.2 cost
 | _ => p.2
theorem inventory_no_offset (p : Flow) : countGross p=p.2 := by
  cases h:p.1 <;> simp [countGross,h,Conform.inventoryRealRevenue]
def countEligible (j : Adoption) (y : Nat) (p : Flow) :=
 if qualifiesAs j y p.1 then countGross p else 0
def ledgerEligible (j : Adoption) (y : Nat) (xs : List Flow) :=
 (xs.map (countEligible j y)).sum
def ledgerGross (xs : List Flow) := (xs.map countGross).sum
theorem not_above_gross (j : Adoption) (y : Nat) (xs : List Flow) :
    ledgerEligible j y xs ≤ ledgerGross xs := by
  unfold ledgerEligible ledgerGross
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons];unfold countEligible at *;grind
theorem same_ledger (j k : Adoption) (y : Nat)
    (agree : ∀ i, qualifiesAs j y i=qualifiesAs k y i) (xs : List Flow) :
    ledgerEligible j y xs=ledgerEligible k y xs := by
  have e : countEligible j y = countEligible k y := by
    funext p; simp [countEligible,agree]
  simp only [ledgerEligible,e]

def amounts (j : Adoption) (p : Nat × List Flow) : Option (Nat × Nat) :=
 if p.1≥2025 && p.2.all (fun t => validCategory t.1) then
    some (ledgerEligible j p.1 p.2,ledgerGross p.2) else none
theorem items_and_history (j : Adoption) (p : Nat × List Flow) (v : Nat × Nat) :
    amounts j p=some v ↔
     p.1≥2025 ∧ (∀ t∈p.2,validCategory t.1) ∧ v.1≤v.2 ∧
     v.1=((p.2.filter (fun t => qualifiesAs j p.1 t.1)).map Prod.snd).sum ∧
     v.2=(p.2.map Prod.snd).sum := by
  have totals : ∀ xs : List Flow, ledgerGross xs=(xs.map Prod.snd).sum ∧
    ledgerEligible j p.1 xs=((xs.filter (fun t => qualifiesAs j p.1 t.1)).map Prod.snd).sum := by
    intro xs; unfold ledgerGross ledgerEligible
    induction xs with
    | nil => simp
    | cons a as ih => cases t:qualifiesAs j p.1 a.1 <;> simp [t,countEligible,inventory_no_offset,ih]
  have u:=not_above_gross j p.1 p.2
  have t:=totals p.2
  cases v;simp [amounts];grind
end TaxLaw.ConstructionLaw
