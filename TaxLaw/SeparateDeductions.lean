import TaxLaw.AmountsByClass
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions
def entries62 := [1,2,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]
def inactive := [14,16,20,24]
def costColumn : Cost → Nat
  | .nonemployeeBusiness .. => 1
  | .reimbursement .. | .performingArts .. | .stateLocalOfficial .. | .classroom .. | .reserveComponent .. => 2
  | .partVISaleLoss => 9
  | .producingRentsOrRoyaltiesPartVI212or611 => 10
  | .lifeTenantTrustBeneficiaryOrEstateSuccessor167or611 => 11
  | .employee401c1deduction404 => 12
  | .retirement219 => 13
  | .forfeitedTimeDepositProfitLoss165 => 15
  | .reforestation194 => 17
  | .repaymentTo501c9or17trustTradingAct231or232 => 18
  | .juryCompensationRemittedToEmployer => 19
  | .moving217 => 21
  | .archer220 => 22
  | .studentLoan221 => 23
  | .hsa223 => 25
  | .proceeding p => if category21 p.kind then 27 else 26
  | .qualifiedBusiness199A | .other => 0

theorem active_bases (p : Cost) (c : Nat) :
    (costColumn p ∈ entries62 ∨ adjustment c p = 0) ∧ costColumn p ∉ inactive ∧ adjustment c p ≤ c := by
  cases p <;> simp [costColumn,entries62,inactive,adjustment] <;> grind

def bookEntry (x : Definitions.Line) := (costColumn x.basis,(adjustment x.allowable x.basis : Int))
def amountsBy62 (xs : List Definitions.Line) := column (xs.map bookEntry)
theorem deleted_columns (xs : List Definitions.Line) (p : Nat) (gone : p ∈ inactive) :
    amountsBy62 xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k := (active_bases x.basis x.allowable).2.1
    have q : atPosition p (bookEntry x) = 0 := by simp [bookEntry,atPosition]; grind
    change atPosition p (bookEntry x) + amountsBy62 xs p = 0
    rw [q,ih]; rfl

def deductions62 (xs : List Definitions.Line) :=
  (xs.map (fun x => adjustment x.allowable x.basis)).sum

theorem full_amount (xs : List Definitions.Line) :
    (entries62.map (amountsBy62 xs)).sum = (deductions62 xs : Int) := by
  have signed : ((xs.map bookEntry).map Prod.snd).sum = (deductions62 xs : Int) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (bookEntry x).2 + ((xs.map bookEntry).map Prod.snd).sum = ↑(adjustment x.allowable x.basis + deductions62 xs)
      rw [ih,Int.natCast_add]; rfl
  rw [←signed]
  apply no_lost_entry entries62 _ (by decide)
  intro t mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  have h := (active_bases x.basis x.allowable).1
  simp only [bookEntry]; grind

theorem above_line (gross net : Int) (xs : List Definitions.Line) :
    adjusted gross xs = some net ↔ (xs.map Definitions.Line.itemKey).Nodup ∧
      Lists.read (.quantity .sum) entries62 (brackets entries62 (amountsBy62 xs)) =
        .resolved (.amount ⟨gross-net,1⟩) := by
  rw [listed_sum _ _ (by decide),full_amount]
  simp [adjusted,deductions62]; grind

-- Supplied expenses here are the amounts allowed under the cross-
-- referenced provisions. This step only makes §17072(b),(c) changes.
def exception72 : Cost → Bool
  | .classroom .. => true
  | .proceeding p => category21 p.kind
  | _ => false

theorem state_modifications (t : Instructor) (p : Proceeding) (a : Nat) :
    exception72 (.classroom t) ∧
    (if exception72 (.proceeding p) then 0 else adjustment a (.proceeding p)) =
      min a (fees true p) := by simp [exception72,adjustment,fees]; grind
end TaxLaw.OrdinaryBase
