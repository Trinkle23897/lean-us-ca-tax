import TaxLaw.RentalTests
import TaxLaw.NetBusiness

namespace TaxLaw.Passive
open Lean

inductive Claimant where
  | ordinary | apart | livedTogetherMFS | estate (survivingOffset : Nat) | notEligible
  deriving DecidableEq, Repr, ToJson, FromJson

def estate (endsWithinTwoYears priorActive : Bool) (survivingGrossOffset : Nat) : Claimant :=
  if endsWithinTwoYears && priorActive then .estate survivingGrossOffset else .notEligible

def headLimit : Claimant → Nat
  | .ordinary => 25000
  | .apart => 12500
  | .estate n => 25000-n
  | _ => 0

def phaseStart (t : Claimant) (rehab : Bool) :=
  (if t == .apart then 50000 else 100000) * (if rehab then 2 else 1)

/-- Return-level line 8, nearest whole dollar if the exact half
    dollar computation is fractional. -/
def allowance (t : Claimant) (magi : Int) (rehabilitation : Bool) :=
  let loss := magi.toNat - phaseStart t rehabilitation
  (2*headLimit t - loss + 1)/2

/-- On Forms 8582 and 3801 use federal MAGI, *without* the
    specified items. The refundable credit is not income. -/
def modified (agi : Int) (includedSocialSecurity exclusionsAndDeductedItems
    passiveLossDeducted rentalProLossDeducted : Nat) :=
  (agi-includedSocialSecurity+exclusionsAndDeductedItems+passiveLossDeducted+rentalProLossDeducted).toNat

theorem standard_allowance (m : Int) :
    (m ≥ 150000 → allowance .ordinary m false = 0) ∧
    (m ≤ 100000 → allowance .ordinary m false = 25000) ∧
    (m ≥ 75000 → allowance .apart m false = 0) ∧ allowance .livedTogetherMFS m false = 0 := by
  simp [allowance,headLimit,phaseStart]; omega

/-- Forms 8582 and 3801. Groups of ordinary passive results netted
    within each activity. All qualified rentals have active
    participation in use year AND loss year. Credits and commercial
    revitalization amounts are handled separately. -/
structure PassiveItem where
  key : Nat
  realtyWithActiveAllApplicableYears : Bool
  profitOrLossAfterPrior : Int
  deriving Repr, DecidableEq, ToJson, FromJson

def specialBase (s : PassiveItem) :=
  if s.realtyWithActiveAllApplicableYears then (-s.profitOrLossAfterPrior).toNat else 0

def fullBase (s : PassiveItem) := (-s.profitOrLossAfterPrior).toNat

theorem active_part (s : PassiveItem) : specialBase s ≤ fullBase s := by
  simp only [specialBase,fullBase]; split <;> omega

def assign (total all done prior : Nat) : List Nat → List Nat
  | [] => []
  | n :: next =>
    let cost := QBI.charge all prior done total n (all-prior) (total-done-n)
    cost :: assign total all (done+n) (prior+cost) next

def proRata (weights : List Nat) (request : Nat) :=
  assign weights.sum (min request weights.sum) 0 0 weights

theorem per_item (total all done prev : Nat) (ws : List Nat)
    (cap : all-prev ≤ ws.sum) (full : total = done+ws.sum) :
    let row := assign total all done prev ws
    row.sum = all-prev ∧ row.length = ws.length ∧
      (List.zipWith (fun w d => decide (d ≤ w)) ws row).all id = true := by
  induction ws generalizing prev done with
  | nil => simp [assign] at *; omega
  | cons n tail ih =>
    let q := QBI.charge all prev done total n (all-prev) (total-done-n)
    simp only [List.sum_cons] at cap full
    have h : q ≤ n ∧ q ≤ all-prev ∧ all-(prev+q) ≤ tail.sum := by
      simp only [q,QBI.charge]; omega
    have r := ih (done+n) (prev+q) h.2.2 (by omega)
    let next := assign total all (done+n) (prev+q) tail
    change next.sum = _ ∧ next.length = _ ∧ _ at r
    change (q::next).sum = _ ∧ (q::next).length = _ ∧
      (List.zipWith (fun w d => decide (d ≤ w)) (n::tail) (q::next)).all id = true
    simp only [List.sum_cons,List.length_cons,List.zipWith_cons_cons,List.all_cons,
      id_eq,decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨by omega,by omega,h.1,r.2.2⟩

theorem allocation_exact (ws : List Nat) (amt : Nat) :
    (proRata ws amt).sum = min amt ws.sum := by
  simpa [proRata] using (per_item ws.sum (min amt ws.sum) 0 0 ws (by omega) (by omega)).1

structure Netting where
  eligibleRentalNet : Int
  otherNet : Int
  special : Nat
  netAllowed : Int
  passiveOnlySuspended : Nat
  deriving Repr, DecidableEq, ToJson

def net (t : Claimant) (magi rent other : Int) : Netting :=
  let value := rent+other
  let pool := (-value).toNat
  let use := min (min pool (-rent).toNat) (allowance t magi false)
  ⟨rent,other,use,(value.toNat:Int)-use,pool-use⟩

theorem rental_limits (t : Claimant) (m r o : Int) :
    let z := net t m r o
    z.netAllowed = r+o+z.passiveOnlySuspended ∧
    z.special ≤ (-r).toNat ∧ z.special ≤ allowance t m false ∧
    (r+o ≥ 0 → z.passiveOnlySuspended = 0 ∧ z.special = 0) := by
  simp only [net]; omega

structure Pool where
  result : Netting
  order : List Nat
  specialAllowedByActivity : List Nat
  suspendedByActivity : List Nat
  deriving Repr, DecidableEq, ToJson

def allocate (t : Claimant) (magi : Int) (p : List PassiveItem) : Pool :=
  let sum := fun rows : List PassiveItem => (rows.map PassiveItem.profitOrLossAfterPrior).sum
  let act := sum (p.filter PassiveItem.realtyWithActiveAllApplicableYears)
  let z := net t magi act (sum p-act)
  let special := proRata (p.map specialBase) z.special
  let remains := List.zipWith Nat.sub (p.map fullBase) special
  ⟨z,p.map PassiveItem.key,special,proRata remains z.passiveOnlySuspended⟩

private def receipts (p : List PassiveItem) := (p.map PassiveItem.profitOrLossAfterPrior).sum

private theorem bases (p : List PassiveItem) :
    (-receipts p).toNat ≤ (p.map fullBase).sum ∧
      (-receipts (p.filter PassiveItem.realtyWithActiveAllApplicableYears)).toNat ≤ (p.map specialBase).sum := by
  unfold receipts
  induction p with
  | nil => simp
  | cons a xs ih =>
    cases h : a.realtyWithActiveAllApplicableYears <;>
      simp [fullBase,specialBase,h] <;> omega

private theorem weights_left (w s : List Nat) (h : w.length = s.length) :
    w.sum ≤ s.sum + (List.zipWith Nat.sub w s).sum := by
  induction w generalizing s with
  | nil => simp
  | cons a xs rec =>
    cases s with
    | nil => simp at h
    | cons v ts =>
      have r := rec ts (by simpa using h)
      simp only [List.sum_cons,List.zipWith_cons_cons]
      change _ ≤ _ + (a-v + _)
      omega

theorem pooled_dollars (t : Claimant) (m : Int) (p : List PassiveItem) :
    let a := allocate t m p
    a.specialAllowedByActivity.sum = a.result.special ∧
      a.suspendedByActivity.sum = a.result.passiveOnlySuspended := by
  let act := receipts (p.filter PassiveItem.realtyWithActiveAllApplicableYears)
  let z := net t m act (receipts p-act)
  let w := p.map specialBase
  let full := p.map fullBase
  let shares := proRata w z.special
  have sw : z.special ≤ w.sum := by
    have h := (bases p).2
    have u := (rental_limits t m act (receipts p-act)).2.1
    exact Nat.le_trans u h
  have pw : z.special+z.passiveOnlySuspended ≤ full.sum := by
    have h : (-receipts p).toNat ≤ full.sum := (bases p).1
    simp only [z,net]; omega
  have n : shares.length = full.length := by
    have h := (per_item w.sum (min z.special w.sum) 0 0 w (by omega) (by omega)).2.1
    change shares.length = w.length at h
    simpa only [full,w,List.length_map] using h
  change shares.sum = z.special ∧
    (proRata (List.zipWith Nat.sub full shares) z.passiveOnlySuspended).sum = z.passiveOnlySuspended
  have s : shares.sum = z.special := by rw [show shares = proRata w z.special from rfl,allocation_exact,Nat.min_eq_left sw]
  have h := weights_left full shares n.symm
  refine ⟨s, ?_⟩
  rw [allocation_exact]
  omega

theorem form_example : (net .ordinary 90000 (-3000) 100).special = 2900 := by decide

end TaxLaw.Passive
