import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalIssuer
import TaxLaw.ReviewFederalOrdering
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalReplacements
open Lean StatutoryCheck

open California (Date)
open CheckFederalIssuer
open ReviewFederal (sortedByKey mergeByKey)

-- Costs and bases are those of the actual beneficial purchaser, or
-- the purchaser's share under 26 CFR 1.1045-1(c).
inductive Origin where
  | cost1012 | transferredBasis | fairValueBasis | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Purchase where
  id : Nat
  issued : Issuance
  basisRuleBeforeRollover : Origin
  costCents : Nat
  takenOnPriorSalesCents : Nat
  priorRolloverBasisReductionsCents : Nat
  disposed : Option Date
  deriving Repr, ToJson, FromJson

def acquired (p : Purchase) := p.issued.corporation.date

def valid (p : Purchase) :=
  (acquired p).valid && p.priorRolloverBasisReductionsCents ≤ p.takenOnPriorSalesCents &&
    p.takenOnPriorSalesCents ≤ p.costCents &&
    p.disposed.all (fun d => d.valid && (acquired p).stamp ≤ d.stamp)

def horizon (p : Purchase) :=
  let through := Procedure.months (acquired p) 6
  let last := p.disposed.getD through
  if last.stamp < through.stamp then last else through

def during (sold : Date) (postponed : Option Date) (bought : Date) :=
  let distance := civilDay bought - civilDay sold
  sold.stamp ≤ bought.stamp && (distance < 60 || postponed.any (fun d => bought.stamp ≤ d.stamp))

def timely (sale : Date) (extension : Option Date) (purchase : Date) : Prop :=
  purchase.stamp ≥ sale.stamp ∧ (civilDay purchase ≤ civilDay sale + 59 ∨
    ∃ d, extension = some d ∧ purchase.stamp ≤ d.stamp)

theorem count_sale_day (a b : Date) (p : Option Date) :
    during a p b = true ↔ timely a p b := by
  cases p <;> simp [during,timely] <;> omega

structure Cost where
  id : Nat
  acquiredStamp : Nat
  unusedCents : Nat
  basisCents : Nat
  deriving Repr, DecidableEq, ToJson

-- Stock whose cost already entered an earlier sale can still have
-- remaining basis. Keep those two balances separate.
def cost (p : Purchase) : Cost :=
  ⟨p.id,(acquired p).stamp,p.costCents-p.takenOnPriorSalesCents,
    p.costCents-p.priorRolloverBasisReductionsCents⟩

def screen (sale : Date) (extra : Option Date) (p : Purchase) : Option (List Cost) :=
  if p.basisRuleBeforeRollover != .cost1012 || (acquired p).valid && !during sale extra (acquired p)
    then some []
  else if !valid p then none
  else (test p.issued (horizon p)).map (fun ok => if ok then [cost p] else [])

noncomputable def purchaseRule (sale : Date) (extra : Option Date) (p : Purchase) : Option (List Cost) := by
  classical
  exact if p.basisRuleBeforeRollover = .cost1012 ∧
      (timely sale extra (acquired p) ∨ (acquired p).valid = false) then
      if valid p then match eligibility p.issued (horizon p) with
        | some true => some [cost p]
        | some false => some []
        | none => none
      else none
    else some []

theorem replacement_exact (s : Date) (e : Option Date) (p : Purchase) :
    screen s e p = purchaseRule s e p := by
  simp only [screen,purchaseRule,← count_sale_day,qualification]
  grind

def record (sold : Date) (extra : Option Date) (ps : List Purchase) :=
  (ps.mapM (screen sold extra)).map (fun cs => sortedByKey Cost.acquiredStamp cs.flatten)

noncomputable def byDate (sold : Date) (extra : Option Date) (ps : List Purchase) :=
  (ps.mapM (purchaseRule sold extra)).map (fun cs => mergeByKey Cost.acquiredStamp cs.flatten)

theorem earliest_first (d : Date) (p : Option Date) (xs : List Purchase) :
    record d p xs = byDate d p xs := by
  simp only [record,byDate,funext (replacement_exact d p),ReviewFederal.sorted_by_key_eq]

structure Entry where
  id : Nat
  redemptionWindowEndExclusiveStamp : Nat
  basisReductionCents : Nat
  remainingBasisCents : Nat
  deriving Repr, DecidableEq, ToJson

def reduce (deferred : Nat) : List Cost → List Entry
  | [] => []
  | c::cs =>
    let n := min deferred c.basisCents
    ⟨c.id,c.acquiredStamp+20000,n,c.basisCents-n⟩ :: reduce (deferred-n) cs

-- At each purchase, compare the deferred amount with cumulative
-- prior basis. This is the independent closed-form allocation.
def offsets (total already : Nat) : List Cost → List Entry
  | [] => []
  | c::cs =>
    let next := already+c.basisCents
    let remaining := (next-total) - (already-total)
    ⟨c.id,20000+c.acquiredStamp,c.basisCents-remaining,remaining⟩ :: offsets total next cs

theorem basis_by_purchase (cs : List Cost) (total already : Nat) :
    reduce (total-already) cs = offsets total already cs := by
  induction cs generalizing already with
  | nil => rfl
  | cons c cs ih =>
    simp only [reduce,offsets,List.cons.injEq,Entry.mk.injEq]
    have : total-already-min (total-already) c.basisCents = total-(already+c.basisCents) := by omega
    simp only [this,ih,and_true,true_and]
    omega

theorem conservation (cs : List Cost) (d : Nat) :
    ((reduce d cs).map Entry.basisReductionCents).sum = min d (cs.map Cost.basisCents).sum := by
  induction cs generalizing d with
  | nil => simp [reduce]
  | cons c cs ih => simp only [reduce,List.map_cons,List.sum_cons,ih]; omega

theorem edges :
    during ⟨2025,11,1⟩ none ⟨2025,12,30⟩ = true ∧
    during ⟨2025,11,1⟩ none ⟨2025,12,31⟩ = false ∧
    during ⟨2025,11,1⟩ (some ⟨2026,1,2⟩) ⟨2026,1,2⟩ = true ∧
    during ⟨2025,11,1⟩ (some ⟨2026,1,2⟩) ⟨2025,10,31⟩ = false := by decide +kernel

end TaxLaw.CheckFederalReplacements
