import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalStartupGains

namespace TaxLaw.CheckFederalPartnerRollover
open Lean StatutoryCheck

open CheckFederalShareHistory
open CheckFederalStartupGains (Lot)

-- Capital observations use the same denominator after the attribution
-- and dilution rules in §1.1045-1(d)(2)-(3). Exclude P&L allocations.
structure Capital where
  scale : Nat
  opening : Nat
  later : List Nat
  deriving Repr, ToJson, FromJson

def Capital.low (c : Capital) := c.later.foldr min c.opening
def Capital.valid (c : Capital) :=
  c.scale > 0 && c.opening ≤ c.scale && c.later.all (· ≤ c.scale)

theorem lowest_share (c : Capital) :
    c.low ∈ c.opening :: c.later ∧ (∀ x ∈ c.opening :: c.later, c.low ≤ x) := by
  rcases c with ⟨scale,first,xs⟩
  simp only [Capital.low]
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.foldr_cons,List.mem_cons] at *; grind

inductive Interest where
  | pass (partnershipGainCents : Nat)
  | distributedPart (basisOfSoldCents : Nat)
  | liquidatingOrAll (valueReceived valueOfType basisOfTypeCents unitsSold unitsReceived : Nat)
  deriving Repr, ToJson, FromJson

def Interest.valid : Interest → Bool
  | .liquidatingOrAll v t _ s n => v > 0 && v ≤ t && s > 0 && s ≤ n
  | _ => true

-- Compute the largest whole-cent deferral within the federal limit.
-- Combine the two fractions before projecting to cents.
def nonrecognition (gross : Nat) (c : Capital) (i : Interest) :=
  let q := c.low
  match i with
  | .pass gain => q*gain / c.scale
  | .distributedPart b => q*(gross-b) / c.scale
  | .liquidatingOrAll v t b s n => q*(gross*t*n-b*s*v)/(c.scale*v*n)

def regulation (gross : Nat) (c : Capital) (i : Interest) :=
  match i with
  | .pass gain => gain*c.low / c.scale
  | .distributedPart b => (gross*c.low-b*c.low) / c.scale
  | .liquidatingOrAll v t b s n =>
    let proceeds := gross*c.low*t*n
    let adjusted := b*c.low*s*v
    (proceeds-adjusted)/(v*n*c.scale)

theorem statutory_share (g : Nat) (s : Capital) (i : Interest) :
    nonrecognition g s i = regulation g s i := by
  cases i <;> simp [nonrecognition,regulation,Nat.mul_sub_right_distrib,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

def distribution : Transfer → Bool
  | .partnerDistribution _ => true
  | _ => false

def throughPartnership (x : Lot) := x.stock.passThrough.any (fun p => p.kind == .partnership)
def needsShare (x : Lot) := throughPartnership x || x.stock.transfersInOrder.any distribution
def consistent (x : Lot) (e : Interest) : Bool :=
  match e with
  | .pass _ => throughPartnership x
  | _ => x.stock.transfersInOrder.any distribution

-- A partnership sale is capped by the regulation instead of the
-- §1202(g)(3) exclusion ceiling. For other pass-throughs retain (g).
def eligible (x : Lot) :=
  let profit := x.proceedsCents - qualifiedBasis x.stock.issued.origin x.basis
  if throughPartnership x then min profit ((firstLimitation x.stock.transfersInOrder).getD profit)
  else permittedGain x.stock profit

noncomputable def builtin (x : Lot) :=
  let n := x.proceedsCents - qualifiedBasis x.stock.issued.origin x.basis
  if throughPartnership x then min ((x.stock.transfersInOrder.filterMap frozen).head?.getD n) n
  else capitalEligible x.stock n

theorem inherited_limit (x : Lot) : eligible x = builtin x := by
  simp [eligible,builtin,first_transfer,pass_through_limit,Nat.min_comm]

def ceiling (x : Lot) (owner : Option (Capital × Interest)) : Option Nat :=
  if needsShare x then owner.bind (fun (c,i) =>
    if c.valid && i.valid && consistent x i then some (min (eligible x) (nonrecognition x.proceedsCents c i))
    else none)
  else some (eligible x)

noncomputable def maximum (x : Lot) (owner : Option (Capital × Interest)) : Option Nat :=
  if !needsShare x then some (builtin x) else match owner with
  | none => none
  | some (c,i) => if consistent x i && i.valid && c.valid then
    some (min (regulation x.proceedsCents c i) (builtin x)) else none

theorem partner_limit (x : Lot) (o : Option (Capital × Interest)) :
    ceiling x o = maximum x o := by
  cases o <;> simp [ceiling,maximum,statutory_share,inherited_limit,Nat.min_comm] <;> grind

theorem diluted_then_restored :
    nonrecognition 700 ⟨10,8,[6,8]⟩ (.pass 1000) = 600 ∧
    nonrecognition 700 ⟨10,8,[6,8]⟩ (.distributedPart 300) = 240 ∧
    nonrecognition 700 ⟨10,8,[6,8]⟩ (.liquidatingOrAll 7 10 200 1 2) = 540 := by decide +kernel

end TaxLaw.CheckFederalPartnerRollover
