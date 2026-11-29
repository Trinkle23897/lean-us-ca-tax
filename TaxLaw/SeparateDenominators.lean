import TaxLaw.AmountsForPartYear
namespace TaxLaw.ExchangeGainLaw
open Lean
open California (portion share nearest)
open Sourced (Paid)
open PersonalCredit (ProrateKind)
deriving instance DecidableEq,ToJson,FromJson,Repr for ProrateKind
deriving instance ToJson, FromJson, Repr for Paid
def allowable (x : Periods) :=
 if prorated x && 0<totalAGI x && hereAGI x≥0 then
   some (Sourced.shareOf x.allowedWorldDeductions17073 (hereAGI x) (totalAGI x)) else none
/-- Schedule CA (540NR) dollar rounding after the four-place
    percentage, with a hard cap of one. -/
theorem ratio_then_dollars (q : Periods) (n : Int) :
 allowable q=some n ↔ prorated q ∧ totalAGI q>0 ∧ hereAGI q≥0 ∧
   n=(q.allowedWorldDeductions17073 * min 10000 ((hereAGI q*10000+totalAGI q/2)/totalAGI q)+5000)/10000 := by
 unfold allowable
 split
 · rename_i h
   simp only [Bool.and_eq_true,decide_eq_true_eq] at h
   simp [Sourced.shareOf,share,portion,nearest,California.pos,h];grind
 · grind
structure Claimed where
 kind : ProrateKind
 allowableAfterPhaseout : Nat
 taxableHere : Nat
 taxableWorld : Nat
 deriving ToJson,FromJson,Repr
def limitClaim (x : Claimed) :=
 if x.kind==.normal && x.taxableWorld==0 then none else
    some (PersonalCredit.allocated x.kind x.allowableAfterPhaseout (share x.taxableHere x.taxableWorld).toNat)
def Which (p : Claimed) (v : Option Nat) :=
 match p.kind with
 | .pte | .whollyCalifornia=>v=some p.allowableAfterPhaseout
 | .renter | .otherState=>v=none
 | .normal=>p.taxableWorld>0 ∧
    v=some (portion p.allowableAfterPhaseout (share p.taxableHere p.taxableWorld)).toNat
theorem choose_fraction (x : Claimed) (v : Option Nat) :
 limitClaim x=some v ↔ Which x v := by
 have h:0≤share x.taxableHere x.taxableWorld := by
   simp only [share,nearest,California.pos]
   split
   · omega
   · have a:0≤(max 0 (x.taxableHere:Int)*10000+(x.taxableWorld:Int)/2)/x.taxableWorld:=by
         apply Int.ediv_nonneg <;>omega
     omega
 cases k:x.kind <;>simp [limitClaim,Which,k,PersonalCredit.allocated] <;>grind

/-- For the statutory §17302 calculation. If the Schedule CA
    treatment of a resident-period payment differs, use the
    Sourced.apportioned comparison and document the resolution. -/
def paymentData (q : Paid) :=
 Sourced.notFullYear q.place && q.onDate.valid && q.document.executed.valid && q.document.document != .other &&
 q.document.revisions.all (fun r=>r.modified.valid && r.modified.stamp≥q.document.executed.stamp)
def oldCash (x : Paid) :=
 Sourced.notFullYear x.place && Alimony.old x.document true x.onDate
def deductibleHere (q : Paid) :=
 if !paymentData q then none else if oldCash q then
   Sourced.ratable q.deductibleUnder2015 q.beforeCA q.beforeWorld else some 0
theorem pre_support_ratio (q : Paid) (v : Nat) :
 deductibleHere q=some v ↔ paymentData q ∧ v≤q.deductibleUnder2015 ∧
 (if oldCash q then q.beforeWorld>0 ∧
   v=min q.deductibleUnder2015 (nearest (q.deductibleUnder2015 * max q.beforeCA 0) q.beforeWorld).toNat
  else v=0) := by
 cases h:oldCash q <;>simp [deductibleHere,h,Sourced.ratable] <;>grind
def alimonyDates (express : Bool) : Paid :=
 ⟨.nonresident ⟨50000,0⟩,⟨⟨2025,12,31⟩,.writtenSeparation,[⟨⟨2026,1,8⟩,false,express⟩]⟩,
   ⟨2026,1,23⟩,8500,50000,120000⟩
end TaxLaw.ExchangeGainLaw
