import TaxLaw.FinancialDisabilityAcrossCodes
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
-- Limit the day scan to the jointly asserted range of disabilities.
-- The proof below shows that clipping never removes an eligible day.
def span : List Incapacity → Option Days
 | [] => none
 | i::xs =>
   match span xs with
   | none => some i.days
   | some s => some ⟨min i.days.first s.first,max i.days.afterLast s.afterLast⟩

theorem extent_for (xs : List Incapacity) (i : Incapacity) (h : i∈xs) :
    ∃ w, span xs=some w ∧ w.first≤i.days.first ∧ i.days.afterLast≤w.afterLast := by
  induction xs with
  | nil => simp at h
  | cons j rest ih =>
    rcases List.mem_cons.mp h with head | tail
    · subst j
      simp only [span]
      cases span rest <;> simp <;> omega
    · obtain ⟨w,t,a,b⟩ := ih tail
      simp only [span,t]
      exact ⟨_,rfl, Nat.le_trans (Nat.min_le_right ..) a,Nat.le_trans b (Nat.le_max_right ..)⟩

def withinClaim (h : History) (lo hi : Nat) : Days :=
 match span h.unable with
 | none => ⟨0,0⟩
 | some w => ⟨max lo w.first,min hi w.afterLast⟩

theorem all_eligible_days (kind : ClockKind) (h : History) (lo hi d : Nat) :
    d∈paused kind h (withinClaim h lo hi) ↔ d∈paused kind h ⟨lo,hi⟩ := by
  rw [day_iff,day_iff]
  dsimp only
  constructor
  · rintro ⟨a,b,c⟩
    cases t : span h.unable <;> simp [withinClaim,t] at a b
    exact ⟨by omega,by omega,c⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨i,mem,_,day⟩ := c.2.2.1
    obtain ⟨w,t,l,r⟩ := extent_for h.unable i mem
    simp [Days.contains] at day
    refine ⟨?_,?_,c⟩ <;> simp [withinClaim,t] <;> omega

def daysStopped (kind : ClockKind) (h : History) (start claim : Date) : Nat :=
  (paused kind h (withinClaim h (civilDay start) (civilDay claim))).length

/-- Compare the excess over an inclusive nominal limit with eligible
    whole civil days elapsed while the clock runs, before the claim. -/
def sufficesAt (k : ClockKind) (h : History) (start finish claim : Date) :=
  claim.stamp≤finish.stamp ||
    civilDay claim≤civilDay finish + daysStopped k h start claim

def fitsPeriod (k : ClockKind) (h : History) (months : Nat) (start claim : Date) :=
  sufficesAt k h start (Procedure.months start months) claim

def activeHistory : History := ⟨true,false,[],[]⟩

theorem absent_days (k : ClockKind) (start claim : Date) :
    daysStopped k activeHistory start claim=0 := rfl

theorem beyond_nominal (k : ClockKind) (h : History) (start finish claim : Date)
   (late : finish.stamp<claim.stamp) :
   sufficesAt k h start finish claim ↔
     civilDay claim - civilDay finish≤daysStopped k h start claim := by
  simp [sufficesAt,Nat.not_le.mpr late];omega
end TaxLaw.ReturnsAndCollectionLaw
