import TaxLaw.PartialResidence
namespace TaxLaw.Rebuilding
open Lean
open California
-- Chronologically ordered, disjoint full calendar months of
-- one continuously owned home. A longer call is outside this
-- entry. Use the isolated test if service exceeds its aggregate cap.
structure Period where
  duration : Nat
  ownerPrimary : Bool
  spousePrimary : Bool
  formerSpousePrimary : Bool
  postingOfEitherSpouse : Option Assignment
  temporaryForQualifiedReason : Bool
  deriving Repr, FromJson, ToJson

def used (p : Period) := p.ownerPrimary || p.spousePrimary
def suspended (p : Period) :=
  p.postingOfEitherSpouse.any (fun a => DwellingSale.eligible (orders a p.duration))
def exemptDuty (p : Period) :=
  p.postingOfEitherSpouse.any (fun a => official (orders a p.duration))

def runs (p : Period) := if suspended p then 0 else p.duration
def covered (budget : Nat) (p : Period) :=
  if suspended p && 0 < budget then p.duration else min p.duration budget

def counted (backwards : List Period) (budget : Nat) : Nat :=
  match backwards with
  | [] => 0
  | p::rest => covered budget p + counted rest (budget-runs p)

def time (v : List Period) := (v.map Period.duration).sum
def frozen (v : List Period) := time (v.filter suspended)

theorem window_bounds (v : List Period) (n : Nat) :
    min (time v) n ≤ counted v n ∧ counted v n ≤ min (time v) (n+frozen v) := by
  unfold frozen time
  induction v generalizing n with
  | nil => simp [counted]
  | cons p tail ih =>
    have h := ih (n-runs p)
    cases e : suspended p <;> by_cases l : 0 < n <;>
      simp [counted,covered,runs,l,e] at * <;> omega

theorem at_most_fifteen (v : List Period) (maxTen : frozen v ≤ 120) :
    counted v 60 ≤ 180 ∧
    (frozen v = 0 → counted v 60 = min (time v) 60) := by
  obtain ⟨a,b⟩ := window_bounds v 60
  omega

-- The ownership denominator includes periods before 2009. Test
-- nonprincipal days only after 2008. A day is excepted at most once.
structure DaySplit where
  total : Nat
  postUse : Nat
  duty : Nat
  temporary : Nat
  deriving DecidableEq, Repr, ToJson

def nonUse (p : Period) (since2009 afterLastInWindow : Nat) : DaySplit :=
  if used p || p.formerSpousePrimary then ⟨0,0,0,0⟩
  else if exemptDuty p then ⟨since2009,0,since2009,0⟩
  else if p.temporaryForQualifiedReason then ⟨since2009,0,0,since2009⟩
  else ⟨since2009,min since2009 afterLastInWindow,0,0⟩

theorem nonoverlap (p : Period) (d w : Nat) :
    let q := nonUse p d w
    q.postUse + q.duty + q.temporary ≤ q.total ∧ q.total ≤ d ∧
    (p.formerSpousePrimary ∨ d = 0 → q.total = 0) := by
  simp only [nonUse]
  grind

structure Window where
  beginning : Date
  past : Date
  countedMonths : Nat
  headUse : Nat
  partnerUse : Nat
  nonprimaryAfter2008 : DaySplit
  deriving Repr, ToJson, DecidableEq

def onePeriod (acquired : Date) (p : Period) (available n : Nat) (laterUse : Bool) : Window :=
  let hi := ISO.afterMonths acquired available
  let lo := ISO.afterMonths acquired (available-p.duration)
  let usedWindow := covered n p
  let withinWindow := ISO.afterMonths acquired (available-usedWindow)
  let days := Home.ordinal hi - max (Home.ordinal lo) (Home.ordinal ⟨2009,1,1⟩)
  let post := if laterUse then 0 else Home.ordinal hi - Home.ordinal withinWindow
  ⟨lo,hi,usedWindow,if p.ownerPrimary then usedWindow else 0,
   if p.spousePrimary then usedWindow else 0, nonUse p days post⟩

def look (acquired : Date) (seq : List Period) (available budget : Nat) (laterUsed : Bool) : List Window :=
  match seq with
  | [] => []
  | p::tail => onePeriod acquired p available budget laterUsed ::
     look acquired tail (available-p.duration) (budget-runs p) (laterUsed || used p)

theorem clock_reported (d : Date) (v : List Period) (available n : Nat) (last : Bool) :
    ((look d v available n last).map Window.countedMonths).sum = counted v n := by
  induction v generalizing available n last with
  | nil => rfl
  | cons p tail ih => simp [look,counted,onePeriod,ih]

def ownership (atStart endDate : Date) (a : List Window) : Home.Periods :=
  let days := a.map Window.nonprimaryAfter2008
  ⟨civilDay endDate-civilDay atStart,(days.map DaySplit.total).sum,(days.map DaySplit.postUse).sum,
    (days.map DaySplit.duty).sum,(days.map DaySplit.temporary).sum⟩
end TaxLaw.Rebuilding
