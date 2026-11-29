import TaxLaw.MinimumConditions
namespace TaxLaw.CorpContact
open Lean
open Franchise

-- Income year boundaries in normalized YYYYMMDD form. Preserve the
-- express date tests. The user of these historical provisions must
-- first resolve which old income year measures which franchise year.
def rate (first last : Nat) :=
  if last ≤ 19730630 then 760
  else if last < 19800101 then 900
  else if last < 19870101 then 960
  else if first < 19970101 then 930
  else 884

theorem specified_year (first last : Nat) (order : first ≤ last) :
    let r := rate first last
    (last ≤ 19730630 → r = 760) ∧
    (19730630 < last → last < 19800101 → r = 900) ∧
    (19800101 ≤ last → last < 19870101 → r = 960) ∧
    (19870101 ≤ last → first < 19970101 → r = 930) ∧
    (19970101 ≤ first → r = 884) := by unfold rate; grind

def financial (first last : Nat) : Option Nat :=
  if last ≥ 19951231 then some (rate first last+200) else none

theorem uses_23151 (first last : Nat) :
    (financial first last = none ↔ last < 19951231) ∧
    (last ≥ 19951231 → financial first last = some (rate first last+200)) := by
  unfold financial; grind

def charges (p : Period) (first last : Nat) : Option Nat :=
  if taxable .operating p then some (annual {p with rateBps := rate first last}) else none

theorem current_and_previous (p : Period) (first last : Nat)
    (y : 2000 ≤ p.begins) (f : 19970101 ≤ first) (order : first ≤ last) :
    let prior := max p.minimumThen ((p.priorBase*884+5000)/10000)
    let this := max p.minimumNow ((p.currentBase*884+5000)/10000)
    charges p first last =
      if industry p = .operating ∧ p.doesBusiness ∧ ¬p.exempt then
        some (if p.inTransition then prior+this else this)
      else none := by
  have r := (specified_year first last order).2.2.2.2 f
  cases tr : p.inTransition <;> simp [charges,taxable,annual,rated,y,r,tr,and_assoc]

-- Only the CA-source period beginning on/after January 1, 1937,
-- without the Chapter 2 measured base, is furnished to this branch.
def incomeRate (bank samePeriodChapter2 caSource : Bool) (endOfSource first last : Nat) :=
  if !bank && !samePeriodChapter2 && caSource && endOfSource ≥ 19370101 then
    some (rate first last) else none

theorem income_authority (bank chapter source : Bool) (endOfSource first last : Nat) :
    incomeRate bank chapter source endOfSource first last = some (rate first last) ↔
    ¬bank ∧ ¬chapter ∧ source ∧ 19370101 ≤ endOfSource := by
  simp [incomeRate,and_assoc]
end TaxLaw.CorpContact
