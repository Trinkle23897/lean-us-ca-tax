import TaxLaw.ZoneWages
import TaxLaw.CombinedReporting
namespace TaxLaw.Elections
open SourceReading Lean Markets

structure Holding where
  votes : Fraction
  value : Fraction
  deriving Repr, ToJson, FromJson
def eighty (f : Fraction) := f.valid && 5*f.owned ≥ 4*f.total
def affiliatedShares (q : Holding) := eighty q.votes && eighty q.value
def controlledShares (q : Holding) := eighty q.votes || eighty q.value
def excludedPreferred (voteless limitedPreferredNoAppreciation limitedRedemption nonconvertible : Bool) :=
  voteless && limitedPreferredNoAppreciation && limitedRedemption && nonconvertible

-- Each position after the first can aggregate direct holdings of
-- preceding members. The first establishes a direct link to parent.
structure Group where
  firstDirectLink : Holding
  others : List Holding
  allIncludible : Bool
  returningSameParentMonthAfterExitYear : Option Nat
  secretaryReentryWaiver : Bool
  everyMemberConsentsIncludingFormer : Bool
  electOrPreviouslyRequired : Bool
  deriving Repr, ToJson, FromJson
def affiliated (x : Group) :=
  x.allIncludible && affiliatedShares x.firstDirectLink && x.others.all affiliatedShares
def mayJoin (x : Group) :=
  affiliated x && (x.secretaryReentryWaiver || x.returningSameParentMonthAfterExitYear.all (fun m => m ≥ 61))
def filesGroup (x : Group) :=
  mayJoin x && x.everyMemberConsentsIncludingFormer && x.electOrPreviouslyRequired
def membership : Article "US:1504" :=
  ⟨direct (fun _ => true) (fun x => (affiliated x,mayJoin x))⟩
def consolidatedReturn : Article "US:1501" := ⟨direct mayJoin filesGroup⟩
-- Regulatory authority continues after affiliation. These two
-- cross-references alone do not determine which remedy applies.
def consolidationPower : Article "US:1502" :=
  ⟨direct (fun x : Bool × Bool => x.1 || x.2)
    (fun _ => ["groupAndEachMember","clearlyReflectIncomeAndFactors","preventAvoidance","mayDifferFromSeparateRules"])⟩
def references : Article "US:1505" :=
  ⟨direct (fun x : Bool × Bool => x.1 || x.2)
    (fun x => (if x.1 then ["US:6503/a/1"] else []) ++ if x.2 then ["US:482"] else [])⟩
theorem both_for_affiliation (q : Holding) (h : affiliatedShares q = true) :
    controlledShares q = true := by simp [affiliatedShares] at h; simp [controlledShares,h]
theorem former_member (q : Group) (m : Nat) (hm : m ≤ 60)
    (e : q.returningSameParentMonthAfterExitYear = some m) (k : !q.secretaryReentryWaiver) :
    filesGroup q = false := by simp [mayJoin,filesGroup,e] at *; grind

-- For other sections use their formulation and ownership attribution.
-- Here the brother-sister test is solely for this Part (§1563(f)(5)).
def siblingShares (sameOwnersProportionalBP : List (Nat × Nat)) :=
  sameOwnersProportionalBP.length ≤ 5 &&
  (sameOwnersProportionalBP.map (fun q => min q.1 q.2)).sum > 5000
def component (onDecember everBefore categoricallyExcluded : Bool) (daysPrior daysHeld : Nat) :=
  !categoricallyExcluded && (onDecember || everBefore) && 2*daysHeld ≥ daysPrior
def controlled : Article "US:1563" :=
  ⟨direct (fun x : Holding × List Holding => (x.1::x.2).all (fun q => q.votes.valid && q.value.valid))
    (fun x => (x.1::x.2).all controlledShares)⟩
def oneGroupLimit (somePersonalService : Bool) := if somePersonalService then 150000 else 250000
-- Return a rational allotment as numerator and denominator.
def accumulatedCap : Article "US:1561" :=
  ⟨direct (fun q : Bool × Nat × Bool => q.2.1 > 0 && q.2.2)
    (fun q => (oneGroupLimit q.1,q.2.1))⟩
theorem controlled_only :
    let q : Holding := ⟨⟨80,100⟩,⟨79,100⟩⟩
    controlledShares q = true ∧ affiliatedShares q = false ∧
      component false true false 364 182 = true ∧ component true true false 364 181 = false ∧
      siblingShares [(6000,1500),(4000,3500)] = false := by decide +kernel
end TaxLaw.Elections
