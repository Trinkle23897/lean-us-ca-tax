import TaxLaw.ReviewEvidence
import TaxLaw.DeferralAndMatchingPercentages

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open CorporateEarningsLaw (PlanContributor TestingPercentage validPercentRoster passesPercentage
  contributionBP comparisonBP maximumTestBP totalCounted unequalWageADP)

-- Already aggregated eligible participants, including noncontributors.
-- Counted deferrals exclude section 414(v) catch-ups due to statutory or
-- plan limits. ADP-limit catch-ups are applied after dollar apportionment.
structure ContributionFacts where
  high : List PlanContributor
  other : List PlanContributor
  currentYear : Bool
  firstNotSuccessor : Bool
  remainingCatchupCents : Option (List Nat)
  deriving Repr, ToJson, FromJson

def testFor (c : ContributionFacts) : TestingPercentage :=
  { high := c.high, other := c.other, currentYear := c.currentYear,
    firstNotSuccessor := c.firstNotSuccessor }

-- Participants below the remaining group's average allowance keep their
-- entire balance. Each further pass removes at least one participant.
def levelRemainder : Nat → List Nat → Nat → Nat × Nat
  | 0, _, _ => (0,1)
  | remaining+1, xs, target =>
    let count := xs.length
    let (retain,active) := xs.partition (fun x => x*count < target)
    if retain.isEmpty then (target,max 1 count)
    else levelRemainder remaining active (target-retain.sum)

def sharedLevel (xs : List Nat) (target : Nat) :=
  levelRemainder xs.length xs target

def balanceAtRatio (a : Nat × Nat) (p : PlanContributor) : PlanContributor :=
  if contributionBP p*a.2 <= a.1 then p
  else {p with countedCents := min p.countedCents (p.compensationCents*a.1 / (10000*a.2))}

-- Any indivisible cents retained at a tied final level are assigned
-- in roster order. Principal only, before plan earnings adjustments.
def allocateByDollars (ceiling remainder : Nat) : List Nat → List Nat
  | [] => []
  | amount :: tail =>
    let cent := if amount > ceiling && remainder > 0 then 1 else 0
    (amount-ceiling-cent) :: allocateByDollars ceiling (remainder-cent) tail

def apportionedExcess (q : TestingPercentage) : Option (List Nat) := do
  guard (validPercentRoster q)
  if passesPercentage q then return q.high.map (fun _ => 0)
  let rates := q.high.map contributionBP
  let ceiling := sharedLevel rates (maximumTestBP (comparisonBP q)*rates.length)
  let leveled := q.high.map (balanceAtRatio ceiling)
  guard (passesPercentage {q with high := leveled})
  let allowable := totalCounted leveled
  let contributions := q.high.map (·.countedCents)
  let dollars := sharedLevel contributions allowable
  let assignments := allocateByDollars (dollars.1/dollars.2) (dollars.1%dollars.2) contributions
  guard (assignments.sum == totalCounted q.high - allowable)
  return assignments

def requiredPrincipal (matching : Bool) (excess : List Nat) (available : Option (List Nat)) :
    Option (List Nat) := do
  if matching || excess.sum == 0 then return excess
  let amounts ← available
  guard (excess.length == amounts.length)
  return List.zipWith Nat.sub excess amounts

def contributionCorrections (matching : Bool) (x : ContributionFacts) : List (Norm Effect) :=
  let q := testFor x
  let excess := apportionedExcess q
  let distributions := excess.bind (fun e => requiredPrincipal matching e x.remainingCatchupCents)
  let total := (excess.getD []).sum
  [clause True False (.ratio (maximumTestBP (comparisonBP q)) 10000),
   clause (!validPercentRoster q) False (.missing "Compensation for each positive counted contribution."),
   clause (validPercentRoster q && excess.isNone) False (.conflict "Rounded percentage or total did not reconcile."),
   clause excess.isSome False (.units "counted cents retained after percentage leveling" (totalCounted x.high - total : Nat)),
   clause excess.isSome False (.units "total excess cents before ADP-limit catch-ups" total),
   clause (excess.isSome && distributions.isNone) False (.missing "Unused catch-up capacity for each HCE."),
   clause distributions.isSome False (.cents (distributions.getD []).sum),
   clause (distributions.any (fun ds => ds.sum > 0)) False
     (.duty "Correct allocated principal by the applicable distribution, recharacterization or forfeiture rules. Account for allocable income.")] ++
      (distributions.getD []).map (fun amount => clause True False (.units "HCE correction cents in roster order" amount))

def testSupplement (matching : Bool) : Rule :=
  let x := unequalWageADP 1002000
  rule (contributionCorrections matching) ⟨x.high, x.other, x.currentYear, x.firstNotSuccessor, some [0]⟩

theorem percentage_then_dollars :
    -- 26 CFR 1.401(k)-2(b)(2), Example 1
    apportionedExcess {high := [⟨20000000,1200000⟩,⟨12800000,896000⟩],
                        other := [⟨10000000,300000⟩]} = some [380000,76000] ∧
    -- 26 CFR 1.401(m)-2(b)(2), Example 1(i)-(vi) and the governing
    -- dollar-order rule. The printed (vii) interchanges B and C.
    apportionedExcess {high := [⟨20000000,1400000⟩,⟨15000000,1350000⟩,⟨10000000,1200000⟩],
                        other := [⟨10000000,600000⟩]} = some [225000,175000,25000] ∧
    apportionedExcess (unequalWageADP 1002000) = some [2000] ∧
    requiredPrincipal false [2000] (some [1200]) = some [800] ∧
    requiredPrincipal false [2000] none = none ∧
    requiredPrincipal true [2000] (some [1200]) = some [2000] := by decide +kernel
end TaxLaw.ReviewCorporate
