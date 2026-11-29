import TaxLaw.SourceReading
import TaxLaw.CompensationReturn
import TaxLaw.InterestReturn

/-! Ordinary change-of-control category §280G(b)(2)(A), one
    immediately paid non-plan cash amount, entire five-year base
    period. Compare present value at the change date exactly. -/
namespace TaxLaw.Severance
open SourceReading Lean

structure Ballot where
  noStockReadilyTradable : Bool
  voteDeterminesRightAndIdentitiesAndTimingValid : Bool
  eligibleApprovingVotes : Nat
  allEligibleVotes : Nat
  adequateMaterialDisclosure : Bool
  deriving Repr, ToJson, FromJson

def exemptVote (p : Ballot) := p.noStockReadilyTradable &&
  p.voteDeterminesRightAndIdentitiesAndTimingValid && p.adequateMaterialDisclosure &&
  p.eligibleApprovingVotes*4 > p.allEligibleVotes*3

theorem exactly_three_quarters (p : Ballot) (v : p.eligibleApprovingVotes*4 = p.allEligibleVotes*3) :
    exemptVote p = false := by simp [exemptVote,v]

structure Package where
  disqualifiedIndividual : Bool
  contingentOnQualifyingChange : Bool
  smallBusiness1361bIgnoring1C : Bool
  vote : Option Ballot
  annualCompensationLastFive : List Nat
  immediateCash : Nat
  reasonableFutureProved : Nat
  reasonablePastProved : Nat
  deriving Repr, ToJson, FromJson

def countable (x : Package) := x.immediateCash-x.reasonableFutureProved
def trigger (x : Package) := x.disqualifiedIndividual && x.contingentOnQualifyingChange &&
  !x.smallBusiness1361bIgnoring1C && !x.vote.any exemptVote &&
  countable x * 5 ≥ x.annualCompensationLastFive.sum * 3

/-- Excess in fifths of a dollar. The base offsets proved past
    compensation first. Only the larger of the two reduces excess. -/
def fifths (x : Package) :=
  if trigger x then countable x*5-max x.annualCompensationLastFive.sum (x.reasonablePastProved*5) else 0

theorem one_offset (x : Package) (p : x.reasonablePastProved * 5 ≤ x.annualCompensationLastFive.sum)
    (e : trigger x = true) :
    fifths x + x.annualCompensationLastFive.sum = countable x * 5 := by
  have k := e
  simp only [trigger, Bool.and_eq_true,decide_eq_true_eq] at k
  simp only [fifths,e,↓reduceIte]
  omega

def complete (x : Package) :=
  x.annualCompensationLastFive.length == 5 &&
  x.reasonablePastProved+x.reasonableFutureProved ≤ x.immediateCash &&
  !x.vote.any (fun p => p.eligibleApprovingVotes > p.allEligibleVotes || p.allEligibleVotes == 0)

def limit : Article "US:280G" :=
  ⟨checked complete trigger (fun _ => 0)
    (fun x => countable x*5-max x.annualCompensationLastFive.sum (x.reasonablePastProved*5))
    fifths (fun _ _ => rfl)⟩

def extra (excessCents : Nat) := (excessCents+2)/5
def additional : Article "US:4999" := ⟨direct (fun _ : Nat × Bool => true)
  (fun x => (extra x.1,if x.2 then extra x.1 else 0))⟩

structure Joint where
  employee : Personal.Input
  employer : Corp.Corporation2025
  agreement : Package
  /-- Both jurisdictions covered, no securities-law violation,
      qualified plan, other contingent compensation, §162(m),
      deferred or equity benefits, or additional employer limits.
      Book the event once. Boxes 3/5 supplied separately if applicable. -/
  singleImmediate2025WageNotYetIncludedConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Consequences where
  baseCents : Nat
  comparedAmount : Nat
  qualifies : Bool
  excessCents : Nat
  nondeductible : Nat
  withheld4999Cents : Nat
  addedToSchedule2 : Nat
  owner : Personal.Output
  company : Corp.Both
  deriving Repr, ToJson

def calculate (x : Joint) : Except String Consequences := do
  let r := x.employee
  let h := r.base.household
  let p := x.agreement
  let f := x.employer
  let .allHere := f.state.apportionment | throw "Review corporate sourcing"
  if !x.singleImmediate2025WageNotYetIncludedConfirmed || !complete p ||
      r.base.california.residence.source?.isSome || r.selfEmployment?.isSome ||
      h.seIncome != 0 || r.child.isSome || r.option.isSome || Personal.has2555 r ||
      f.us.retained.isSome || Corp.applicable f.us.group || f.state.solicitation.isSome then
    throw "Need one qualified employee cash payment, full five-year history, ordinary company and documented determinations"
  let amount := p.immediateCash
  let cents := fifths p*20
  let disallowed := (cents+50)/100
  let tax := extra cents
  let rounded := (tax+50)/100
  let ordinary ← Personal.calculate {r with base := {r.base with household := {h with wages := h.wages+amount}}}
  let firm ← Corp.calculate (Interest.deductCompany f (amount-disallowed) (amount-disallowed))
  return ⟨p.annualCompensationLastFive.sum*20,countable p,trigger p,cents,disallowed,tax,rounded,
    Remuneration.schedule2 ordinary rounded,firm⟩

def fired (n : Nat) (approval : Option Nat := none) : Joint :=
  let p : Package := ⟨true,true,false,approval.map (fun a => ⟨true,true,a,10000,true⟩),
    List.replicate 5 100000,n,0,0⟩
  ⟨Cases.baseline,{Cases.company with operatingProfit := 550000},p,true⟩

theorem cliff :
    fifths (fired 299999).agreement = 0 ∧ fifths (fired 300000).agreement = 1000000 := by decide +kernel

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem printed_15a :
    (calculate (fired 400000)).toOption.map (fun x => (x.nondeductible,x.addedToSchedule2)) =
      some (300000,60000) := by decide +kernel

end TaxLaw.Severance
