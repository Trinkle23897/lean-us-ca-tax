import TaxLaw.Ty2025RefundElection
namespace TaxLaw.ConstructionLaw
open Lean
inductive Finding where
 | noValidElection | earlierOverstatement | netTaxChanged | otherAnnualAdjustment
 deriving Repr,ToJson,FromJson,DecidableEq
structure Revised where
 originYear : Nat
 reason : Finding
 claimedCents : Nat
 recomputedCents : Nat
 taxDueFromChangeCents : Nat
 deriving Repr,ToJson,FromJson
structure Correction where
 signedDifference : Int
 asMathematicalError : Bool
 mayAssessUnder19051 : Nat
 deriving DecidableEq,Repr,ToJson

def adjust (later : Bool) (p : Revised) : Option Correction :=
 if !governs (originVersion later) p.originYear ||
    (p.reason == .noValidElection && p.recomputedCents != 0) ||
    (p.recomputedCents ≥ p.claimedCents && p.taxDueFromChangeCents > 0) then none
 else some ⟨(p.claimedCents : Int)-p.recomputedCents,p.claimedCents != p.recomputedCents,p.taxDueFromChangeCents⟩
theorem change_not_just_disallowance (later : Bool) (p : Revised) (v : Correction) :
 adjust later p=some v ↔ governs (originVersion later) p.originYear ∧
 (p.reason = .noValidElection → p.recomputedCents=0) ∧
 (v.mayAssessUnder19051>0 → p.recomputedCents<p.claimedCents) ∧
 v.signedDifference+p.recomputedCents=p.claimedCents ∧
 (v.asMathematicalError=true ↔ p.recomputedCents≠p.claimedCents) ∧
 v.mayAssessUnder19051=p.taxDueFromChangeCents := by
  cases v; unfold adjust;grind

/-- Which film deferrals and overlapping elections may be paid?
    The first inactive year is supplied under the 2024 version. -/
structure FilmPayment where
  validKElection : Bool
  alsoElected3870 : Bool
  otherwiseDueUnderK : Nat
  earnedCreditA : Nat
  paidOrAllowedAllPrior : Nat
  heldForFirstEligibleYear : Nat
  firstInactiveYearUnder2024Law : Option Nat
  year : Nat
  immediatelyPrecedingYearStart : Option Nat
  deriving Repr,ToJson,FromJson
def unlocked (later : Bool) (f : FilmPayment) :=
 if later then f.year ≥ 2027 && f.immediatelyPrecedingYearStart.all (· < 2027)
 else some f.year == f.firstInactiveYearUnder2024Law
def coherentYears (later : Bool) (f : FilmPayment) :=
  f.year ≥ (if later then 2027 else 2025) &&
  f.immediatelyPrecedingYearStart.all (· ≤ f.year) &&
  (f.heldForFirstEligibleYear == 0 || f.immediatelyPrecedingYearStart.isSome)
def payableK (later : Bool) (f : FilmPayment) : Option Nat :=
 if !coherentYears later f || !f.validKElection || f.paidOrAllowedAllPrior > f.earnedCreditA ||
   (!later && f.firstInactiveYearUnder2024Law.isNone && f.heldForFirstEligibleYear > 0) then none
 else
   let early := if unlocked later f then f.heldForFirstEligibleYear else 0
   let now := early+f.otherwiseDueUnderK
   some (if f.alsoElected3870 then Conform.concurrentFilmCeiling f.earnedCreditA f.paidOrAllowedAllPrior now else now)
theorem overlapping_elections (later : Bool) (f : FilmPayment) (v : Nat) :
 payableK later f=some v ↔ coherentYears later f ∧ f.validKElection ∧ f.paidOrAllowedAllPrior≤f.earnedCreditA ∧
  (later ∨ f.firstInactiveYearUnder2024Law.isSome ∨ f.heldForFirstEligibleYear=0) ∧
  let request := f.otherwiseDueUnderK+(if unlocked later f then f.heldForFirstEligibleYear else 0)
  v≤request ∧
  (f.alsoElected3870 → v+f.paidOrAllowedAllPrior≤f.earnedCreditA) ∧
  (v<request → f.alsoElected3870 ∧ v+f.paidOrAllowedAllPrior=f.earnedCreditA) := by
   unfold payableK Conform.concurrentFilmCeiling
   cases f.firstInactiveYearUnder2024Law <;> simp <;> grind
end TaxLaw.ConstructionLaw
