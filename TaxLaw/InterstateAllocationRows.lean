import TaxLaw.IndividualEstimateLaw
import TaxLaw.ResidentTrustCredits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open MembersLaw (Across SplitCredit Reciprocity)

-- Elect the text of the reciprocity rule by law. The extra factual
-- check compares that result with the year-specific Schedule S list.
-- A disagreement calls for review before either credit is posted.
structure InterstateReturn where
  schedule : Across
  law : Reciprocity
  creditAgainstCaliforniaAMT : Bool
  deriving Repr, ToJson, FromJson

def correctStates (resident : Bool) (x : InterstateReturn) :=
  let s := x.schedule.overlap.authority
  !s.californiaGroupNonresident && !s.otherStateGroup18535Return &&
  MembersLaw.reciprocal resident x.law == Reciprocal.eligible resident s

def creditToPost (resident : Bool) (x : InterstateReturn) : Option Nat :=
  if x.creditAgainstCaliforniaAMT then some 0
  else if correctStates resident x then
    (MembersLaw.crossing resident x.schedule).map (·.otherStateUsed)
  else none

theorem posting_needs_both (r : Bool) (x : InterstateReturn) (n : Nat)
    (h : !x.creditAgainstCaliforniaAMT) :
    creditToPost r x = some n ↔ correctStates r x ∧ MembersLaw.enough x.schedule ∧
      n = (MembersLaw.postSplit r x.schedule).otherStateUsed := by
  cases e : correctStates r x <;> cases a : MembersLaw.enough x.schedule <;>
    simp_all [creditToPost,MembersLaw.crossing] <;> grind

def creditPostingRow (r : Bool) (x : InterstateReturn) :=
  let amount := creditToPost r x
  baseLine amount.isSome (amount.getD 0) ++
    missingEstimate amount.isNone "Review Schedule S, the other state's law, both income bases and any group return."

def bySProfile (tax : Reciprocal.Payment) :=
  match tax.whoPaid with | .sCorp a b => (true,a,b) | _ => (false,false,false)

def creditSharedRows (t : Reciprocal.Payment) : List EstimateLine :=
  let s := bySProfile t
  let p := match t.whoPaid with | .partnership => true | _ => false
  let valid := Reciprocal.reasonable t
  let taxable := Reciprocal.qualifyingTax t
  let money := Reciprocal.paid t
  [taxLine (p || s.1) "Treat the eligible owner's share as a direct payment for §§18001 and 18002." ++
    missingEstimate (!valid) "Check each owner's share of the entity payment.",
   [clause (p && valid) (!taxable) (.dollars money)],
   [clause (s.1 && valid) (!taxable) (.dollars money)],
   taxUnless s.1 (!(s.2.1 || s.2.2)) "Eligible S corporation jurisdiction.",
   taxLine s.2.1 "No S election available there.",
   taxLine s.2.2 "The other state taxes S corporations and this corporation elected there."]

def sIncomeShare (x : InterstateReturn) :=
  let t := x.schedule.overlap.tax
  baseLine (Reciprocal.reasonable t && Reciprocal.allowedGross t.whoPaid)
    (Reciprocal.paid t)

def residentShareRows (x : InterstateReturn) : List EstimateLine :=
  let q := x.law
  let ready := MembersLaw.enough x.schedule
  [creditPostingRow true x,
   taxUnless q.caSourcingPlacesItThereTaxedIrrespectiveOfDomicile q.californianUnder17014b
     "Taxable irrespective of residence on income sourced there by California rules.",
   taxLine q.californianUnder17014b "Waive paragraph (1) for the §17014(b) resident.",
   baseLine q.otherCreditsCAPerson 0,
   baseLine ready (MembersLaw.postSplit true x.schedule).californiaLimit.toNat,
   baseLine x.creditAgainstCaliforniaAMT 0, sIncomeShare x,
   taxLine true "Use California nonresident sourcing rules with the other jurisdiction as the source state."]

def visitorShareRows (x : InterstateReturn) : List EstimateLine :=
  let q := x.law
  let ready := MembersLaw.enough x.schedule
  let caps := MembersLaw.postSplit false x.schedule
  [creditPostingRow false x,
   taxLine (q.otherIsResidenceState && (!q.otherTaxesCAPersonOnSourcesThere || q.otherCreditsCAPerson))
     "The residence state exempts this source income or credits California residents.",
   baseLine q.otherCreditsOwnResidentsUnconditionally 0,
   baseLine ready caps.otherLimit.toNat,
   baseLine ready caps.californiaLimit.toNat,
   baseLine x.creditAgainstCaliforniaAMT 0, sIncomeShare x]

def fiduciaryShareRows (beneficiary : Bool) (x : Reciprocal.Fiduciary) : List EstimateLine :=
  let val := MembersLaw.trustAmount beneficiary x
  let a := x.overlap
  let can := MembersLaw.trustCan beneficiary x
  [[clause (can && val.isSome) False (.signedDollars (val.getD 0))] ++
    baseLine (!can) 0 ++ missingEstimate (can && val.isNone) "Verify both income denominators.",
   baseLine (can && val.isSome) (California.portion a.taxPaidThere (California.share a.doubleTaxedThere a.otherAGI)).toNat,
   baseLine (can && val.isSome) (California.portion x.taxHere (California.share a.doubleTaxedHere x.incomeHere)).toNat]

def trustTwoStates : Reciprocal.Fiduciary :=
  ⟨true,true,true,false,120000,7200,⟨30000,25000,100000,9200⟩⟩
def creditFixture (here : Bool) : InterstateReturn :=
  ⟨MembersLaw.overlapping here,
    if here then ⟨false,true,false,true,false,true,false⟩ else MembersLaw.exampleReverse, false⟩

theorem opposite_state_limits :
    creditToPost true (creditFixture true) = some 2500 ∧
    creditToPost false (creditFixture false) = some 4900 ∧
    creditToPost true {(creditFixture true) with law := MembersLaw.exampleReverse} = none ∧
    MembersLaw.trustAmount false trustTwoStates = some 1800 ∧
    creditToPost true {(creditFixture true) with creditAgainstCaliforniaAMT := true} = some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
