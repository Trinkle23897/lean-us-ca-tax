import TaxLaw.YearsOfRestrictedLoss
import TaxLaw.SeparateDenominators

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExchangeGainLaw (Periods Amount)

def stateIncomeAreas (p : Periods) : List EstimateLine :=
  let valid := ExchangeGainLaw.prorated p
  let part := fun (home : Bool) =>
    ((p.items.filter fun i => i.residentWhenTaken==home).map ExchangeGainLaw.here).sum
  [[clause valid False (.signedDollars (ExchangeGainLaw.hereAGI p)),
    clause valid False (.signedDollars p.stateOnlyAdjustment)] ++
      missingEstimate (!valid) "Classify jurisdiction, residence and adjustments",
   [clause valid False (.signedDollars (part true))],
   [clause valid False (.signedDollars (part false))]]

inductive MovedSupport where
  | instrument (q : Sourced.Paid)
  | annual (q : Sourced.SupportCase)
  deriving Repr, ToJson, FromJson

def allocatedCash (a : MovedSupport) : EstimateLine × EstimateLine :=
  match a with
  | .instrument q =>
    let n := ExchangeGainLaw.deductibleHere q
    let ok := n.isSome && q.document.executed.stamp ≤ q.onDate.stamp
    let continuing := ExchangeGainLaw.oldCash q
    (baseLine (ok && continuing) (n.getD 0) ++
      missingEstimate (!ok) "Review nonresident status, dates and pre-support AGIs",
     baseLine (ok && !continuing) 0)
  | .annual q =>
    match Sourced.apportioned q with
    | .error s => (missingEstimate true s, taxLine false "No calculation")
    | .ok t =>
      (taxLine true "Schedule column E, whole-year ratio comparison, federal tax, state tax" ++
       [clause True False (.dollars t.columnE),clause True False (.dollars t.uniformRatioOnAll),
        clause True False (.signedDollars t.owner.federal.line.netTax),
        clause True False (.signedDollars t.owner.california.netTax)] ++
         missingEstimate (t.columnE != t.uniformRatioOnAll) "Reconcile statute and form for resident-period payments",
       taxLine true "2025 payments precede new state cutoff")

def proratedSupport (q : MovedSupport) : List EstimateLine :=
  let c := allocatedCash q
  [taxLine true "California portion of maintenance" ++ c.1,
   taxLine true "Test execution and express modifications" ++ c.2]

def stateRetirementBase (q : Sourced.RetirementCost × Periods × Periods) : List EstimateLine :=
  let compensation := q.2.1
  let earned := q.2.2
  let ok := ExchangeGainLaw.prorated compensation && ExchangeGainLaw.prorated earned &&
    compensation.daysResident==earned.daysResident
  let both := fun (a : Bool) =>
    [clause (a && ok) False (.signedDollars (ExchangeGainLaw.hereAGI compensation)),
     clause (a && ok) False (.signedDollars (ExchangeGainLaw.hereAGI earned))]
  let ira := match q.1 with | .retirement219 => true | _ => false
  [both (Sourced.covered q.1) ++ missingEstimate (!ok) "Use the same period and California earnings for both bases",
   both ira,both (!ira && Sourced.covered q.1)]

def supportByPeriod (part : Bool) :=
  (Sourced.apportioned (Sourced.sample part)).toOption.map fun q =>
    (q.columnE,q.uniformRatioOnAll,q.owner.federal.line.netTax,q.owner.california.netTax,q.hypotheticalUniformStateTax)

set_option maxRecDepth 100000 in
theorem payment_period_and_modification :
    supportByPeriod true = some (6400,4000,13455,1542,1652) ∧
    ExchangeGainLaw.deductibleHere (ExchangeGainLaw.alimonyDates false) = some 3542 ∧
    ExchangeGainLaw.deductibleHere (ExchangeGainLaw.alimonyDates true) = some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
