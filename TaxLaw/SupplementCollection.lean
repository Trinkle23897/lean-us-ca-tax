import TaxLaw.SupplementNotice

namespace TaxLaw.Supp
open Lean SourceReading California

structure Delinquency where
  mailed : Date
  paidOrAsOf : Date
  adjustedDate : Date
  afterApplicableClosingTime : Bool
  delinquentAmountCents : Nat
  second : Bool
  actualCostsCents : Nat
  delinquencyDueToCollectorAddressFailure : Bool
  countyDiscretionExercised : Bool

def costs (x : Delinquency) : Nat × Nat :=
  if x.paidOrAsOf.stamp < x.adjustedDate.stamp ||
     (x.paidOrAsOf == x.adjustedDate && !x.afterApplicableClosingTime) ||
     x.paidOrAsOf.stamp ≤ (Statute.plusDays 30 x.mailed).stamp then (0,0)
  else
    let waive := x.delinquencyDueToCollectorAddressFailure || x.countyDiscretionExercised
    let total := Property.delinquencyCents x.delinquentAmountCents x.actualCostsCents x.second
    let penalty := ppm x.delinquentAmountCents 100000
    (if waive then 0 else penalty,total-penalty)

def delinquent : Article "CA:75.52" :=
  ⟨direct (fun x : Delinquency => x.delinquentAmountCents > 0)
      (fun x => (x.mailed,installments x.mailed,costs x))⟩

theorem least_thirty (x : Delinquency)
    (recent : x.paidOrAsOf.stamp ≤ (Statute.plusDays 30 x.mailed).stamp) : costs x = (0,0) := by
  simp [costs,recent]

def defaultLaw : Article "CA:75.53" :=
  ⟨direct (fun unpaidLienPastPublishedCutoffAfterSecond : Bool => unpaidLienPastPublishedCutoffAfterSecond)
    (fun _ => "Apply §3436")⟩

structure Lien where
  noRealPropertyLien : Bool
  initial : Date
  subsequentBeforeBill : Option Date
  countyNextMonth : Bool
  initialAmount : Nat
  allocatedToFormerForStatutoryPeriod : Nat
  subsequentNetChange : Int
  unpaidAfterSecondAtDefault : Bool

structure Split where
  unsecuredCents : Nat
  personalFrom : Date
  lienFrom : Option Date
  securedBalance : Int
  transferDefaultToUnsecured : Bool

def unsecured (x : Lien) : Split :=
  if x.noRealPropertyLien then ⟨x.initialAmount,x.initial,none,0,x.unpaidAfterSecondAtDefault⟩ else
  match x.subsequentBeforeBill with
  | none => ⟨0,x.initial,some x.initial,x.initialAmount,false⟩
  | some later =>
    let start := if x.countyNextMonth then ISO.afterMonths {x.initial with day := 1} 1 else x.initial
    let first := if start.stamp > later.stamp then 0 else
                 min x.initialAmount x.allocatedToFormerForStatutoryPeriod
    ⟨first,start,some later,(x.initialAmount:Int) - first + x.subsequentNetChange,false⟩
def lien : Article "CA:75.54" := ⟨direct (fun _ => true) unsecured⟩

theorem before_billing (x : Lien) (applies : x.noRealPropertyLien = false) (d : Date)
    (change : x.subsequentBeforeBill = some d) :
    (unsecured x).lienFrom = some d ∧
    ((unsecured x).unsecuredCents : Int) + (unsecured x).securedBalance =
      (x.initialAmount:Int) + x.subsequentNetChange := by simp [unsecured,applies,change]; omega

def lowCost (billOrdinance assessmentOrdinance : Bool) (bill cost : Nat) : Option String :=
  if bill ≤ 5000 && bill < cost then
    if billOrdinance then some "cancel bill"
    else if assessmentOrdinance then some "assessor cancellation" else none
  else none

def cancellation : Article "CA:75.55" :=
  ⟨direct (fun _ : Bool × Bool × Nat × Nat => true)
      (fun x => (lowCost x.1 x.2.1 x.2.2.1 x.2.2.2,"No new annual exemption"))⟩

theorem collectors_limit :
    lowCost false true 5000 5000 = none ∧ lowCost true true 5001 6000 = none ∧
    lowCost true true 5000 5001 = some "cancel bill" := by decide +kernel
end TaxLaw.Supp
