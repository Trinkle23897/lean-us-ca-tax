import TaxLaw.ParcelPartition
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
def useAbstract (adopt certifiedContinued august requestTogether fixedDate : Bool) :=
 adopt && certifiedContinued && (august || (requestTogether && fixedDate))
def destination (alternative afterDefault : Bool) :=
 if !alternative then "delinquent" else if afterDefault then "abstract" else "secured"
theorem no_substitute (adopt august request fixed : Bool) :
 useAbstract adopt false august request fixed = false := by simp [useAbstract]
def eliminate : Article "CA:2851" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (secondDelinquent,elected,certifiedList) := q
    secondDelinquent && elected && certifiedList)⟩
def alternateRoll : Article "CA:2852" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (resolution,certified,byAugust1BeforeLien,jointRequest,effectiveSpecified) := q
    useAbstract resolution certified byAugust1BeforeLien jointRequest effectiveSpecified)⟩
def book : Article "CA:2853" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (alternative,afterDefault) := q
    destination alternative afterDefault)⟩
def prepare : Article "CA:2855" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (byJune1,securedPenaltyAndCosts,charged,certifiedDelivered) := q
    byJune1 && securedPenaltyAndCosts && charged && certifiedDelivered)⟩
def makeAvailable : Article "CA:2856" :=
  ⟨auditorReport.rule⟩
def securedOath : Article "CA:2857" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (administeredAndSubscribedSecured,paidCredited) := q
    administeredAndSubscribedSecured && paidCredited)⟩
def footSecured : Article "CA:2858" :=
  ⟨creditAtFinal.rule⟩
def successor : Article "CA:2859" :=
  ⟨handover.rule⟩
def delayed : Article "CA:2860" :=
  ⟨personalExposure.rule⟩
def noCredit : Article "CA:2861" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (actionCommenced,uncollected,otherwiseCredit) := q
    if actionCommenced then 0 else min uncollected otherwiseCredit)⟩
def proof : Article "CA:2862" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (unpaidOnRoll,contradicted) := q
    unpaidOnRoll && !contradicted)⟩
end TaxLaw.BillPayment
