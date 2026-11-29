import TaxLaw.PurchaserExposure
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
structure Installment where
 written : Bool
 mutualChange : Bool
 compliant : Bool
 jeopardy : Bool
 fraud : Bool
 noticeFinal : Date
 signedOn : Date
 explainedMailWithReview : Option Date
def relief (q : Installment) :=
 q.written && q.compliant && !q.fraud && q.noticeFinal.stamp ≤ q.signedOn.stamp &&
 q.signedOn.stamp ≤ (California.Statute.plusDays 45 q.noticeFinal).stamp
def arrangement (penaltySection : Nat) (special : Bool) (q : Installment) :=
 let mayEnd := q.written && !q.compliant
 let expedited := q.jeopardy && special && mayEnd
 let due : Option Date := if mayEnd && !expedited then q.explainedMailWithReview.map (California.Statute.plusDays 15) else none
 (q.written && q.mutualChange, due, expedited, if relief q then some penaltySection else none)
theorem fraud_preserves_penalty (q : Installment) (p : q.fraud) : relief q = false := by simp [relief,p]
def applyAtClose (bonds : Bool) (cashOrInsured govBond : Bool) (cessation : Date) (applied : Nat) :=
 if cashOrInsured || (govBond && bonds) then some (cessation,applied) else none
def dieselLimit (monthly : Nat) (satisfied : Bool) :=
 if satisfied then min (monthly*3) 100000000 else monthly*3
theorem million_conditional (monthly : Nat) :
 dieselLimit monthly true ≤ 100000000 ∧ dieselLimit monthly false = monthly*3 := by simp [dieselLimit]; omega
def simultaneous_11531 : Article "CA:11531" :=
  ⟨Merchants.cumulative.rule⟩
def simultaneous_30351 : Article "CA:30351" :=
  ⟨simultaneous_11531.rule⟩
def simultaneous_32385 : Article "CA:32385" :=
  ⟨simultaneous_11531.rule⟩
def simultaneous_38572 : Article "CA:38572" :=
  ⟨simultaneous_11531.rule⟩
def simultaneous_43445 : Article "CA:43445" :=
  ⟨simultaneous_11531.rule⟩
def simultaneous_46461 : Article "CA:46461" :=
  ⟨simultaneous_11531.rule⟩
def simultaneous_7982 : Article "CA:7982" :=
  ⟨simultaneous_11531.rule⟩
def simultaneous_9031 : Article "CA:9031" :=
  ⟨simultaneous_11531.rule⟩
def paymentPlan_38504 : Article "CA:38504" :=
  ⟨onFacts (arrangement 38446 true)⟩
def paymentPlan_40167 : Article "CA:40167" :=
  ⟨onFacts (arrangement 40096 false)⟩
def paymentPlan_41127_6 : Article "CA:41127.6" :=
  ⟨onFacts (arrangement 41090 true)⟩
def paymentPlan_45609 : Article "CA:45609" :=
  ⟨onFacts (arrangement 45306 true)⟩
def paymentPlan_46464 : Article "CA:46464" :=
  ⟨onFacts (arrangement 46356 true)⟩
def paymentPlan_50138_6 : Article "CA:50138.6" :=
  ⟨onFacts (arrangement 50119 true)⟩
def paymentPlan_55209 : Article "CA:55209" :=
  ⟨onFacts (arrangement 55086 true)⟩
def statement_30354_5 : Article "CA:30354.5" :=
  ⟨onFacts (fun q : Bool × Date × Nat × Nat × Nat =>
    let (planInForce,d,opening,paid,closing) := q
    if planInForce && d.stamp ≥ 20010101 then some (opening,paid,closing) else none)⟩
def statement_32389_5 : Article "CA:32389.5" :=
  ⟨onFacts (fun q : Bool × Date × Nat × Nat × Nat =>
    let (planInForce,d,opening,paid,closing) := q
    if planInForce && d.stamp ≥ 20000701 then some (opening,paid,closing) else none)⟩
def statement_40167_5 : Article "CA:40167.5" :=
  ⟨statement_30354_5.rule⟩
def recoverCost_11534 : Article "CA:11534" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Nat =>
    let (advisedMailed,continuedFailure,ordinaryCareReasonableBeyondNoWillful,sworn,reasonableCost) := q
    (if advisedMailed.stamp ≥ 20110101 && continuedFailure && !(ordinaryCareReasonableBeyondNoWillful && sworn) then reasonableCost else 0,(0 : Nat)))⟩
def giveBack_38505 : Article "CA:38505" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (levied,jeopardy,unlawful,planCompliant,agreementAllows,helpsCollection,bestForBoth) := q
    levied && !jeopardy && (unlawful || (planCompliant && !agreementAllows) || helpsCollection || bestForBoth))⟩
def deemed_38565 : Article "CA:38565" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Nat =>
    let (cashOrInsured,governmentBond,stopped,amount) := q
    applyAtClose true cashOrInsured governmentBond stopped amount)⟩
def deemed_60406 : Article "CA:60406" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Nat =>
    let (cashOrInsured,governmentBond,stopped,amount) := q
    applyAtClose false cashOrInsured governmentBond stopped amount)⟩
def deemed_8956 : Article "CA:8956" :=
  ⟨deemed_38565.rule⟩
def timberAssurance_38501 : Article "CA:38501" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (necessary,monthly,average,proceeds,debt) := q
    (if necessary then min (average*(if monthly then 3 else 2)) 1000000 else 0,proceeds-debt))⟩
def dieselLimit_60401 : Article "CA:60401" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
    let (necessary,provedSufficientWithLien,average,threeCompliantYears) := q
    (if necessary then dieselLimit average provedSufficientWithLien else 0,threeCompliantYears))⟩
def vendor_8951 : Article "CA:8951" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (needed,cashBondInsured,proceeds,debt) := q
    (needed,cashBondInsured,proceeds-debt))⟩
def oilNotice_46401 : Article "CA:46401" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat × Option Nat × Nat × Nat =>
    let (necessary,reasonable,byMail,properAddress,notice,sale,quotedBearer,price,debt) := q
    (necessary && reasonable, (!byMail || properAddress) && notice + (if byMail then 40 else 30) ≤ sale,quotedBearer.any (fun p => p ≤ price),price-debt))⟩
def record_38571 : Article "CA:38571" :=
  ⟨Merchants.controllerRecords.rule⟩
def collection_38575 : Article "CA:38575" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (outside,approval,debt) := q
    (outside,outside && approval,debt,"Compensation may not be added"))⟩
def partnership_38576 : Article "CA:38576" :=
  ⟨Merchants.businessAssets.rule⟩
structure RealWindow where
 inForce : Option Duration
 deriving ToJson,Repr,DecidableEq
def expiryDate (x : EntryDates) : Except String RealWindow := do
 return ⟨← spanLien x⟩
def demoResale (amount : Nat) : Invoice := ⟨amount,30000,260000⟩
end TaxLaw.ExciseSecurity
