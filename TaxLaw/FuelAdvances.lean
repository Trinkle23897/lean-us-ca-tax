import TaxLaw.ExciseAbatement
namespace TaxLaw.ElectronicExcise
open SourceReading Procedure Merchants Lean
def advanceNeeded (return7651 writtenAndContinuing : Bool) (average : Nat) :=
 return7651 && writtenAndContinuing && average≥90000000
def minimum (current previous : Nat) := (min current previous*95+99)/100
theorem sufficient_either (paid current previous : Nat) :
 paid≥minimum current previous ↔ paid*100≥current*95 ∨ paid*100≥previous*95 := by
 unfold minimum; omega
def creditBalance (paid tax : Nat) := (min paid tax,paid-tax)
theorem installments_preserve (paid tax : Nat) :
 (creditBalance paid tax).1+(creditBalance paid tax).2=paid := by unfold creditBalance; omega
def aggravatedAdvance (negligent : Bool) (other : Nat) :=
 negligent && ![7655,7660,7662,7672,7673,7726].contains other
def missed95 (monthly : Nat) (aggravated : Bool) :=
 (monthly*95*(if aggravated then 10 else 6)+5000)/10000
structure Advance where
 supplierAndNotice : Bool
 monthlyEstimate : Nat
 current : Nat
 previousReported : Nat
 paidAdvance : Nat
 timely : Bool
 beforeLastDay : Bool
 timelyFinalReturnPayment : Bool
 wrongMethodCents : Nat
 negligent : Bool
 concurrentSection : Nat
 deficiencyBasis : Nat
 deriving Repr,ToJson,FromJson
structure Prepaid where
 required : Bool
 sufficientMinimumCents : Nat
 satisfied : Bool
 creditUsed : Nat
 carried : Nat
 ordinaryPrepayPenalty : Nat
 negligenceDetermination : Nat
 deriving Repr,ToJson,DecidableEq
def advance (q : Advance) : Except String Prepaid := do
 let active := advanceNeeded true q.supplierAndNotice q.monthlyEstimate
 let high := active && aggravatedAdvance q.negligent q.concurrentSection
 let miss := active && !q.beforeLastDay && q.timelyFinalReturnPayment
 if q.wrongMethodCents > q.paidAdvance || (q.timely && !q.beforeLastDay) ||
    (active && !q.beforeLastDay && !q.timelyFinalReturnPayment) ||
    (high && (q.wrongMethodCents>0 || (miss && q.deficiencyBasis>0))) then
   throw "Confirm payment timing and any overlapping negligence, return or deficiency penalties."
 let minDue := if active then minimum q.current q.previousReported else 0
 let late := if active && !q.timely && q.beforeLastDay then nearest q.paidAdvance 6 else 0
 let ordinary := if !active then 0 else if miss then (if high then 0 else missed95 q.current false)
                   else onAdvance q.paidAdvance late q.wrongMethodCents
 let negligence := if !high then 0 else if miss then missed95 q.current true else nearest q.deficiencyBasis 10
 let (used,rest) := creditBalance q.paidAdvance q.current
 return ⟨active,minDue,!active || (q.timely && q.paidAdvance≥minDue),used,rest,ordinary,negligence⟩
def motorReturn : Article "CA:7659" :=
  ⟨onFacts (fun supplier7651 : Bool => supplier7651)⟩
def motorMinimum : Article "CA:7659.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (supplier,notice,estimate,current,previous) := q
    if advanceNeeded supplier notice estimate then some (minimum current previous) else none)⟩
def motorDate : Article "CA:7659.2" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (eft,lastDay) := q
    if eft then none else some (California.Statute.plusDays 15 lastDay))⟩
def motorCredit : Article "CA:7659.3" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (paid,forMonth) := q
    creditBalance paid forMonth)⟩
def motorEstimate : Article "CA:7659.4" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (otherInformation,returnsAvailable) := q
    otherInformation || returnsAvailable)⟩
def beforeReturn : Article "CA:7659.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (late,beforeEnd,paid) := q
    if late && beforeEnd then nearest paid 6 else 0)⟩
def missedPayment : Article "CA:7659.6" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (missing,timelyFinal,monthly) := q
    if missing && timelyFinal then missed95 monthly false else 0)⟩
def insteadOfSix : Article "CA:7659.7" :=
  ⟨onFacts advance⟩
def notification : Article "CA:7659.8" :=
  ⟨onFacts (fun personalOrProperMail : Bool => personalOrProperMail)⟩
def supplier (timely high : Bool) : Advance :=
 ⟨true,90000000,120000000,90000000,if timely then 85500000 else 0,
   timely,timely,true,0,high,0,0⟩
structure Reliance where
 ruling : Written
 ownRequest : Bool
 actualExciseAbatement : Option Nat
 deriving ToJson,FromJson,Repr
structure Alternatives where
 exciseMaximum : Nat
 exciseOwed : Option Nat
 propertyOwedWithItsOwnRuling : Nat
 deriving ToJson,Repr,DecidableEq
def alternatives (q : Reliance) : Except String Alternatives :=
 let eligible := requestRelief q.ownRequest q.ruling
 let limit := ((eligible.map (fun p => p.1+p.2))).getD 0
 let b := q.ruling.toRequest
 let gross := b.relatedCharges+b.lateTax+b.unrelatedCharges
 if !q.ruling.transaction.valid2025 || q.actualExciseAbatement.any (· >limit) ||
   !(q.ruling.rescissionSent.toList++q.ruling.invalidatingLawEffective.toList).all (·.valid)
 then .error "Verify request and dates. An actual abatement cannot exceed the eligible amount."
 else .ok ⟨limit,if eligible.isNone then some gross else q.actualExciseAbatement.map (gross-·),
   (SpecialAssets.relief b).owed⟩
def compareWriting (own : Bool) (allowed : Option Nat) : Reliance :=
 ⟨⟨SpecialAssets.oralOrWritten true,true,true,⟨2025,5,5⟩,none,none⟩,own,allowed⟩
end TaxLaw.ElectronicExcise
