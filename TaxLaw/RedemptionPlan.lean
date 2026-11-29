import TaxLaw.RedemptionCost
import TaxLaw.SupplementScope
namespace TaxLaw.OwnerRedemption
open SourceReading Procedure Merchants Lean
def dayBefore (d : Date) : Date :=
 if d.day=1 then previousEnd d else {d with day:=d.day-1}
def lastWorkingDay (closed : List Date) (d : Date) : Nat → Option Date
 | 0 => none
 | n+1 =>
    let yesterday := dayBefore d
    if Secured.openDay closed yesterday then some yesterday
    else lastWorkingDay closed yesterday n
def lastFive (atPower : Date) (closed : List Date) :=
 (lastWorkingDay closed atPower 32).map (Secured.Moment.mk · 1020)
def canElect (whenPaid limit : Moment) (failed : Option Date) (wouldSellSameYear : Bool) :=
 whenPaid.value<limit.value && !failed.any (fun d =>
    wouldSellSameYear || Supp.fiscal whenPaid.day≤Supp.fiscal d)
theorem before_five (limit : Moment) (failed : Option Date) (bar : Bool) :
 canElect limit limit failed bar = false := by simp [canElect]
def landfill (asOf : Date) (laCounty timelyThroughJan7 : Bool) (distanceFeet : Nat) :=
 asOf.stamp≥20251001 && asOf.stamp<20300410 && laCounty && timelyThroughJan7 && distanceFeet≤26400
theorem not_in_other_counties (d : Date) (b : Bool) (feet : Nat) :
 landfill d false b feet = false := by simp [landfill]
def firstCurrent (electionOnOrAfter beforeLast withPaymentIncludingCosts : Bool) :=
 if electionOnOrAfter then withPaymentIncludingCosts else beforeLast
def supplement (afterApril10 paidThroughJune30 : Bool) :=
 afterApril10 && paidThroughJune30
def target (amount followingFY : Nat) := (amount*(min followingFY 4+1)+4)/5
def partDue (original paid step : Nat) := target original step - paid
theorem cumulative_required (original paid step add : Nat) :
 partDue original paid step ≤ add ↔ target original step ≤ paid+add := by
 unfold partDue
 omega
theorem final_target (original : Nat) : target original 4 = original := by
 simp [target]
 omega
def interestPerThousand (d : Date) : Nat :=
 if d.stamp<19740615 then 5 else if d.stamp<19820615 then 10 else 15
def interestMilliCents (original paid n : Nat) (d : Date) :=
 (original-paid)*n*interestPerThousand d
structure Stage where
 defaultDay : Date
 originalAmount : Nat
 appliedPrincipal : Nat
 step : Nat
 precedingPaid : Date
 asOf : Date
 missedRequiredPaymentAfterSavings : Bool
 inLosAngelesCounty : Bool
 feetFromChiquitaCenter : Nat
 timelyThroughJan7 : Bool
 verifiedBalanceDatesAndNoOtherRelief : Bool
 deriving Repr,ToJson,FromJson
structure StageResult where
 allocatedPrincipalStillNeeded : Nat
 interestThroughPayment : Nat
 dueBeforeCurrentRoll : Nat
 protectedPlan : Bool
 defaultAllows3691 : Bool
 deriving Repr,ToJson,DecidableEq
def planStage (p : Stage) : Except String StageResult := do
 if !p.verifiedBalanceDatesAndNoOtherRelief || !p.defaultDay.valid || !p.precedingPaid.valid ||
     !p.asOf.valid || p.asOf.year<2025 || p.asOf.stamp>20300410 || p.step=0 || p.step>4 ||
     p.defaultDay.stamp>p.precedingPaid.stamp || p.precedingPaid.stamp>p.asOf.stamp ||
     p.originalAmount<p.appliedPrincipal then
     throw "Verify fiscal-year step, due dates, principal without interest, and other relief."
 let n := monthIndex p.asOf - monthIndex p.precedingPaid
 let principal := partDue p.originalAmount p.appliedPrincipal p.step
 let millis := interestMilliCents p.originalAmount p.appliedPrincipal n p.defaultDay
 if millis%1000 != 0 then throw "Fractional cents require a county convention."
 let special := landfill p.asOf p.inLosAngelesCounty p.timelyThroughJan7 p.feetFromChiquitaCenter
 return ⟨principal,millis/1000,principal+millis/1000,special,
         p.missedRequiredPaymentAfterSavings && !special⟩
def reinstate (secondOrLater noFaultShown fullDueAndInterest : Bool)
 (physical beforePower june30 : Moment) :=
 secondOrLater && noFaultShown && fullDueAndInterest &&
    physical.value<min beforePower.value june30.value
theorem reinstatement_before_power (b c d : Bool) (a p j : Moment)
 (h : reinstate b c d a p j = true) : a.value<p.value := by
 simp [reinstate] at h
 omega
def taxesCovered : Article "CA:4186" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (chargedOnRoll,bonded8830Covenant,mello533561bCovenant) := q
    chargedOnRoll && !(bonded8830Covenant || mello533561bCovenant))⟩
def backTax : Article "CA:4187" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (installmentsRequired,currentAndCharges) := q
    installmentsRequired-currentAndCharges)⟩
def redemptionBalance : Article "CA:4216" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (atElection,priorPrincipal) := q
    atElection-priorPrincipal)⟩
def electBy : Article "CA:4217" :=
  ⟨onFacts (fun q : Moment × Moment × Option Date × Bool × Date × Bool × Bool × Nat =>
    let (paid,deadline,priorFailed,sameYear,date,la,timely,feet) := q
    (canElect paid deadline priorFailed sameYear,landfill date la timely feet))⟩
/-- No power of sale and no termination, without barring either bond foreclosure. -/
def planProtection : Article "CA:4218" :=
  ⟨onFacts (fun ongoing : Bool => (ongoing,ongoing,false,false))⟩
def firstFifth : Article "CA:4219" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool × Bool =>
    let (due,paid,electionLate,beforeDelinquency,withFullCurrent) := q
    paid≥target due 0 && firstCurrent electionLate beforeDelinquency withFullCurrent)⟩
def laterCurrent : Article "CA:4220" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (allOrdinaryTimely,otherSuppTimely,oneLate,afterApr10,byJun30) := q
    allOrdinaryTimely && otherSuppTimely && (!oneLate || supplement afterApr10 byJun30))⟩
def required : Article "CA:4221" :=
  ⟨onFacts planStage⟩
def mayRestore : Article "CA:4222" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Moment × Moment × Moment =>
    let (later,noFault,full,phys,power,june30) := q
    reinstate later noFault full phys power june30)⟩
def planPayment : Article "CA:4223" :=
  ⟨CivicProperty.institution "Installment payments alone do not redeem in whole or in part."⟩
def requiredRecord : Article "CA:4225" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (originalBuiltUp,interestAndPrincipalAndCredits,paidAtRedemption) := q
    originalBuiltUp && interestAndPrincipalAndCredits && paidAtRedemption)⟩
def usual : Article "CA:4226" :=
  ⟨onFacts (fun specialPlanProvision : Bool => !specialPlanProvision)⟩
end TaxLaw.OwnerRedemption
