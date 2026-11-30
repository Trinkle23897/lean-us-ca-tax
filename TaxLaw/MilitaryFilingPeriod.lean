import TaxLaw.ServiceAndRemainingDays
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (AbroadService)
deriving instance Repr, ToJson, FromJson for AbroadService

def suspensionRule (t : CombatAct) (label : String) : Norm DeadlineEffect :=
 let span := reliefInterval t
 clause (Returns.coveredCombat (operation t)) (governmentException t ∨ agencyUnknown t)
     (.range label span.1 span.2)

def duringService (q : CombatAct) : DeadlineRows :=
   let x := operation q
   let s := q.service
   let subject := x.combatSupportContingencyOrDesertShield
   let applied := suspends q
   let jeopardy := governmentException q
   let shield := match s.deployment with | .desertShield .. => true | _ => false
   let hospital := (hospitalDays s).isSome
   let mailed := q.requiredNoticePreparedAndSigned.filter Date.valid
   [[suspensionRule q "Disregard for tax including interest, penalties and additions"],
    [issueDate (applied && timeActs.contains q.act) "Last day for selected act with remaining time" (postponedAct q)]] ++
   timeActs.map (fun a => [deadlineRule (q.act==a && applied) false "Disregard period in testing timeliness."]) ++
   [[deadlineRule (applied && q.act == .creditOrRefundAmount) false "Disregard period for credit or refund amount."],
    [deadlineRule (applied && q.act == .certify7345) false "Apply relief to certification of seriously delinquent tax debt."],
    [deadlineRule (subject && x.overpaymentInterestAmount) false "Leave the amount of interest on an overpayment outside (a)."],
    [deadlineRule (applied && q.act == .fileTaxReturn && q.timelyReturnAfterRelief) false
        "Disapply §6611(b)(3) and (e) for this timely return."],
    [deadlineRule (subject && s.spouse) (x.moreThanTwoYearsAfterCombatEnd && !s.vietnam)
        "Covered spouse receives benefits subject to the domestic hospitalization rule."],
    [issueDate (subject && (missingEnds s).isSome) "Include §6013(f)(3) missing status through" (missingEnds s)],
    [deadlineRule (subject && jeopardy) false
        "Permit authorized jeopardy action or collection. Exclude interest, penalties and additions for disregarded period.",
     issueDate (subject && jeopardy && q.mailNotAcceptedOnSigningDueToCombatByPostalOrder && mailed.isSome)
       "Demand or notice deemed given on signature" mailed],
    [deadlineRule (subject && q.govAssessmentCollectionOrConnectedAction) q.previouslyAscertainedEntitlement
       "Government may assess, collect or take connected action before entitlement is ascertained."],
    [deadlineRule (hospital && x.collectionStatute6502) false
       "Do not extend §6502 for additional qualified hospitalization and the ensuing 180 days."],
    [deadlineRule (subject && shield) false "Provide the same relief for Desert Shield and spouse."],
    [deadlineRule (shield && s.forcesOrSupport) false "US Armed Forces or supporting service."],
    [deadlineRule (subject && shield) false "Presidential Persian Gulf area requirement met."],
    [deadlineRule (subject && shield) false "Service from August 2, 1990 through first covered designation."],
    [deadlineRule (hospital && subject) false "Test continuous hospitalization for injury received in covered service."],
    [deadlineRule (hospital && subject && !s.insideUS) false "Hospitalization outside the US qualifies."],
    [deadlineRule (hospital && subject && s.insideUS) s.spouse "Up to five years of US hospitalization qualifies."],
    [deadlineRule (hospital && s.spouse && s.insideUS) false "Exclude the US hospitalization period for the spouse."]]

inductive OverseasAction where
 | returnOrPayment (withheldAtSource : Bool)
 | stepUnder (sectionNumber : Nat)
 deriving Repr, ToJson, FromJson

def overseasCovered : OverseasAction → Bool
 | .returnOrPayment withheld => !withheld
 | .stepUnder n => [19041,19045,19306,19324,19331].contains n

inductive ServiceTime where
 | combatPeriod (caseFile : CombatAct)
 | stateAdoptsCombat (caseFile : CombatAct) (actDate : Date)
 | stateAbroad (serviceForcesAuxiliaryOrMerchantMarine beyond50AndDC subjectIsSpouse : Bool)
               (action : OverseasAction) (dateBack : Option Date)
 deriving Repr, ToJson, FromJson

def militaryTime : ServiceTime → Plan DeadlineEffect
 | .combatPeriod x => ⟨"US:7508",duringService x⟩
 | .stateAdoptsCombat q date =>
    let active := date.valid && date.stamp≥19900802
    let span := reliefInterval q
    ⟨"18571",[
      [clause (active ∧ suspends q) False (.range "Apply §7508" span.1 span.2),
       issueDate (active && suspends q && timeActs.contains q.act) "California postponed day" (postponedAct q)],
      [deadlineRule active false "For §7508(e)(1) substitute state jeopardy assessments and liens."],
      [deadlineRule active false "Operative for §18570 steps from August 2, 1990 regardless of tax year."]]⟩
 | .stateAbroad serves abroad spouse kind back =>
    let q : AbroadService := ⟨serves,abroad,true,overseasCovered kind,false,back⟩
    let last := (back.filter Date.valid).map (California.Statute.plusDays 180)
    ⟨"18570",[
       [deadlineRule (Returns.coveredService q) false "Extension automatic, free of interest and penalties.",
        issueDate (Returns.coveredService q) "Extended through 180 days after return to US" last],
       [deadlineRule true false "US means fifty states and District of Columbia."],
       [deadlineRule (Returns.coveredService q && spouse) false "Also covers the spouse."]]⟩

theorem overseas_excludes_withholding (arms abroad spouse : Bool) (back : Option Date) :
   claimAt (decidePlan (militaryTime (.stateAbroad arms abroad spouse (.returnOrPayment true) back))) 0 0 =
     some .unmet := by
   cases arms <;> cases abroad <;> rfl

theorem emergency_assessment_still_allowed (c : CombatAct) (jeopardy : c.action6851Ch70or71OrRelated) :
   suspends c = false := by simp [suspends,governmentException,jeopardy]

abbrev ServiceTimeOutcome := Judgments DeadlineEffect
abbrev serviceClockRule := readPlan militaryTime

theorem serviceClock_cases (k : String) (x : ServiceTime) (v : ServiceTimeOutcome) :
    resolve (serviceClockRule k) x=some v ↔ permits (serviceClockRule k) x v :=
  prescribed_effect (serviceClockRule k) x v
end TaxLaw.CodeConstructionLaw
