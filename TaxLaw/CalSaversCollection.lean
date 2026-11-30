import TaxLaw.NonTaxDebtCollection
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
structure RetirementEmployer where
  programOfferedUnderRetirementTrustAct : Bool
  engagedInCaliforniaEnterprise : Bool
  governmentalEmployer : Bool
  californiaEmployeesForMandate : Nat
  hasNonOwnerEmployee : Bool
  canEstablishOrParticipateInPayrollDeposit : Bool
  homeSupportProviderEmployer : Bool
  positiveDetermination100046 : Bool
  offersPlan100032g : Bool
  deriving Repr, ToJson, FromJson
def programEmployer (day : Date) (e : RetirementEmployer) :=
  let count := if day.year < 2023 then 5 else 1
  let standard := e.engagedInCaliforniaEnterprise && !e.governmentalEmployer &&
    e.californiaEmployeesForMandate ≥ count && e.hasNonOwnerEmployee && e.canEstablishOrParticipateInPayrollDeposit
  let covered := if e.homeSupportProviderEmployer then e.positiveDetermination100046 else standard
  day.valid && covered && !e.offersPlan100032g
structure RetirementReferral where
  employer : RetirementEmployer
  violationDay : Date
  assignedComplianceDate : Date
  failedTitle21Duties : Bool
  boardInformedFTB : Option Date
  boardPenaltyCents : Option Nat
  eligibleEmployeesPenalized : Nat
  initialPenaltyAssessed : Bool
  continuedOrAnnualAssessments : Nat
  referralFloorCents : Nat
  otherGuidelinesSatisfied : Bool
  boardReferred : Bool
  firstNotice : Option Date
  appeal : Option Date
  determination : Option (Date × Bool)
  writtenNoticeOfReferredAmount : Bool
  deriving Repr, ToJson, FromJson
def validRetirementFailure (x : RetirementReferral) :=
  let e := x.employer
  e.programOfferedUnderRetirementTrustAct && programEmployer x.violationDay e &&
    x.assignedComplianceDate.valid && x.assignedComplianceDate.stamp ≤ x.violationDay.stamp && x.failedTitle21Duties
def illustrativePenalty (x : RetirementReferral) :=
  ((if x.initialPenaltyAssessed then 25000 else 0) + 50000*x.continuedOrAnnualAssessments)*x.eligibleEmployeesPenalized
def eligibleRetirementReferral (x : RetirementReferral) :=
  validRetirementFailure x && x.otherGuidelinesSatisfied &&
    x.boardPenaltyCents.any (fun n => n > 0 && n ≥ x.referralFloorCents)
def needsRetirementNotice (x : RetirementReferral) :=
  x.employer.programOfferedUnderRetirementTrustAct && programEmployer x.violationDay x.employer &&
    x.boardInformedFTB.any (fun d => d.valid && d.stamp ≥ x.violationDay.stamp)
def retirementAppealFacts (x : RetirementReferral) : Option DueProcess.Appeal := do
  let n ← x.firstNotice
  guard (n.valid && needsRetirementNotice x && x.boardInformedFTB.any (fun b => b.stamp ≤ n.stamp))
  guard (x.appeal.all (fun d => d.valid && n.stamp ≤ d.stamp))
  guard (x.determination.all (fun p => p.1.valid && x.appeal.any (fun a => a.stamp ≤ p.1.stamp)))
  return ⟨n,x.appeal,(x.determination.filter (·.2)).map (·.1)⟩
def employerAppealsTimely (x : RetirementReferral) :=
  (retirementAppealFacts x).any DueProcess.timely
def employerSecondNotice (x : RetirementReferral) :=
  (retirementAppealFacts x).bind DueProcess.secondNotice
def calSaversRows (src : String) (q : RetirementReferral) : Plan Effect :=
  let program := q.employer.programOfferedUnderRetirementTrustAct
  let allowed := eligibleRetirementReferral q
  let referred := allowed && q.boardReferred
  let first := retirementAppealFacts q
  let appealed := employerAppealsTimely q
  let overturned := appealed && q.determination.any (fun pair => !pair.2)
  let due := referred && q.writtenNoticeOfReferredAmount && !overturned
  let dollars := q.boardPenaltyCents.getD 0
  let second := employerSecondNotice q
  let warning := [clause (q.firstNotice.isSome && first.isNone) False
    (Effect.review "Verify violation, board notification, first notice, appeal and determination dates.")]
  let follow := fun (isAppeal : Bool) =>
    let needed := second.isSome && appealed == isAppeal
    directRow needed "FTB must issue the second penalty notice no later than this day." ++
    [clause needed False (.deadline (second.getD q.violationDay))]
  let rows := match src with
    | "19285" =>
      [directRow program "Apply the Government Code Title 21 definitions in this article.",
       directRow program "CalSavers Retirement Savings Program under the trust act.",
       directRow (programEmployer q.violationDay q.employer) "Eligible employer under section 100000(d)."]
    | "19286" =>
      [directRow allowed "CalSavers Board may refer its Title 21 penalty to FTB under the referral guidelines." ++
        [clause (allowed && illustrativePenalty q != dollars) False (.review "Reconcile authorized penalty stages, eligible employees and the board's assessed amount.")],
       directRow true "FTB must establish referral criteria including a minimum dollar amount." ++
        [clause True False (.cents q.referralFloorCents)],
       directRow due "Final and payable to the state. FTB may use delinquent personal income tax collection. Offsetting Part 10, 10.2 or 11 overpayments is prohibited." ++
        [clause due False (.cents dollars)],referredAgencyPowers referred,preserveTaxMission,separateFromIncome referred]
    | "19287" =>
      [directRow (needsRetirementNotice q) "FTB must issue the first penalty notice after learning of the employer's noncompliance from the board." ++ warning,
       follow false,follow true ++ directRow (appealed && second.isNone) "A sustaining determination is required before a second notice follows this appeal."]
    | _ =>
      [directRow first.isSome "Employer may appeal through the 90th day after issuance." ++ warning ++
        [clause first.isSome False (.deadline (DueProcess.days 90 (q.firstNotice.getD q.violationDay)))],
       directRow appealed "FTB shall hear and determine the appeal under Government Code section 100033.",
       directRow (appealed && q.determination.isSome) "Notify the employer and CalSavers Board of the determination in writing."]
  ⟨src,rows⟩
def employerAppealCase : RetirementReferral :=
  ⟨⟨true,true,false,1,true,true,false,false,false⟩,⟨2026,1,1⟩,⟨2025,12,31⟩,true,some ⟨2026,4,15⟩,
    some 25000,1,true,0,10000,true,true,some ⟨2026,5,1⟩,some ⟨2026,7,30⟩,some (⟨2026,8,2⟩,true),true⟩
set_option maxRecDepth 8000 in
theorem cal_savers_ninetieth_day :
    let q := employerAppealCase
    employerAppealsTimely q ∧ !employerAppealsTimely {q with appeal := some ⟨2026,7,31⟩} ∧
    employerAppealsTimely {q with failedTitle21Duties := false} ∧
    employerSecondNotice q = some ⟨2026,10,31⟩ ∧ employerSecondNotice {q with determination := none} = none ∧
    employerSecondNotice {q with determination := some (⟨2026,8,2⟩,false)} = none := by decide +kernel
theorem single_employee_and_plan_exception :
    let q := employerAppealCase
    eligibleRetirementReferral q ∧ !programEmployer ⟨2022,1,1⟩ q.employer ∧
    !eligibleRetirementReferral {q with employer := {q.employer with offersPlan100032g := true}} ∧
    illustrativePenalty {q with continuedOrAnnualAssessments := 1} = 75000 := by decide +kernel
end TaxLaw.StateProcedureLaw
