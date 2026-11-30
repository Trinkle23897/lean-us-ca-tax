import TaxLaw.UnemploymentCoverage

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure Authority3305 where
  approved : Bool
  engagedInCommerce : Bool := false
  federalLand : Bool := false
  nonexemptFederalInstrumentality : Bool := false
  nationalBank : Bool := false
  noDiscrimination : Bool
  refundWithoutCertification : Bool := false
  equalBenefitTerms : Bool
  americanShipOfficeInState : Bool := false
  bareboatOrOwnedUS : Bool := false
  agentForTransportation : Bool := false
  naturalStateForAgent : Bool := false
  disqualifyingFindingAfterNotice : Bool := false
  deriving Repr, ToJson, FromJson

def stateMayRequireUI (x : Authority3305) :=
  x.approved && x.noDiscrimination && x.equalBenefitTerms &&
    ((x.nonexemptFederalInstrumentality && x.refundWithoutCertification) ||
      if x.bareboatOrOwnedUS && x.agentForTransportation then x.naturalStateForAgent else x.americanShipOfficeInState)

def localAuthorityRows (x : Authority3305) : TradeRows :=
  let on := stateMayRequireUI x
  let federalShip := x.bareboatOrOwnedUS && x.agentForTransportation
  let agent := federalShip && on
  [[traceIf x.engagedInCommerce "Interstate commerce does not confer relief"],
   [traceIf (on && x.nonexemptFederalInstrumentality) "May require contributions and compliance"],
   [traceIf x.nationalBank "May require parity of reporting"],[traceIf x.federalLand "State enforcement continues"],
   [traceIf false "Reserved"],[traceIf (on && x.americanShipOfficeInState) "Operating state only"],
   [traceIf agent "Extend to general agent"],[traceIf x.bareboatOrOwnedUS "Federal ship"],
   [traceIf x.agentForTransportation "Agent conducts business"],
   [traceIf agent "Use state applicable to operation on own account"],[traceIf agent "State may require payments"],
   [traceIf agent "Individual contributions including temporary disability"],
   [traceIf agent "Agent contributions and deductions"],[traceIf agent "Separate legal identity"],
   [traceIf x.disqualifyingFindingAfterNotice "Disallow §3302(a) and (b), permit §3310 review"]]

structure FundChallenge where
  qualifyingFinding : Bool
  governorNotice : Date
  properPetition : Option Date := none
  furtherStayThrough : Option Date := none
  courtSetAside : Bool := false
  substantialEvidence : Bool := false
  goodCauseForRemand : Bool := false
  deriving Repr, ToJson, FromJson

def finalAppealDate (x : FundChallenge) := California.Statute.plusDays 60 x.governorNotice

def timelyStatePetition (x : FundChallenge) :=
  x.properPetition.filter (fun d =>
    d.valid && d.stamp≥x.governorNotice.stamp && d.stamp≤(finalAppealDate x).stamp)

def firstStateAction (x : FundChallenge) : Option Date := do
  guard (x.qualifyingFinding && x.governorNotice.valid && !x.courtSetAside)
  match timelyStatePetition x with
  | none => return California.Statute.plusDays 1 (finalAppealDate x)
  | some d =>
    let ordinary := California.Statute.plusDays 30 d
    let some more := x.furtherStayThrough | return ordinary
    guard more.valid
    return if more.stamp<ordinary.stamp then ordinary else California.Statute.plusDays 1 more

def judicialUIRows (x : FundChallenge) : TradeRows :=
  let on := x.qualifyingFinding && x.governorNotice.valid
  let filed := on && (timelyStatePetition x).isSome
  let day := firstStateAction x
  [[dateIf on (finalAppealDate x),traceIf filed "Timely circuit petition"],
   [traceIf (filed && x.substantialEvidence) "Facts conclusive",traceIf (filed && x.goodCauseForRemand) "Remand for evidence"],
   [traceIf filed "Affirm or set aside, subject to Supreme Court review"],
   [dateIf day.isSome (day.getD x.governorNotice)],
   [countIf filed 30,dateIf (filed && x.furtherStayThrough.isSome) (x.furtherStayThrough.getD x.governorNotice)]]

structure ReviewedUIAccount where
  employer : FUTAReturn
  state : CreditState
  program : StateCertification
  authority : Option Authority3305 := none
  challenge : Option FundChallenge := none
  applyToTribalPeriods : Bool := false
  deriving Repr, ToJson, FromJson

structure FundResult where
  compensation : Nat
  coverageUnder3309 : Bool
  stateCertified : Bool
  firstActionWithoutStay : Option Date
  federal : FUTABalance
  deriving Repr, DecidableEq, ToJson

def stateFundReturn (x : ReviewedUIAccount) : Option FundResult := do
  let c := x.program
  let adverse := Payroll.refuse c.status || x.authority.any (·.disqualifyingFindingAfterNotice)
  let first := x.challenge.bind firstStateAction
  guard (x.challenge.all (fun v =>
    adverse && v.qualifyingFinding && v.governorNotice.valid &&
    (v.courtSetAside || first.isSome)))
  let delayed := x.challenge.any (·.courtSetAside) || first.any (fun d => d.stamp>20251031)
  let approved := c.status.approved && (!adverse || delayed)
  let accounts := x.employer.accounts.map fun a =>
    if a.state != x.state then a else {a with experience := {a.experience with generalApproval3304 := approved}}
  guard (!x.applyToTribalPeriods || c.nonprofit.tribe)
  let adjust := fun (p : EmployerPayPeriod) =>
    if x.applyToTribalPeriods && p.services.party==.exemptStateOrTribe && p.sourceState==x.state then
      {p with services := {p.services with tribeInDefault3309d := tribalServiceDefault c.nonprofit}}
    else p
  let workers := x.employer.workers.map fun w => {w with paidInOrder := w.paidInOrder.map adjust}
  let m ← employer940 {x.employer with workers,accounts}
  return ⟨compensationWeek c.claim,Payroll.stateService (nonprofitStatus c.nonprofit),approved,first,m⟩

def stateUIJointRule (key : String) (x : ReviewedUIAccount) : Option (Resolution FundResult) := do
  guard (["US:3304","US:3305","US:3309","US:3310"].contains key)
  let r ← stateFundReturn x
  return .onlyWhen true r r

theorem stateUIJoint_exact (k : String) (q : ReviewedUIAccount) (v : FundResult) :
    resolve (stateUIJointRule k) q = some v ↔ permits (stateUIJointRule k) q v :=
  prescribed_effect _ _ _

def electiveTribe (days : Nat) : NonProfitEmployment := {
  job := .ordinary,exemptOnlyAsGovernmentOrCharity := true,tribe := true,
  uncorrectedTribalNoticeDays := some days,validReimbursementElection := true}

def certifiedState : StateCertification := {
  status := ⟨true,false,false,false,false,false,false⟩,lawSubmitted := ⟨2025,1,31⟩,lawChanged := false,
  uses := {},nonprofit := electiveTribe 90,claim := {
    weekAmount := 640,weeklyWorkPension := 220,nonTaxableRollover := 140,
    baseOrChargeableEmployerPlan := true,newServiceAffectsPension := true,requestFederalWithholding := true}}

def portState : Authority3305 :=
  {approved := true,noDiscrimination := true,equalBenefitTerms := true,americanShipOfficeInState := true}

def stateChallenge : FundChallenge :=
  {qualifyingFinding := true,governorNotice := ⟨2025,9,6⟩,properPetition := some ⟨2025,10,8⟩}

def tribalPayroll (days : Nat) : ReviewedUIAccount :=
  let t := {monthlyUI with
    services := {monthlyUI.services with party := .exemptStateOrTribe},sourceState := .noStateCoverage}
  {employer := {workers := [⟨1,0,[t]⟩],accounts := []}, state := .noStateCoverage,
   program := {certifiedState with nonprofit := electiveTribe days},applyToTribalPeriods := true}

def certificationCase : ReviewedUIAccount := {
  employer := california940 0, state := .california,program := certifiedState,
  authority := some {portState with disqualifyingFindingAfterNotice := true},challenge := some stateChallenge}

theorem tribal_default_reaches_wages :
    (stateFundReturn (tribalPayroll 90)).map (·.federal.dueCents) = some 0 ∧
    (stateFundReturn (tribalPayroll 91)).map (·.federal.dueCents) = some 24000 := by decide +kernel

theorem week_rollover_and_retroactivity :
    let claimant := {certifiedState.claim with
      institutionOrSports := .termsOrSabbatical,workedBeforeAndAssuredAfter := true,stateChoosesOptionalDenial := true}
    compensationWeek claimant = 0 ∧
    compensationWeek {claimant with timelyDeniedOnlyAndNoOfferNextTerm := true} = 560 := by decide +kernel

theorem challenge_stays_certification :
    firstStateAction stateChallenge = some ⟨2025,11,7⟩ ∧
    (stateFundReturn certificationCase).map (·.federal.dueCents) = some 12600 := by decide +kernel

theorem government_election_worker_limit :
    excludedPublicService true (.electionWorker 999) = .governmentPostExcepted ∧
    excludedPublicService true (.electionWorker 1000) = .none := by decide +kernel

inductive FundQuestions where
  | claim (facts : StateCertification)
  | authority (facts : Authority3305)
  | otherEmployer (facts : NonProfitEmployment)
  | review (facts : FundChallenge)
  deriving Repr, ToJson, FromJson

def stateFundsPlan : FundQuestions → Plan TradeEffect
  | .claim x => ⟨"US:3304",programUIRows x⟩
  | .authority x => ⟨"US:3305",localAuthorityRows x⟩
  | .otherEmployer x => ⟨"US:3309",nonprofitUIRows x⟩
  | .review x => ⟨"US:3310",judicialUIRows x⟩

abbrev stateFundsRule := readPlan stateFundsPlan
theorem stateFunds_cases (k : String) (x : FundQuestions) (v : Judgments TradeEffect) :
    resolve (stateFundsRule k) x = some v ↔ permits (stateFundsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
