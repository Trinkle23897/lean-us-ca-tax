import TaxLaw.ReviewFederalBasics
import TaxLaw.AgencyAuditAndAwards

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open California.Statute (plusDays)
open BusinessCreditsLaw (PublicAward DisclosureAct disclosureAwards incomeDisputeAward)

inductive ReportRecipient where
  | irs | treasurySecretary | inspectorGeneralTax | comptrollerGeneral | justiceDepartment
  | congress | supervisor | employeeAuthorizedToAddressMisconduct | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive EmployeeConduct where
  | informationOrInvestigation (recipient : ReportRecipient)
      (taxUnderpaymentOrReasonableBeliefOfRevenueViolationOrTaxFraud : Bool)
  | assistingIRSProceeding (allegedTaxUnderpaymentRevenueViolationOrTaxFraud : Bool)
  | other
  deriving Repr, ToJson, FromJson

def conduct7623 : EmployeeConduct → DisclosureAct
  | .informationOrInvestigation recipient matter =>
    if matter && recipient != .other then .records else .none
  | .assistingIRSProceeding matter => if matter then .testimony else .none
  | .other => .none

structure ReprisalFacts where
  claim : PublicAward
  today : Date
  employeeActLawful : Bool
  conduct : EmployeeConduct
  adverseEmploymentActionByEmployerOrCoveredActor : Bool
  inferredKnowledgeOrSuspicion : Bool
  inferredContribution : Bool
  clearConvincingSameActionAtScreen : Bool
  contributionProvedByPreponderance : Option Bool
  clearConvincingSameActionAtMerits : Option Bool
  dolReceived : Date
  findingsNotified : Option Date
  hearingConcluded : Option Date
  districtFiled : Option Date
  deriving Repr, ToJson, FromJson

def coveredAct (x : ReprisalFacts) :=
  x.employeeActLawful && conduct7623 x.conduct != .none &&
    x.adverseEmploymentActionByEmployerOrCoveredActor

def primaFacie (x : ReprisalFacts) :=
  coveredAct x && x.inferredKnowledgeOrSuspicion && x.inferredContribution

def investigate (x : ReprisalFacts) := primaFacie x && !x.clearConvincingSameActionAtScreen

def merits (x : ReprisalFacts) : Option Bool :=
  if !coveredAct x || x.contributionProvedByPreponderance == some false ||
      x.clearConvincingSameActionAtMerits == some true then some false
  else if x.contributionProvedByPreponderance == some true &&
      x.clearConvincingSameActionAtMerits == some false then some true
  else none

def proceduralDates (x : ReprisalFacts) : Option (Date × Date) := do
  let act ← x.claim.reprisalDate
  let filed ← x.claim.laborComplaint
  guard (act.valid && filed.valid && x.dolReceived.valid && x.today.valid &&
    act.stamp ≤ filed.stamp && filed.stamp ≤ x.dolReceived.stamp && x.dolReceived.stamp ≤ x.today.stamp &&
    [x.findingsNotified,x.hearingConcluded,x.claim.finalLaborDecision,x.districtFiled].all
      (fun e => e.all (fun d => d.valid && filed.stamp ≤ d.stamp && d.stamp ≤ x.today.stamp)))
  return (act,filed)

def deNovoAvailable (x : ReprisalFacts) (filed : Date) :=
  let limit := plusDays 180 filed
  let asOf := x.districtFiled.getD x.today
  limit.stamp < asOf.stamp && !x.claim.delayBadFaith &&
    x.claim.finalLaborDecision.all (fun d => limit.stamp < d.stamp)

def hearingTerms (x : ReprisalFacts) : Findings :=
  [give (.duty "Notify the person named and the employer of filing, allegations, evidence and procedural opportunities"),
   whenTrue (!primaFacie x) (.duty "Dismiss absent prima facie contribution by §7623(d)(1) conduct"),
   whenTrue (!investigate x) (.barred "Conduct investigation under §42121(b)(2)(A)"),
   whenTrue (investigate x) (.duty "Investigate and notify findings within 60 days of receipt"),
   whenTrue (investigate x) (.date (plusDays 60 x.dolReceived))] ++
  x.findingsNotified.toList.flatMap (fun d =>
    [give (.right "Object and request a hearing within 30 days. Objections do not stay reinstatement"),
     give (.date (plusDays 30 d))]) ++
  x.hearingConcluded.toList.flatMap (fun d =>
    [give (.duty "Issue final order within 120 days of hearing conclusion unless settled"),
     give (.date (plusDays 120 d))])

def reprisalTerms (x : ReprisalFacts) : Findings :=
  withFact "Adverse action, complaint, receipt and later proceeding dates" (proceduralDates x) fun (act,filed) =>
    let last := plusDays 180 act
    let timely := filed.stamp ≤ last.stamp
    let court := timely && deNovoAvailable x filed
    [give (.date last),test "Labor complaint within §7623(d)(2)(B)(iv) 180 days" timely,
     whenTrue court (.right "District court de novo action without amount minimum and with jury right"),
     whenTrue (court && x.districtFiled.isSome) (.duty "File a copy with Labor within seven days"),
     give (.reference "49 USC 42121(b) with §7623(d)(1) conduct and violation substituted")] ++
    (if timely then hearingTerms x else []) ++
    if timely && (if x.districtFiled.isSome then court else investigate x) then
      withFact "Contribution by preponderance and employer's clear-and-convincing same-action defense"
        (merits x) fun success =>
        let result := disclosureAwards {x.claim with
          protectedAct := conduct7623 x.conduct, prevailed := success}
        [test "Relief on merits under substituted burdens" success,
         whenTrue result.reinstate (.right "Reinstatement with seniority"),
         give (.units "Double back pay, lost benefits, interest and special damages, dollars" result.remedyDollars)]
    else []

def retaliationExample : ReprisalFacts :=
  ⟨incomeDisputeAward,⟨2025,12,30⟩,true,.assistingIRSProceeding true,
    true,true,true,false,some true,some false,⟨2025,6,30⟩,none,none,some ⟨2025,12,29⟩⟩

def retaliation : Rule :=
  follow "Employee's conduct, reprisal, Labor complaint, hearing and evidence at screening and merits"
    reprisalTerms retaliationExample

theorem rebuttal_blocks_investigation_or_relief :
    investigate retaliationExample ∧
    investigate {retaliationExample with clearConvincingSameActionAtScreen := true} = false ∧
    merits {retaliationExample with clearConvincingSameActionAtMerits := some true} = some false ∧
    merits {retaliationExample with clearConvincingSameActionAtMerits := none} = none := by decide +kernel

theorem delay_and_protected_conduct :
    deNovoAvailable retaliationExample ⟨2025,6,30⟩ ∧
    deNovoAvailable {retaliationExample with districtFiled := some ⟨2025,12,27⟩} ⟨2025,6,30⟩ = false ∧
    conduct7623 (.informationOrInvestigation .supervisor true) = .records ∧
    conduct7623 (.informationOrInvestigation .other true) = .none := by decide +kernel

end TaxLaw.ReviewFederal
