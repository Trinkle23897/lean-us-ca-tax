import TaxLaw.SoftwareSafeguards
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure AvoidanceIndicators where
  incomeOrFranchiseTaxShelter6662 : Bool := false
  reportable6707A : Bool := false
  satisfies6664d3A : Bool := false
  listed6707A : Bool := false
  grossMisstatement6404g : Bool := false
  subjectTo19774 : Bool := false
  deriving Repr, ToJson, FromJson
def avoidance19777 (s : AvoidanceIndicators) :=
  s.incomeOrFranchiseTaxShelter6662 || (s.reportable6707A && !s.satisfies6664d3A) ||
    s.listed6707A || s.grossMisstatement6404g || s.subjectTo19774
inductive BoardSigner where
  | member | executive | designee | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive InformationCategory where
  | addressOrTelephone | w2OrW4OrDE4 | otherRecords
  deriving Repr, DecidableEq, ToJson, FromJson
structure FranchiseInvestigation where
  administeringPart : Bool
  potentiallyRelevant : Bool
  demandForInformationOrProductionTimeAndPlaceSet : Bool
  financialInstitution : Bool
  observesFinancialPrivacyAct : Bool
  material : InformationCategory
  taxpayerOrKnowledgeableWitness : Bool
  subpoenaDay : Date
  signer : BoardSigner
  ftbPriorContactAboutThisTransaction : Bool
  transaction : AvoidanceIndicators
  softwareDemand : Option SourceDemandFacts
  examinationBegan : Date
  financialStatusOrEconomicRealityMethodForUndeclaredIncome : Bool
  reasonableIndicationOfLikelyUnreportedIncome : Bool
  deriving Repr, ToJson, FromJson
def recordsDemand (q : FranchiseInvestigation) :=
  q.administeringPart && q.potentiallyRelevant && q.demandForInformationOrProductionTimeAndPlaceSet &&
    (!q.financialInstitution || q.observesFinancialPrivacyAct)
def expandedSubpoenaSigners (q : FranchiseInvestigation) :=
  q.subpoenaDay.valid && q.subpoenaDay.stamp ≥ 20110324 && q.ftbPriorContactAboutThisTransaction && avoidance19777 q.transaction
def correctFranchiseSignature (q : FranchiseInvestigation) :=
  q.signer == .member || (expandedSubpoenaSigners q && (q.signer == .executive || q.signer == .designee))
def subpoenaUnderPart (q : FranchiseInvestigation) :=
  q.subpoenaDay.valid && correctFranchiseSignature q && q.softwareDemand.all (fun d =>
    d.subpoena.all (· == q.subpoenaDay) && !sourceBarOn d q.subpoenaDay)
def investigationRows (src : String) (q : FranchiseInvestigation) : Plan Effect :=
  let row := directRow
  let demand := recordsDemand q
  let valid := subpoenaUnderPart q
  let methods := q.examinationBegan.valid && q.examinationBegan.stamp ≥ 19991010 &&
    q.financialStatusOrEconomicRealityMethodForUndeclaredIncome
  ⟨src,[
    row demand "FTB may demand relevant information or records for inspection or copying from any entity. Purposes include returns, assessment and collection including transferee liabilities." ++
      row (q.financialInstitution && !q.observesFinancialPrivacyAct) "Financial institution demands must comply with the Financial Privacy Act.",
    row (demand && q.material == .addressOrTelephone) "Designated persons' addresses and telephone numbers.",
    row (demand && q.material == .w2OrW4OrDE4) "W-2, W-4 or DE-4 information.",
    row (q.administeringPart && q.taxpayerOrKnowledgeableWitness) "FTB may compel attendance, take testimony, require material proof and administer oaths.",
    row valid "FTB may issue and serve a qualifying subpoena or subpoena duces tecum on any person for any purpose." ++
      [clause (!valid) False (.review "Check signature, applicable version and section 19504.5 software restrictions.")],
    row (expandedSubpoenaSigners q) "Signature may be by a member, Executive Officer or designee.",
    row valid "Enforcement by superior court application under Government Code section 11180 et seq.",
    row (methods && !q.reasonableIndicationOfLikelyUnreportedIncome) "The proposed financial status or economic reality examination technique is prohibited.",
    row (q.subpoenaDay.valid && q.subpoenaDay.stamp ≥ 20110324) "Subpoena issued within the amended rule's period."]⟩
def examinationDemandCase : FranchiseInvestigation :=
  ⟨true,true,true,false,false,.otherRecords,true,⟨2025,7,1⟩,.executive,true,{listed6707A := true},
    some sourceDemandExample,⟨2025,1,1⟩,true,false⟩
theorem subpoena_signature_and_software :
    let q := examinationDemandCase
    subpoenaUnderPart q ∧ !subpoenaUnderPart {q with ftbPriorContactAboutThisTransaction := false} ∧
    !subpoenaUnderPart {q with softwareDemand := some {sourceDemandExample with ftbWeighedNeedAboveRisk := false}} ∧
    !recordsDemand {q with financialInstitution := true} := by decide +kernel

structure StateContactCheck where
  byFTBOfficerOrEmployeeToThirdPartyForTax : Bool
  contact : Examination.StateContact
  deriving Repr, ToJson, FromJson
def stateContactOperative (x : StateContactCheck) :=
  x.byFTBOfficerOrEmployeeToThirdPartyForTax && x.contact.event.date.valid && x.contact.event.date.stamp > 20000407
def recordPeriodEnd (x : StateContactCheck) := Procedure.months x.contact.event.notice 12
def recordsPeriod (x : StateContactCheck) :=
  let e := x.contact.event
  stateContactOperative x && !Examination.excluded e && e.notice.valid && e.notice.stamp < e.date.stamp &&
    e.date.stamp ≤ (recordPeriodEnd x).stamp
def thirdPartyLog (x : StateContactCheck) :=
  let e := x.contact.event
  recordsPeriod x && e.recordsRequested.any (fun d => d.valid && e.date.stamp ≤ d.stamp &&
    civilDay d ≤ civilDay (recordPeriodEnd x)+60)
def contactRecordsRows (src : String) (x : StateContactCheck) : Plan Effect :=
  let c := x.contact
  let e := c.event
  let rule := Examination.caNotice c
  let applies := stateContactOperative x
  let required := applies && rule.advanceNoticeRequired
  let period := recordsPeriod x
  let row := directRow
  ⟨src,[row required "Give reasonable preliminary notice explaining the taxpayer's record-request right. Renew for contacts beyond 12 months." ++
      row (required && !(period && rule.compliantOrdinaryNotice)) "Preliminary notice requirement unmet." ++
      row (applies && !rule.excludedCompletely && !required) "Returned mail without forwarding or consolidation with a previously notified debt excuses preliminary notice.",
    row (thirdPartyLog x) "FTB shall provide a record of persons contacted in the period." ++
      [clause period False (.deadline (California.Statute.plusDays 60 (recordPeriodEnd x))),
       clause (applies && !rule.excludedCompletely && !period && e.recordsRequested.isSome) False
         (.review "Identify the applicable contact period and notice, including any consolidated debt.")],
    row (applies && rule.excludedCompletely) "Section does not apply to this contact.",
    row (applies && e.authorized) "Taxpayer authorized contact.",
    row (applies && e.agencyDeterminedGoodCauseJeopardyOrReprisal) "FTB found good cause involving jeopardy or reprisal.",
    row (applies && e.pendingCriminalInquiry) "Pending criminal investigation.",
    row applies "Contact more than 180 days after October 10, 1999."]⟩
def thirdPartyRecordCase : StateContactCheck :=
  ⟨true,⟨⟨⟨2025,12,1⟩,⟨2024,12,1⟩,some ⟨2026,1,30⟩,false,false,false⟩,true,false,false⟩⟩
theorem last_log_request :
    let c := thirdPartyRecordCase.contact
    thirdPartyLog thirdPartyRecordCase ∧
    !thirdPartyLog ⟨true,{c with event := {c.event with recordsRequested := some ⟨2026,1,31⟩}}⟩ ∧
    !thirdPartyLog ⟨true,{c with event := {c.event with date := ⟨2025,12,2⟩}}⟩ := by decide +kernel
theorem investigation_transition_days :
    civilDay ⟨1999,10,10⟩ + 90 = civilDay ⟨2000,1,8⟩ ∧
    civilDay ⟨1999,10,10⟩ + 180 = civilDay ⟨2000,4,7⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
