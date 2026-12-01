import TaxLaw.CheckCorporateSuspendedTaxpayer
import TaxLaw.JudgmentOnVoidableContract
import TaxLaw.CheckCorporateSeparateDuties

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)
open CompanyGroupLaw (BusinessForm DemandLetter)
open CompanyLife (Notice)

/-- Whether an end event happened before signature includes ordering
    within the same day. A later loss of qualification does not reopen a
    closed interval. The contract need not be litigated on its signing date. -/
structure ContractReview where
  atSignature : BusinessForm
  exemptUnder23775 : Bool
  signedInCalifornia : Bool
  signedOn : Date
  firstCompetentSuitThisPartyAndClaim : Option Date
  under23301or23301_5or23775AtSignature : Bool
  failedReturnYearStart : Option Date
  qualifiedOrAcquiredAccountBySignature : Bool
  hadAccountAtSignature : Bool
  demandForFilingOrPayment : Option DemandLetter
  notice21020 : Option Notice
  relievedOrQualifiedSinceDemandBySignature : Bool
  otherPartyRequestedAvoidanceInSuit : Bool
  curedForThisPeriodAndContract : Bool
  court : CompanyLife.Court
  deriving Repr,ToJson,FromJson

def defaultBeginning (d : DemandLetter) := (CompanyGroupLaw.firstDefaultDay d).stamp

def reportableDemand (d : DemandLetter) :=
  d.addressableUnqualifiedAccount && defaultBeginning d ≤ d.statusToday.stamp &&
    !d.firstComplied.any (fun t => t.stamp < defaultBeginning d)

theorem unanswered (d : DemandLetter) :
    reportableDemand d ↔ CompanyGroupLaw.demandRecord d := by
  cases h : d.firstComplied <;>
    simp [reportableDemand,CompanyGroupLaw.demandRecord,defaultBeginning,h] <;> grind

def validDemand (d : DemandLetter) :=
  d.mailedWrittenForFilingPaymentOr23772or23774.valid && d.statusToday.valid &&
    d.firstComplied.all Date.valid

def contractRecords (x : ContractReview) :=
  x.signedOn.valid && x.firstCompetentSuitThisPartyAndClaim.all Date.valid && x.failedReturnYearStart.all Date.valid &&
    x.demandForFilingOrPayment.all (fun d => validDemand d && x.signedOn.stamp ≤ d.statusToday.stamp) &&
    x.notice21020.all (fun n => n.correctPreliminaryNoticeMailed.valid && n.dateCertain.valid)

def defaultLimit (a : BusinessForm) := if CompanyGroupLaw.treatsLLC a then 20140101 else 19910101

def beforeRegistration (x : ContractReview) :=
  !x.atSignature.domestic && !x.atSignature.actuallyRegisteredOrQualified && !x.hadAccountAtSignature &&
    !x.qualifiedOrAcquiredAccountBySignature &&
    x.failedReturnYearStart.any (fun d => max (defaultLimit x.atSignature) d.stamp ≤ x.signedOn.stamp)

def afterDemand (x : ContractReview) :=
  x.hadAccountAtSignature && !x.atSignature.actuallyRegisteredOrQualified &&
    !x.relievedOrQualifiedSinceDemandBySignature && preliminaryBy x.signedOn x.notice21020 &&
    x.demandForFilingOrPayment.any (fun d => reportableDemand d && defaultBeginning d ≤ x.signedOn.stamp)

/-- Stats. 1990, ch. 926, §17(c) preserves a party's rights in
    pre-enactment litigation and later litigation on the same claims. -/
def earlierLitigation (prior : Option Date) := prior.any (·.stamp < 19900914)

def challengeable (x : ContractReview) :=
  !earlierLitigation x.firstCompetentSuitThisPartyAndClaim &&
  x.signedInCalifornia && !x.curedForThisPeriodAndContract &&
    ((CompanyGroupLaw.classAndReach x.atSignature).1 || x.exemptUnder23775) &&
    (x.under23301or23301_5or23775AtSignature || (19910101 ≤ x.signedOn.stamp && (beforeRegistration x || afterDemand x)))

def MissedFirstReturn (x : ContractReview) :=
  defaultLimit x.atSignature ≤ x.signedOn.stamp ∧
  (∃ d, x.failedReturnYearStart = some d ∧ d.stamp ≤ x.signedOn.stamp) ∧
    ¬(x.atSignature.domestic ∨ x.qualifiedOrAcquiredAccountBySignature ∨
      x.atSignature.actuallyRegisteredOrQualified ∨ x.hadAccountAtSignature)

def AfterDemand (x : ContractReview) :=
  (∃ d, x.demandForFilingOrPayment = some d ∧ CompanyGroupLaw.demandRecord d ∧ defaultBeginning d ≤ x.signedOn.stamp) ∧
  x.hadAccountAtSignature ∧ ¬x.atSignature.actuallyRegisteredOrQualified ∧
  NoticedBy x.signedOn x.notice21020 ∧ ¬x.relievedOrQualifiedSinceDemandBySignature

def Contestable (x : ContractReview) :=
  (¬earlierLitigation x.firstCompetentSuitThisPartyAndClaim) ∧
  (x.under23301or23301_5or23775AtSignature ∨
    ((AfterDemand x ∨ MissedFirstReturn x) ∧ 19910101 ≤ x.signedOn.stamp)) ∧
  (ArticleTaxpayer x.atSignature ∨ x.exemptUnder23775) ∧
  x.signedInCalifornia ∧ ¬x.curedForThisPeriodAndContract

theorem until_registered (x : ContractReview) :
    beforeRegistration x ↔ MissedFirstReturn x := by
  cases h : x.failedReturnYearStart <;> simp [beforeRegistration,MissedFirstReturn,h] <;> grind

theorem until_relief (x : ContractReview) : afterDemand x ↔ AfterDemand x := by
  cases h : x.demandForFilingOrPayment <;> simp [afterDemand,AfterDemand,h,timely_mailing,unanswered] <;> grind

theorem other_party_only (x : ContractReview) : challengeable x ↔ Contestable x := by
  have a := (CompanyGroupLaw.actual_registration x.atSignature (CompanyGroupLaw.classAndReach x.atSignature)).mp rfl
  simp [challengeable,Contestable,ArticleTaxpayer,until_registered,until_relief]
  grind

structure ContractDecision where
  rightsGovernedByPre1991Law : Bool
  voidableAtOtherPartyRequest : Bool
  mayExerciseInPendingSuit : Bool
  mustRescindOnFindings : Bool
  rightsAffectedOnlyAsExpresslyAdjudged : Bool
  publishIdentityDefaultAndDemandDates : Option (Nat × Nat)
  revisedDemandConclusionPublic : Bool
  deriving Repr,DecidableEq,ToJson

def datesForRecord (d : DemandLetter) :=
  (d.mailedWrittenForFilingPaymentOr23772or23774.stamp,defaultBeginning d)

def suitDecision (x : ContractReview) : ContractDecision :=
  let v := challengeable x
  let asserted := v && x.otherPartyRequestedAvoidanceInSuit
  ⟨earlierLitigation x.firstCompetentSuitThisPartyAndClaim,v,v && x.court.suitByPartyInCompetentCourt,CompanyLife.mustRescind asserted x.court,
   CompanyLife.rescinded asserted x.court,
   (x.demandForFilingOrPayment.filter reportableDemand).map datesForRecord,
   x.demandForFilingOrPayment.any (·.revisedErrorFinding)⟩

def SuitRequired (x : ContractReview) (v : ContractDecision) :=
  v.rightsGovernedByPre1991Law = earlierLitigation x.firstCompetentSuitThisPartyAndClaim ∧
  (v.voidableAtOtherPartyRequest ↔ Contestable x) ∧
  (v.mayExerciseInPendingSuit ↔ x.court.suitByPartyInCompetentCourt ∧ v.voidableAtOtherPartyRequest) ∧
  (v.mustRescindOnFindings ↔ x.court.reasonableOpportunityToCure ∧ x.court.fullRestitution ∧
     v.mayExerciseInPendingSuit ∧ x.otherPartyRequestedAvoidanceInSuit ∧ x.court.courtFindsVoidable) ∧
  (v.rightsAffectedOnlyAsExpresslyAdjudged ↔ x.court.finalJudgment ∧ v.mustRescindOnFindings) ∧
  v.publishIdentityDefaultAndDemandDates =
    (x.demandForFilingOrPayment.bind fun d => if CompanyGroupLaw.demandRecord d then some (datesForRecord d) else none) ∧
  (v.revisedDemandConclusionPublic ↔ ∃ d, x.demandForFilingOrPayment = some d ∧ d.revisedErrorFinding)

theorem rescind_with_full_restitution (x : ContractReview) (v : ContractDecision) :
    suitDecision x = v ↔ SuitRequired x v := by
  cases v
  cases h : x.demandForFilingOrPayment <;>
    simp [suitDecision,SuitRequired,←other_party_only,h,CompanyLife.rescinded,CompanyLife.mustRescind,
      Option.filter,←unanswered] <;> grind

def decideSuit (x : ContractReview) :=
  if contractRecords x then some (suitDecision x) else none

theorem contract_relief (x : ContractReview) (v : ContractDecision) :
    decideSuit x = some v ↔ contractRecords x ∧ SuitRequired x v := by
  simp [decideSuit,rescind_with_full_restitution]

def signedDispute : ContractReview :=
  ⟨⟨true,false,false,false,true,false⟩,false,true,⟨2025,3,3⟩,none,false,none,true,true,
   some ⟨true,⟨2025,1,1⟩,none,⟨2025,3,3⟩,false⟩,some ⟨⟨2025,1,1⟩,⟨2025,3,3⟩⟩,
   false,true,false,⟨true,true,true,false,true⟩⟩

def contractSuit := established "核实签订日、欠报年度和催告记录" contract_relief signedDispute

theorem pending_restitution :
    challengeable signedDispute ∧ ¬(suitDecision signedDispute).mustRescindOnFindings ∧
    (suitDecision {signedDispute with court := {signedDispute.court with fullRestitution := true}}).mustRescindOnFindings ∧
    ¬(suitDecision {signedDispute with
      otherPartyRequestedAvoidanceInSuit := false,
      court := {signedDispute.court with fullRestitution := true}}).mustRescindOnFindings ∧
    ¬challengeable {signedDispute with signedOn := ⟨2025,3,2⟩} := by decide +kernel

inductive NoticeCase where
  | suspension (x : PowerRecord)
  | contract (x : ContractReview)
  deriving Repr,ToJson,FromJson

inductive NoticeResult where
  | powers (v : EffectOfDefault)
  | contract (v : ContractDecision)
  deriving Repr,ToJson,DecidableEq

def preliminaryFor : NoticeCase → Outcome NoticeResult
  | .suspension x => identified .powers (finding powersGap (agencyAction x))
  | .contract x => identified .contract (finding "核实签订日与催告日" (decideSuit x))

def NoticeRequirement (q : NoticeCase) (y : Outcome NoticeResult) :=
  match q with
  | .suspension x => Assigned NoticeResult.powers (Finding powersGap (fun v =>
      recordedPower x ∧ RegistryEffects x v)) y
  | .contract x => Assigned NoticeResult.contract (Finding "核实签订日与催告日" (fun v =>
      contractRecords x ∧ SuitRequired x v)) y

theorem notice_for_both (q : NoticeCase) (y : Outcome NoticeResult) :
    preliminaryFor q = y ↔ NoticeRequirement q y := by
  cases q with
  | suspension x => exact assigned (found (only_on_referral x)) NoticeResult.powers y
  | contract x => exact assigned (found (contract_relief x)) NoticeResult.contract y

def notices := rule NoticeRequirement preliminaryFor notice_for_both (.suspension unpaidExample)
end TaxLaw.CheckCorporate
