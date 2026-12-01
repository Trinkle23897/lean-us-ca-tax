import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive NoticeParty where
  | retailer | storesUsesOrConsumesTangibleGoods | fuelSupplier | fuelUser | electricUtility | consumerOfEnergy
  | serviceSupplier | seller | serviceUser | feePayer | insurer | surplusLineBroker | applicant | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive MailSite where
  | namedPostFacility | otherProvidedByUSPS | otherRegularlyMaintainedByUSPS
  | otherMaintainedByUSPS | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Use the exact instant of deposit, personal delivery or secure portal
    transmission, in a common unit and time zone. -/
inductive NoticeAttempt where
  | mail (deposited : Int) (site : MailSite) (sealedPostagePaid : Bool)
  | hand (delivered : Int) (toPerson : Bool) (corporateAddressee ccpSummonsRecipient : Bool)
  | portal (transmittedSecurely : Int) (requestedByParty : Bool)
      (agencyEvidenceOfNoMailAtAddressOfRecord partyPreviouslyProvidedEmail : Bool)
  | none
  deriving Repr, ToJson, FromJson

structure NoticeDocument where
  written : Bool
  addressedToPartyAtRecordedAddress : Bool
  attempt : NoticeAttempt
  deriving Repr, ToJson, FromJson

def methodTime (p : Account) (d : NoticeDocument) : Option Int :=
  if !d.written then none else
  match d.attempt with
  | .none => none
  | .mail t site prepared =>
      let regular := site != .otherMaintainedByUSPS || p == .motorFuel || p == .useFuel || p == .diesel
      if site != .other && regular && prepared && d.addressedToPartyAtRecordedAddress then some t else none
  | .hand t direct corp representative => if (corp && representative) || (!corp && direct) then some t else none
  | .portal t requested evidence email =>
      if p != .insurance && (requested || (evidence && email)) then some t else none

def completedAt (p : Account) (d : NoticeDocument) (time : Int) : Prop :=
  d.written ∧ match d.attempt with
  | .none => False
  | .mail t site paid => time = t ∧ paid ∧ d.addressedToPartyAtRecordedAddress ∧
      (site ∈ [MailSite.namedPostFacility,.otherRegularlyMaintainedByUSPS,.otherProvidedByUSPS] ∨
        (site = .otherMaintainedByUSPS ∧ p ∈ [Account.motorFuel,.useFuel,.diesel]))
  | .hand t direct corp agent => time = t ∧ ((agent ∧ corp) ∨ (direct ∧ ¬corp))
  | .portal t requested evidence email => time = t ∧ ((email ∧ evidence) ∨ requested) ∧ p ≠ .insurance

theorem methodTime_agrees (p : Account) (d : NoticeDocument) (time : Int) :
    methodTime p d = some time ↔ completedAt p d time := by
  rcases d with ⟨written,address,attempt⟩
  cases attempt with
  | mail t site paid => cases site <;> simp [methodTime,completedAt] <;> grind
  | hand _ _ _ _ | portal _ _ _ _ | none => simp [methodTime,completedAt] <;> grind

theorem option_iff_some {α} (x y : Option α) :
    x = y ↔ ∀ a, y = some a ↔ x = some a := by
  constructor
  · rintro rfl a; rfl
  · intro h
    cases x with
    | some a => exact ((h a).mpr rfl).symm
    | none =>
      cases y with
      | none => rfl
      | some a => exact (h a).mp rfl

inductive NoticeTopic where
  | deficiency | insuranceAssessmentArticle | nonfilingEstimate | jeopardyArticle
  | redeterminationArticle | licenseRefusalHearing | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Empty means that this section addresses everyone served in the
    proceeding, without restricting their specific commercial role. -/
def recipients (p : Account) (topic : NoticeTopic) : List NoticeParty :=
  match topic with
  | .deficiency => match p with
    | .sales => [.retailer,.storesUsesOrConsumesTangibleGoods]
    | .motorFuel => [.fuelSupplier]
    | .useFuel => [.fuelUser]
    | .energy => [.electricUtility,.consumerOfEnergy]
    | .emergencyPhone => [.serviceSupplier,.seller,.serviceUser]
    | .oil => [.feePayer]
    | _ => []
  | .insuranceAssessmentArticle => [.insurer,.surplusLineBroker]
  | .licenseRefusalHearing => [.applicant]
  | .nonfilingEstimate => if p == .useFuel then [.fuelUser] else if p == .motorFuel then [.fuelSupplier] else []
  | _ => []

inductive ServiceComponent where
  | determination | estimate | penalty | tax | interest
  deriving Repr, DecidableEq, ToJson

def requiredContents (p : Account) (topic : NoticeTopic) : List ServiceComponent :=
  match topic with
  | .deficiency => [.determination]
  | .nonfilingEstimate => match p with
      | .useFuel => [.estimate,.determination]
      | .motorFuel => [.estimate,.tax,.penalty]
      | .diesel => [.estimate,.tax,.interest,.penalty]
      | _ => [.estimate,.determination,.penalty]
  | _ => []

structure ServiceInquiry where
  account : Account
  proceeding : NoticeTopic
  recipient : NoticeParty
  document : NoticeDocument
  deriving Repr, ToJson, FromJson

structure ServiceResult where
  useOfPrescribedMannerMandatory : Bool
  writtenNoticeContentsUnderThisSection : List ServiceComponent
  servePromptlyAfterDetermination : Bool
  methodCompleteAt : Option Int
  extensionForMailOrPortalTransit : Nat
  deriving Repr, DecidableEq, ToJson

def serviceRun (p : Account) (k : NoticeTopic) (must : Bool) (x : ServiceInquiry) : Outcome ServiceResult :=
  let roles := recipients p k
  let time := if k == .licenseRefusalHearing && !x.document.addressedToPartyAtRecordedAddress then none
    else methodTime p x.document
  ordinaryWhen (x.account == p && x.proceeding == k && (roles.isEmpty || roles.contains x.recipient))
    ⟨must,requiredContents p k,k == .nonfilingEstimate,time,0⟩

def serviceLaw (p : Account) (k : NoticeTopic) (must : Bool) (x : ServiceInquiry) :
    Outcome ServiceResult → Prop :=
  effectLaw ((recipients p k ≠ [] → x.recipient ∈ recipients p k) ∧ x.proceeding = k ∧ p = x.account)
    fun a => a.useOfPrescribedMannerMandatory = must ∧
      a.writtenNoticeContentsUnderThisSection = requiredContents p k ∧
      (a.servePromptlyAfterDetermination ↔ k = .nonfilingEstimate) ∧
      (∀ t, a.methodCompleteAt = some t ↔ completedAt p x.document t ∧
         (k = .licenseRefusalHearing → x.document.addressedToPartyAtRecordedAddress)) ∧
      a.extensionForMailOrPortalTransit = 0

theorem service_agrees (p : Account) (k : NoticeTopic) (m : Bool) (x : ServiceInquiry) (y : Outcome ServiceResult) :
    serviceRun p k m x = y ↔ serviceLaw p k m x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c,t,e⟩
    rw [ServiceResult.mk.injEq,bool_equivalence _ c,option_iff_some _ t]
    simp only [← methodTime_agrees]
    split <;> simp_all <;> grind

def service (p : Account) (k : NoticeTopic) (mandatory : Bool) : Rule :=
  rule (serviceLaw p k mandatory) (serviceRun p k mandatory) (service_agrees p k mandatory)
    ⟨p,k,(recipients p k).headD .other,⟨true,true,.mail 14 .namedPostFacility true⟩⟩

theorem secure_or_personal_service :
    methodTime .sales ⟨true,false,.portal 23 false true false⟩ = none ∧
    methodTime .sales ⟨true,false,.portal 23 false true true⟩ = some 23 ∧
    methodTime .insurance ⟨true,true,.portal 23 true true true⟩ = none ∧
    methodTime .motorFuel ⟨true,false,.hand 19 false false true⟩ = none ∧
    methodTime .useFuel ⟨true,false,.hand 19 true true false⟩ = none ∧
    methodTime .motorFuel ⟨true,false,.hand 19 false true true⟩ = some 19 := by decide +kernel

end TaxLaw.CheckCalifornia
