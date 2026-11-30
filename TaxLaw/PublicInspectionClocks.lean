import TaxLaw.MarketEntries
import TaxLaw.TrustRecipients
import TaxLaw.ReleaseClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
open California.Statute (plusDays)
inductive ExemptionEntity where
  | foundation | charity | charityApplied | political | sect501d | other | exemptGov | plan | charitableTrust | sect6033d | outside
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PublicRecord where
  | exemption | qualification | planTrust | annual6033 | annual6034 | annual6058 | charity511 | politicalNotice | politicalReport | outside
  deriving Repr, DecidableEq, ToJson, FromJson

inductive InspectionRoute where
  | agency | principal | regional | committee | state | civilEnforcement
  deriving Repr, DecidableEq, ToJson, FromJson

inductive InspectionLimit where
  | none | donor | compensation | damagingSecretOnRequest | nationalSecurity | allocation6031b | privateBeneficiary
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AgencyUpdate where
  | refusal | revocation | deficiency | proposedRefusal | proposedRevocation | proposedDeficiency | applicant | relatedReturn | otherReturn
  deriving Repr, DecidableEq, ToJson, FromJson

inductive StateRecipient where
  | attorneyGeneral | taxOfficer | supervisingOfficer | designatedHead | outside
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DeterminationType where
  | ruling | letter | technical | counselSpecific | counselGeneral | exempt | specialPlan | excluded
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RulingSubject where
  | general | planMethod | period | method | partnerYear
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CounselRule where
  | interpretation | position | related | added | outside
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RemovedField where
  | none | identity | classified | statute | trade | privacy | financial | geological
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExemptionRecord where
  issuer : ExemptionEntity
  doc : PublicRecord
  route : InspectionRoute
  first : Date
  requested : Date
  inWriting : Bool := false
  duringOfficeHours : Bool := true
  regularHeadcount : Nat := 0
  widelyAvailableOrHarassmentFinding : Bool := false
  participants : Nat := 0
  participant : Bool := false
  support : Bool := false
  agencyLetter : Bool := false
  limit : InspectionLimit := .none
  stateEvent : AgencyUpdate := .otherReturn
  officer : StateRecipient := .outside
  designatedStaff : Bool := false
  relatedRequestedFinalRecord : Bool := false
  necessary : Bool := false
  evidence : Bool := false
  impair : Bool := false
  requestedByCommittee : Bool := false
  qualifyingCivilProceeding : Bool := false
  mailAndCopies : Nat := 0
  closed : List Date := []
  deriving Repr,ToJson,FromJson

def exemptOrganization (x : ExemptionRecord) :=
  [ExemptionEntity.foundation,.charity,.political,.sect501d,.other,.exemptGov].contains x.issuer
def charitableOfficerScope (x : ExemptionRecord) :=
  [ExemptionEntity.foundation,.charity,.charityApplied].contains x.issuer
def planPapers (x : ExemptionRecord) := x.doc == .qualification || x.doc == .planTrust
def annualExempt (x : ExemptionRecord) :=
  (x.doc == .annual6033 && (exemptOrganization x || x.issuer == .sect6033d)) ||
    (x.doc == .charity511 && (x.issuer == .charity || x.issuer == .foundation))
def otherExemptPapers (x : ExemptionRecord) :=
  (x.doc == .exemption && exemptOrganization x) ||
    (x.issuer == .political && (x.doc == .politicalNotice || x.doc == .politicalReport))
def restrictedPaper (x : ExemptionRecord) : Bool :=
  match x.limit with
  | .donor => x.issuer != .foundation && x.issuer != .political
  | .compensation => planPapers x
  | .allocation6031b => x.issuer == .sect501d
  | .privateBeneficiary => x.doc == .annual6034
  | .damagingSecretOnRequest | .nationalSecurity => x.support
  | .none => false
def stateAuthority6104 (x : ExemptionRecord) : Bool :=
  match x.officer with
  | .attorneyGeneral | .taxOfficer => true
  | .supervisingOfficer => charitableOfficerScope x
  | .designatedHead => x.issuer == .other
  | .outside => false
def mandatoryStateNotice (x : ExemptionRecord) :=
  charitableOfficerScope x && [AgencyUpdate.refusal,.revocation,.deficiency].contains x.stateEvent
def authorizeStatePaper (x : ExemptionRecord) :=
  !x.impair && stateAuthority6104 x &&
    (mandatoryStateNotice x ||
     (charitableOfficerScope x &&
       (x.relatedRequestedFinalRecord || (x.inWriting && x.necessary && x.stateEvent != .otherReturn) || x.evidence)) ||
     (x.issuer == .other && x.inWriting && x.necessary))
def inspectExemption (x : ExemptionRecord) : Bool :=
  match x.route with
  | .agency => !restrictedPaper x &&
      (annualExempt x || otherExemptPapers x || x.doc == .annual6034 || x.doc == .annual6058 ||
        (planPapers x && (x.participants > 25 || x.participant)))
  | .principal | .regional =>
      (x.route == .principal || x.regularHeadcount ≥ 3) && (x.inWriting || x.duringOfficeHours) &&
      !restrictedPaper x &&
      (otherExemptPapers x || ReturnsData.withinPublicPeriod
        ⟨annualExempt x,x.first,x.requested,x.inWriting,x.widelyAvailableOrHarassmentFinding⟩)
  | .committee => x.requestedByCommittee
  | .state => authorizeStatePaper x
  | .civilEnforcement => authorizeStatePaper x && x.qualifyingCivilProceeding
def exemptCopy (x : ExemptionRecord) : Option Date :=
  if (x.route == .principal || x.route == .regional) && inspectExemption x &&
      !x.widelyAvailableOrHarassmentFinding then
    if x.inWriting then some (plusDays 30 x.requested) else some x.requested
  else none
def politicalListing (x : ExemptionRecord) :=
  if x.issuer == .political && x.doc == .politicalNotice && x.route == .agency then
    TraderRights.businessAfter x.first 5 x.closed else none
def inspectionAtOffice : ExemptionRecord :=
  {issuer := .charity,doc := .annual6033,route := .regional,first := ⟨2024,5,15⟩,
   requested := ⟨2025,6,1⟩,regularHeadcount := 3,inWriting := true}

structure WrittenRuling where
  kind : DeterminationType
  requested : Date
  issued : Date
  notice : Date
  archive1939 : Bool := false
  referenceValue : Bool := false
  background : Bool := false
  specificWrittenRequest : Bool := false
  privacy6104or5 : Bool := false
  subject : RulingSubject := .general
  counsel : CounselRule := .outside
  remove : RemovedField := .identity
  foiaDeletion : Bool := false
  outsideContact : Bool := false
  jointChief : Bool := false
  opened : Option Date := none
  improperInfluenceFound : Bool := false
  restraintsRequested : Bool := false
  otherDisclosureSought : Bool := false
  interested : Bool := false
  exhausted : Bool := false
  disagrees : Bool := false
  petitionServed : Option Date := none
  courtPending : Bool := false
  finalOrder : Option Date := none
  courtDays : Nat := 0
  delayRequested : Bool := false
  additionalDelayApproved : Bool := false
  completion : Option Date := none
  investigationPending : Bool := false
  otherPrecedentRule : Bool := false
  failedDeletion : Bool := false
  failedProcedure : Bool := false
  intentionalFinding : Bool := false
  actualDamage : Nat := 0
  suitCostsAndFees : Nat := 0
  duplication : Nat := 0
  searchAndRemoval : Nat := 0
  publicReduction : Nat := 0
  deriving Repr,ToJson,FromJson

def counselMemo (x : WrittenRuling) := x.kind == .counselSpecific || x.kind == .counselGeneral
def olderRequests (x : WrittenRuling) : Bool := x.requested.stamp < 19761101
def specifiedRuling (x : WrittenRuling) := !x.referenceValue && x.subject != .general
def rulingHere (x : WrittenRuling) :=
  !(x.kind == .excluded || x.privacy6104or5 || (counselMemo x && x.counsel == .outside) ||
    (olderRequests x && (x.kind == .exempt || x.kind == .letter || specifiedRuling x)) ||
    (x.background && !x.referenceValue && x.issued.stamp < 19670705) ||
    (x.kind == .specialPlan && x.issued.stamp < 19740902))
def paperOnRequest (x : WrittenRuling) :=
  x.background || specifiedRuling x ||
    (olderRequests x && !x.referenceValue && x.issued.stamp < 19670705)
def rulingContact (x : WrittenRuling) :=
  rulingHere x && !olderRequests x && x.outsideContact && !x.jointChief
def removalNeeded (x : WrittenRuling) :=
  rulingHere x && (x.remove == .identity ||
    (if counselMemo x then x.foiaDeletion else x.remove != .none))
def pauseRuling (x : WrittenRuling) :=
  x.investigationPending && (counselMemo x || x.kind == .technical)
def rulingWindow (x : WrittenRuling) : Option Date × Option Date :=
  if !rulingHere x || pauseRuling x || (paperOnRequest x && !x.specificWrittenRequest) ||
     (x.courtPending && x.finalOrder.isNone) then (none,none)
  else if olderRequests x then (some (plusDays 90 x.notice),none)
  else if x.kind == .counselGeneral && !x.background then (some x.issued,some (plusDays 60 x.issued))
  else
    let first := plusDays 75 x.notice
    let base := plusDays 90 x.notice
    let cap := plusDays (if x.additionalDelayApproved then 270 else 90) base
    let complete := (x.completion.map (plusDays 15)).getD cap
    let delayed := if complete.stamp < cap.stamp then complete else cap
    let normal := if x.delayRequested then Remedy.laterDate base delayed else base
    let first := if x.delayRequested then Remedy.laterDate first delayed else first
    let first := (x.finalOrder.map (Remedy.laterDate first)).getD first
    let last := (x.finalOrder.map fun d => Remedy.laterDate normal (plusDays (30+x.courtDays) d)).getD normal
    (some first,some last)
def rulingChallenge (x : WrittenRuling) :=
  if rulingHere x && x.interested && x.restraintsRequested &&
    (olderRequests x || (x.exhausted && x.disagrees && (x.kind != .counselGeneral || x.background))) then
    some (plusDays (if olderRequests x then 75 else 60) x.notice)
  else none
def rulingBreach (x : WrittenRuling) :=
  rulingHere x && x.interested && (x.failedDeletion || x.failedProcedure)
def rulingAward (x : WrittenRuling) :=
  if rulingBreach x && x.intentionalFinding then max 1000 x.actualDamage + x.suitCostsAndFees else 0
def rulingPrice (x : WrittenRuling) :=
  if rulingHere x then x.duplication + (if paperOnRequest x then x.searchAndRemoval else 0)
    - x.publicReduction else 0
def corporateRuling : WrittenRuling :=
  {kind := .ruling,requested := ⟨2025,1,13⟩,issued := ⟨2025,5,1⟩,notice := ⟨2025,5,1⟩,
   interested := true,exhausted := true,disagrees := true,restraintsRequested := true}

inductive PublicAccess where
  | organization (canInspect : Bool) (copy listing : Option Date) (fee : Nat)
  | ruling (available : Bool) (first last challenge : Option Date) (redact : Bool) (price award : Nat)
  deriving Repr,DecidableEq,ToJson

def inspectingExemptValue (x : ExemptionRecord) : PublicAccess :=
  .organization (inspectExemption x) (exemptCopy x) (politicalListing x)
    (if (exemptCopy x).isSome then x.mailAndCopies else 0)

def determinationDatesValue (x : WrittenRuling) : PublicAccess :=
  let w := rulingWindow x
  .ruling w.1.isSome w.1 w.2 (rulingChallenge x) (removalNeeded x) (rulingPrice x) (rulingAward x)

theorem regional_headcount_required :
    exemptCopy inspectionAtOffice = some ⟨2025,7,1⟩ ∧
    exemptCopy {inspectionAtOffice with regularHeadcount := 2} = none ∧
    !inspectExemption {inspectionAtOffice with limit := .donor} := by decide +kernel
theorem restraints_precede_ordinary_inspection :
    rulingChallenge corporateRuling = some ⟨2025,6,30⟩ ∧
    rulingWindow corporateRuling = (some ⟨2025,7,15⟩,some ⟨2025,7,30⟩) := by decide +kernel
def inspectingExemptRows (x : ExemptionRecord) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let p := inspectExemption x
  let agency := p && x.route == .agency
  let st := x.route == .state || x.route == .civilEnforcement
  let q := st && p
  let b := (x.route == .principal || x.route == .regional) && p
  let limited := restrictedPaper x

  List.flatten
    [[[ok (agency && otherExemptPapers x)],
      [ok (agency && planPapers x)],
      [ok (agency && x.doc == .qualification)],
      [ok (agency && x.doc == .planTrust)],
      [ok (agency && planPapers x && x.support)],
      [ok (agency && planPapers x && x.agencyLetter)],
      [countIf (planPapers x && x.participants ≤ 25 && !x.participant) x.participants],
      [ok (planPapers x && x.limit == .compensation)],
      [traceIf (x.support && (x.limit == .damagingSecretOnRequest || x.limit == .nationalSecurity)) "Withheld"],
      [ok (p && x.route == .committee)],
      [ok (p && x.route == .committee && x.doc == .exemption)],
      [ok (p && x.route == .committee && x.doc != .exemption)],
      [ok (p && x.route == .committee)]],
     List.replicate 4 [day (politicalListing x)],
     [[ok (agency && (annualExempt x || x.doc == .annual6034 || x.doc == .annual6058))],
      [ok (q && charitableOfficerScope x)],
      [ok (q && (x.stateEvent == .refusal || x.stateEvent == .revocation))],
      [ok (q && x.stateEvent == .deficiency)],
      [ok (q && x.relatedRequestedFinalRecord)],
      [ok (q && charitableOfficerScope x && x.inWriting && x.necessary)],
      [ok (q && (x.stateEvent == .proposedRefusal || x.stateEvent == .proposedRevocation))],
      [ok (q && x.stateEvent == .proposedDeficiency)],
      [ok (q && x.stateEvent == .applicant)],
      [ok (q && x.stateEvent == .relatedReturn)],
      [ok (q && charitableOfficerScope x && x.inWriting && x.necessary)],
      [ok (q && x.inWriting)],
      [ok (q && x.necessary)],
      [ok (q && x.designatedStaff)],
      [ok (q && charitableOfficerScope x && x.evidence)],
      [ok (q && x.issuer == .other)],
      [ok (q && x.route == .civilEnforcement)],
      [traceIf (st && x.impair) "Withhold"]],
     List.replicate 3 [ok (st && stateAuthority6104 x)],
     [[ok (q && x.officer == .attorneyGeneral)],
      [ok (q && x.officer == .taxOfficer)],
      [ok (q && x.officer == .supervisingOfficer)],
      [ok (q && x.officer == .designatedHead)],
      [ok b],
      [ok b],
      [ok (b && x.doc == .annual6033)],
      [ok (b && x.doc == .charity511)],
      [ok (b && (x.doc == .exemption || x.doc == .politicalNotice))],
      [ok (b && x.doc == .politicalReport)],
      [ok (b && x.duringOfficeHours)],
      [val (exemptCopy x).isSome x.mailAndCopies],
      [day (exemptCopy x)],
      [dateIf (annualExempt x) (Procedure.months x.first 36)],
      [traceIf (limited && (x.limit == .donor || x.limit == .allocation6031b)) "Withheld"],
      [traceIf (x.support && (x.limit == .damagingSecretOnRequest || x.limit == .nationalSecurity)) "Withheld"],
      [ok (b && x.widelyAvailableOrHarassmentFinding)],
      [ok (b && x.doc == .exemption)],
      [ok (b && x.doc == .politicalNotice)],
      [ok (agency && x.doc == .politicalReport)],
      [ok (b && x.issuer == .sect6033d)]]]

def determinationDatesRows (x : WrittenRuling) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := rulingHere x
  let b := rulingBreach x && x.intentionalFinding
  let o := a && olderRequests x
  let m := counselMemo x
  let d := a && x.delayRequested
  let w := rulingWindow x

  List.flatten
    [[[ok w.1.isSome],
      [ok a],
      [ok a],
      [ok (x.kind == .excluded)],
      [ok (a && x.background)],
      [ok (a && x.referenceValue)],
      [ok (a && !x.referenceValue)],
      [ok (removalNeeded x)],
      [ok (a && x.remove == .identity)],
      [ok (a && !m && x.remove == .classified)],
      [ok (a && !m && x.remove == .statute)],
      [ok (a && !m && x.remove == .trade)],
      [ok (a && !m && x.remove == .privacy)],
      [ok (a && !m && x.remove == .financial)],
      [ok (a && !m && x.remove == .geological)],
      [ok (removalNeeded x)],
      [traceIf (rulingContact x) "Note category and date"],
      [ok x.jointChief],
      [ok (rulingContact x && x.improperInfluenceFound)],
      [day (if rulingContact x then x.opened.map (fun d => Procedure.months d 36) else none)],
      [ok (a && x.background && x.specificWrittenRequest)],
      [dateIf (a && !o && !(x.kind == .counselGeneral && !x.background)) x.notice],
      [ok (a && (x.otherDisclosureSought || x.restraintsRequested))],
      [ok (a && x.otherDisclosureSought)],
      [ok (a && x.restraintsRequested)],
      [ok (a && x.restraintsRequested)],
      [ok (a && x.interested)],
      [ok (a && x.disagrees)],
      [ok (a && x.exhausted)],
      [day (if o then none else rulingChallenge x)],
      [day (if a && x.restraintsRequested then x.petitionServed.map (plusDays 15) else none)],
      [ok (a && x.exhausted && x.otherDisclosureSought)],
      [day (if a && x.otherDisclosureSought then x.petitionServed.map (plusDays 15) else none)],
      [ok (a && x.courtPending)],
      [ok (a && x.courtPending)],
      [day w.1, day w.2],
      [day w.1, day w.2],
      [day (if x.finalOrder.isSome then w.2 else none)],
      [countIf x.finalOrder.isSome x.courtDays],
      [day (if d then w.2 else none)]],
     List.replicate 4 [day (if d && x.additionalDelayApproved then w.2 else none)],
     [[ok (a && (pauseRuling x || specifiedRuling x))],
      [ok (a && pauseRuling x)],
      [ok (a && specifiedRuling x)],
      [ok (a && specifiedRuling x && x.subject == .planMethod)],
      [ok (a && specifiedRuling x && x.subject == .period)],
      [ok (a && specifiedRuling x && x.subject == .method)],
      [ok (a && specifiedRuling x && x.subject == .partnerYear)],
      [ok (a && specifiedRuling x && x.specificWrittenRequest)]],
     List.replicate 5 [ok o],
     [[countIf (o && x.referenceValue && !x.archive1939) 1],
      [countIf (o && !x.referenceValue && x.issued.stamp ≥ 19670705) 2],
      [countIf (o && x.referenceValue && x.archive1939) 3],
      [countIf (o && !x.referenceValue && x.issued.stamp < 19670705 && x.specificWrittenRequest) 4],
      [day (if o then rulingChallenge x else none)],
      [ok o]],
     List.replicate 3 [ok (a && m)],
     [[ok (a && m && x.counsel == .interpretation)],
      [ok (a && m && x.counsel == .position)],
      [ok (a && m && x.counsel == .related)],
      [ok (a && m)],
      [ok (a && m && x.counsel == .added)],
      [ok (a && m)],
      [ok (a && m)],
      [ok (a && m && x.foiaDeletion)],
      [ok (a && x.kind == .counselGeneral && !x.background)],
      [ok (a && x.kind == .counselGeneral && !x.background)],
      [day (if x.kind == .counselGeneral then w.2 else none)],
      [dateIf (a && x.kind == .counselSpecific) (plusDays 60 x.issued)],
      [ok (rulingBreach x)],
      [ok (a && x.failedDeletion)],
      [ok (a && x.failedProcedure)],
      [ok (rulingBreach x)],
      [val b (rulingAward x)],
      [val b (max 1000 x.actualDamage)],
      [val b x.suitCostsAndFees],
      [val a (rulingPrice x)],
      [val a x.duplication],
      [val (a && paperOnRequest x) x.searchAndRemoval],
      [val (a && x.publicReduction > 0) (rulingPrice x)],
      [ok a],
      [traceIf (a && !x.otherPrecedentRule) "Cannot use as precedent"],
      [ok (!a)],
      [ok x.privacy6104or5],
      [ok (!a)],
      [ok (olderRequests x && x.kind == .exempt)],
      [ok (olderRequests x && specifiedRuling x)],
      [ok (olderRequests x && x.kind == .letter)],
      [ok (x.background && !x.referenceValue && x.issued.stamp < 19670705)],
      [ok (x.kind == .specialPlan && x.issued.stamp < 19740902)],
      [checkIf a "Exclusive disclosure rules subject to Title 26 and discovery orders"]]]

inductive AccessToPublicFilesQuestion where
  | inspectingExempt (facts : ExemptionRecord)
  | determinationDates (facts : WrittenRuling)
  deriving Repr, ToJson, FromJson

def accessToPublicFilesPlan : AccessToPublicFilesQuestion → Plan TradeEffect
  | .inspectingExempt x => ⟨"US:6104",inspectingExemptRows x⟩
  | .determinationDates x => ⟨"US:6110",determinationDatesRows x⟩

abbrev accessToPublicFilesRule := readPlan accessToPublicFilesPlan
theorem accessToPublicFiles_cases (k : String) (x : AccessToPublicFilesQuestion) (v : Judgments TradeEffect) :
    resolve (accessToPublicFilesRule k) x = some v ↔ permits (accessToPublicFilesRule k) x v :=
  prescribed_effect _ _ _

def accessToPublicFilesAnswer (x : AccessToPublicFilesQuestion) :=
  some (match x with
    | .inspectingExempt q => inspectingExemptValue q
    | .determinationDates q => determinationDatesValue q)

def accessToPublicFilesCalcRule (k : String) (x : AccessToPublicFilesQuestion) : Option (Resolution PublicAccess) := do
  let ok : Bool := match x with
    | .inspectingExempt _ => k == "US:6104"
    | .determinationDates _ => k == "US:6110"
  guard ok
  let r ← accessToPublicFilesAnswer x
  return .onlyWhen true r r

theorem accessToPublicFilesCalc_exact (k : String) (x : AccessToPublicFilesQuestion) (r : PublicAccess) :
    resolve (accessToPublicFilesCalcRule k) x = some r ↔ permits (accessToPublicFilesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
