import TaxLaw.CheckCorporateMainStreet
import TaxLaw.CheckCorporateSeparateDuties
import TaxLaw.RetailHiringReservations
import TaxLaw.CorporateGiftsAndRemainders

/-! Conditional consequences of printed cross-references. The paired readings
    are both returned when they differ. Neither choice is made by the caller. -/
namespace TaxLaw.CheckCorporate.ReservationData
open Lean StatutoryCheck
open California (Date)
open StateProcedureLaw (HiringApplicant)
open StateCreditLaw (ReservationQueue initialWindow requestFace shopPool)

inductive Purpose where
  | reservation | personalCredit | companyCredit
  deriving Repr, ToJson, FromJson, DecidableEq

inductive SalesRecord where
  | other
  | qualifiedEmployerAssignmentAndSalesElection
  | qualifiedEmployerSalesAmountClaimed
  | convertedEntityAssignmentAndSalesElection
  | convertedEntitySalesAmountClaimed
  deriving Repr, ToJson, FromJson, DecidableEq

/-- One item in the direction CDTFA → FTB. A purpose belongs to an agency's
    list only when that agency deems this item necessary for that purpose. -/
structure Information where
  providedByApplicantUnderC : Bool
  salesRecord : SalesRecord
  necessaryToCDTFA : List Purpose
  necessaryToFTB : List Purpose
  suppliedByEDDUnder69029h1 : Bool
  requestedByFTB : Bool
  necessaryForIncomeCreditAdministrationAndEnforcement : Bool
  deriving Repr, ToJson, FromJson

def both (x : Information) (p : Purpose) :=
  x.necessaryToCDTFA.contains p && x.necessaryToFTB.contains p

def salesDuty (later : Bool) : SalesRecord → Bool
  | .other => false
  | .qualifiedEmployerAssignmentAndSalesElection | .qualifiedEmployerSalesAmountClaimed => true
  | .convertedEntityAssignmentAndSalesElection | .convertedEntitySalesAmountClaimed => later

def common (later : Bool) (x : Information) :=
  x.providedByApplicantUnderC || both x .reservation || both x .personalCredit ||
    salesDuty later x.salesRecord

def optionalEDD (later : Bool) (x : Information) :=
  later && x.suppliedByEDDUnder69029h1 && x.requestedByFTB &&
    x.necessaryForIncomeCreditAdministrationAndEnforcement

inductive Access where
  | mustProvideToFTBInAgreedForm
  | mayShareEDDRecordOnRequest
  | authorityNotEstablishedHere
  deriving Repr, ToJson, DecidableEq

def access (later substituted : Bool) (x : Information) : Access :=
  if common later x || (substituted && both x .companyCredit) then .mustProvideToFTBInAgreedForm
  else if optionalEDD later x then .mayShareEDDRecordOnRequest
  else .authorityNotEstablishedHere

def Joint (x : Information) (p : Purpose) :=
  p ∈ x.necessaryToFTB ∧ p ∈ x.necessaryToCDTFA

def IndependentDuty (later : Bool) (x : Information) :=
  x.providedByApplicantUnderC ∨ Joint x .reservation ∨ Joint x .personalCredit ∨
    x.salesRecord = .qualifiedEmployerAssignmentAndSalesElection ∨
    x.salesRecord = .qualifiedEmployerSalesAmountClaimed ∨
    (later ∧ (x.salesRecord = .convertedEntityAssignmentAndSalesElection ∨
      x.salesRecord = .convertedEntitySalesAmountClaimed))

theorem two_agencies (x : Information) (p : Purpose) : both x p ↔ Joint x p := by
  simp [both, Joint, and_comm]

theorem independent_basis (later : Bool) (x : Information) :
    common later x ↔ IndependentDuty later x := by
  simp only [common,IndependentDuty,←two_agencies]
  cases x.salesRecord <;> simp [salesDuty,or_assoc]

def SharingLaw (later substituted : Bool) (x : Information) (a : Access) :=
  let duty := IndependentDuty later x ∨ (substituted ∧ Joint x .companyCredit)
  let permission := later ∧ x.requestedByFTB ∧ x.suppliedByEDDUnder69029h1 ∧
    x.necessaryForIncomeCreditAdministrationAndEnforcement
  match a with
  | .mustProvideToFTBInAgreedForm => duty
  | .mayShareEDDRecordOnRequest => ¬duty ∧ permission
  | .authorityNotEstablishedHere => ¬duty ∧ ¬permission

theorem scope_of_duty (later substituted : Bool) (x : Information) (v : Access) :
    access later substituted x = v ↔ SharingLaw later substituted x v := by
  simp only [SharingLaw,←independent_basis,←two_agencies]
  cases v <;> simp [access,optionalEDD] <;> grind

theorem exactly_when_citation_matters (later : Bool) (x : Information) :
    access later false x ≠ access later true x ↔
      Joint x .companyCredit ∧ ¬IndependentDuty later x := by
  simp only [←independent_basis,←two_agencies,access]
  cases common later x <;> cases both x .companyCredit <;> cases optionalEDD later x <;> simp

structure Forwarding where
  printedSection : Nat
  printedAuthority : Access
  candidateSection : Nat
  ifCourtOrAgencyAcceptsCandidate : Access
  deriving Repr, ToJson, DecidableEq

def forwarding (later : Bool) (x : Information) : Forwarding :=
  ⟨if later then 23268 else 23267, access later false x,
   if later then 23628 else 23627, access later true x⟩

def Readings (later : Bool) (x : Information) (v : Forwarding) :=
  v.printedSection = (if later then 23268 else 23267) ∧
  SharingLaw later false x v.printedAuthority ∧
  v.candidateSection = (if later then 23628 else 23627) ∧
  SharingLaw later true x v.ifCourtOrAgencyAcceptsCandidate

def disclose (later : Bool) (x : Information) :=
  let v := forwarding later x
  assess true (v.printedAuthority != v.ifCourtOrAgencyAcceptsCandidate) v

def DisclosureLaw (later : Bool) (x : Information) (y : Outcome Forwarding) :=
  Determination True (Joint x .companyCredit ∧ ¬IndependentDuty later x) (Readings later x) y

theorem disclosures_agree (later : Bool) (x : Information) (y : Outcome Forwarding) :
    disclose later x = y ↔ DisclosureLaw later x y := by
  apply determines (by simp) _ _
  · simp [forwarding,exactly_when_citation_matters]
  · intro v
    cases v
    simp only [forwarding, Readings, Forwarding.mk.injEq, ←scope_of_duty]; grind

def companyOnly : Information := ⟨false,.other,[.companyCredit],[.companyCredit],false,false,false⟩

theorem uncertainty_is_local :
    disclose false companyOnly =
      .special ⟨23267,.authorityNotEstablishedHere,23627,.mustProvideToFTBInAgreedForm⟩ ∧
    disclose true {companyOnly with suppliedByEDDUnder69029h1 := true, requestedByFTB := true,
                                     necessaryForIncomeCreditAdministrationAndEnforcement := true} =
      .special ⟨23268,.mayShareEDDRecordOnRequest,23628,.mustProvideToFTBInAgreedForm⟩ ∧
    disclose true {companyOnly with providedByApplicantUnderC := true} =
      .ordinary ⟨23268,.mustProvideToFTBInAgreedForm,23628,.mustProvideToFTBInAgreedForm⟩ ∧
    access true false {companyOnly with salesRecord := .convertedEntitySalesAmountClaimed} =
      .mustProvideToFTBInAgreedForm ∧
    access true true {companyOnly with necessaryToFTB := []} = .authorityNotEstablishedHere := by decide

/-- The first CDTFA application required the EDD employer account number
    as additional information. Round two states the requirement in (c)(4). -/
def reservationFacts (later : Bool) (p : HiringApplicant) : ReservationQueue :=
  let q := StateProcedureLaw.reservationFacts later p
  {q with completeQualifiedRequest := q.completeQualifiedRequest && p.validStateEmployerNumber}

def Submitted (later : Bool) (p : HiringApplicant) :=
  let prior := StateProcedureLaw.priorRoundReduction p.priorRound
  ¬p.combinedReportRequiredOrAuthorized ∧ p.prescribedSubmissionWithOtherRequiredData ∧
  p.reportedGrowthThousandths.isSome ∧ p.venue ≠ .missing ∧ p.validStateEmployerNumber ∧
  if later then
    p.headCountPrecedingDecember31 ≤ 500 ∧ StateCreditLaw.twentyBelow p.receiptsFor2021 ∧
    (p.venue = .sales → p.activeSellerOrUsePermitWithNumber) ∧
    prior ≤ 100000 ∧ prior ≤ p.aggregate2020AllocatedOrStillRequired ∧
    p.aggregate2020AllocatedOrStillRequired ≤ 100000000
  else
    p.headCountPrecedingDecember31 ≤ 100 ∧ p.secondQuarter2019And2020.1 > 0 ∧
    p.secondQuarter2019And2020.1 ≥ 2*p.secondQuarter2019And2020.2

theorem hiring_request (later : Bool) (p : HiringApplicant) :
    (reservationFacts later p).completeQualifiedRequest ↔ Submitted later p := by
  cases later <;>
    simp [Submitted,reservationFacts,StateProcedureLaw.reservationFacts,StateProcedureLaw.qualifiedHiring,←StateCreditLaw.compare_books] <;> grind

def Slot (later : Bool) (p : HiringApplicant) (v : Nat × Nat) :=
  let q := reservationFacts later p
  Submitted later p ∧ p.received.valid ∧ ¬p.departmentClosedEarlier ∧ initialWindow later q ∧
  v.1 ≤ requestFace later q ∧ v.1 + p.reservedAheadInReceiptOrder ≤ shopPool later q ∧
  (v.1 = requestFace later q ∨ v.1 + p.reservedAheadInReceiptOrder = shopPool later q) ∧
  v.2 = (California.Statute.plusDays 30 p.received).stamp

theorem first_come (later : Bool) (p : HiringApplicant) (v : Nat × Nat) :
    StateCreditLaw.queue later (reservationFacts later p) = some v ↔ Slot later p v := by
  rw [StateCreditLaw.remaining_slot, hiring_request]
  unfold Slot
  simp only [reservationFacts,StateProcedureLaw.reservationFacts]; grind

structure Notice where
  maximumTentativeReservationDollars : Nat
  notifyBy : Nat
  totalAllocatedIfMaximumGranted : Nat
  availableIfMaximumGranted : Nat
  deriving Repr, ToJson, DecidableEq

def figures (later : Bool) (p : HiringApplicant) (v : Nat × Nat) : Notice :=
  let total := v.1 + p.reservedAheadInReceiptOrder
  ⟨v.1, v.2, total, shopPool later (reservationFacts later p) - total⟩

def allocation (later : Bool) (p : HiringApplicant) : Outcome Notice :=
  match StateCreditLaw.queue later (reservationFacts later p) with
  | some slot => .ordinary (figures later p slot)
  | none => .outside

def Initial (later : Bool) (p : HiringApplicant) (y : Outcome Notice) :=
  (∃ v, Slot later p v ∧ y = .ordinary (figures later p v)) ∨
  (¬(∃ v, Slot later p v) ∧ y = .outside)

theorem original_amount (later : Bool) (p : HiringApplicant) (y : Outcome Notice) :
    allocation later p = y ↔ Initial later p y := by
  simp only [allocation,Initial,←first_come]
  cases StateCreditLaw.queue later (reservationFacts later p) <;> simp [eq_comm]

theorem no_new_reservations (later : Bool) (p : HiringApplicant) (h : p.received.year = 2025) :
    allocation later p = .outside := by
  have closed : initialWindow later (reservationFacts later p) = false := by
    cases later <;> simp [initialWindow,reservationFacts,StateProcedureLaw.reservationFacts,Date.stamp,h] <;> omega
  simp [allocation,StateCreditLaw.queue,closed]

/-- (e)(8)(A) calls the application one under (a), which supplies
    definitions. Report the offer conditional on the (b)–(d) application. -/
structure Release where
  original : HiringApplicant
  releasedOn : Date
  availableAfterEarlierApplicants : Nat
  changedForm : Bool
  operationsContinued : Bool
  deriving Repr, ToJson, FromJson

def onWaitlist (r : Release) :=
  let q := reservationFacts true r.original
  q.received.valid && q.stillOpenAtReceipt && q.completeQualifiedRequest && initialWindow true q &&
    q.earlierReservations == shopPool true q && requestFace true q > 0 &&
    (!r.changedForm || r.operationsContinued) && r.releasedOn.valid &&
    r.releasedOn.stamp ≥ 20211201 && r.releasedOn.stamp < 20220401 &&
    r.availableAfterEarlierApplicants > 0 && r.availableAfterEarlierApplicants ≤ shopPool true q

def Waiting (r : Release) :=
  let q := reservationFacts true r.original
  Submitted true r.original ∧ q.received.valid ∧ q.stillOpenAtReceipt ∧ initialWindow true q ∧
  shopPool true q = q.earlierReservations ∧ requestFace true q ≠ 0 ∧
  (r.changedForm → r.operationsContinued) ∧ r.releasedOn.valid ∧
  20211201 ≤ r.releasedOn.stamp ∧ 20220401 > r.releasedOn.stamp ∧
  r.availableAfterEarlierApplicants ≠ 0 ∧ r.availableAfterEarlierApplicants ≤ shopPool true q

theorem returned_reservations (r : Release) : onWaitlist r ↔ Waiting r := by
  simp [onWaitlist,Waiting,←hiring_request]; grind

structure FollowUp where
  asOf : Date
  informationRequested : Option Date
  completedByAsOf : Option Date
  clericalError : Bool
  employerRequestedReduction : Bool
  deriving Repr, ToJson, FromJson

def documented (x : FollowUp) :=
  x.asOf.valid && 20211101 ≤ x.asOf.stamp && x.asOf.year ≤ 2025 &&
    match x.informationRequested with
    | none => x.completedByAsOf.isNone
    | some d => d.valid && 20211101 ≤ d.stamp && d.stamp ≤ x.asOf.stamp &&
        (x.completedByAsOf.isNone || x.completedByAsOf.any
          (fun t => t.valid && d.stamp ≤ t.stamp && t.stamp ≤ x.asOf.stamp))

def pastDeadline (x : FollowUp) :=
  x.informationRequested.any fun d =>
    let endDate := (California.Statute.plusDays 15 d).stamp
    endDate < x.asOf.stamp && !x.completedByAsOf.any (fun t => t.stamp ≤ endDate)

def Missed (x : FollowUp) :=
  ∃ d, x.informationRequested = some d ∧
    (California.Statute.plusDays 15 d).stamp < x.asOf.stamp ∧
    ∀ t, x.completedByAsOf = some t → t.stamp > (California.Statute.plusDays 15 d).stamp

theorem fifteen_calendar_days (x : FollowUp) : pastDeadline x ↔ Missed x := by
  simp only [pastDeadline,Missed]
  cases x.informationRequested <;> cases x.completedByAsOf <;> simp

inductive PermitAtDecision where
  | active | suspended | revoked | canceled | closed
  deriving Repr, ToJson, FromJson, DecidableEq

def canRevise (later : Bool) (p : HiringApplicant) (atDate : Date) (permit : PermitAtDecision) :=
  let q := reservationFacts true p
  later && q.received.valid && initialWindow true q && q.stillOpenAtReceipt &&
    q.completeQualifiedRequest && p.venue == .sales && permit != .active && atDate.valid &&
    q.received.stamp ≤ atDate.stamp && atDate.stamp ≤ 20220330

def Revision (later : Bool) (p : HiringApplicant) (date : Date) (s : PermitAtDecision) :=
  later ∧ Submitted true p ∧ ¬p.departmentClosedEarlier ∧ p.received.valid ∧
  initialWindow true (reservationFacts true p) ∧ p.venue = .sales ∧
  (s = .suspended ∨ s = .revoked ∨ s = .canceled ∨ s = .closed) ∧
  date.valid ∧ date.stamp ≥ p.received.stamp ∧ date.stamp < 20220331

theorem agency_window (later : Bool) (p : HiringApplicant) (day : Date) (s : PermitAtDecision) :
    canRevise later p day s ↔ Revision later p day s := by
  simp only [canRevise,Revision,←hiring_request,Bool.and_eq_true]
  have stamp : (reservationFacts true p).received = p.received := rfl
  have gate : (reservationFacts true p).stillOpenAtReceipt = !p.departmentClosedEarlier := rfl
  cases s <;> simp [stamp,gate] <;> grind

inductive ReviewIssue where
  | dateOfReceipt | timeOfReceipt | creditAmount | eligibility | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Answer where
  | administrativeAndJudicialReviewBarred
  | disclosure (paired : Forwarding)
  | initialOffer (notice : Notice)
  | offerCeilingIfBCApplicationAcceptedUnderE8 (dollars : Nat)
  | CDTFAAloneMayReplaceSalesWithIncome
  | reservationReview (mustCancelOrReduce mayReduceForErrorOrRequest : Bool)
  | emergencyRuleSecondAnniversary (stamp : Nat)
  | account (balance : MainStreet.Result)
  deriving Repr, ToJson, DecidableEq

inductive Question where
  | reviewOfCDTFADetermination (issue : ReviewIssue)
  | fromCDTFAToFTB (item : Information)
  | application (original : HiringApplicant)
  | waitlist (release : Release)
  | changeToIncome (original : HiringApplicant) (decisionDate : Date) (permit : PermitAtDecision)
  | reductionOfExistingReservation (review : FollowUp)
  | emergencyProcedure (adoptedUnderGov11340 : Date)
  | account2025 (corporate : Bool) (facts : MainStreet.Facts)
  deriving Repr, ToJson, FromJson

def start (later : Bool) := if later then 20210716 else 20200909
def dates := "核实预约补件通知、全部资料提交日和审查日"
def offerLimit (r : Release) := requestFace true (reservationFacts true r.original)

def compute (later : Bool) : Question → Outcome Answer
  | .reviewOfCDTFADetermination issue => assess (issue == .dateOfReceipt || issue == .timeOfReceipt)
      false .administrativeAndJudicialReviewBarred
  | .fromCDTFAToFTB x => identified Answer.disclosure (disclose later x)
  | .application p => identified Answer.initialOffer (allocation later p)
  | .waitlist r => assess (later && onWaitlist r) true
      (.offerCeilingIfBCApplicationAcceptedUnderE8 (min (offerLimit r) r.availableAfterEarlierApplicants))
  | .changeToIncome p day permit =>
      assess (canRevise later p day permit) true .CDTFAAloneMayReplaceSalesWithIncome
  | .reductionOfExistingReservation x =>
      if later then requireFacts (documented x) dates (.ordinary <|
        .reservationReview (pastDeadline x) (x.clericalError || x.employerRequestedReduction))
      else .outside
  | .emergencyProcedure day => assess (day.valid && start later ≤ day.stamp && day.year ≤ 2025) false
      (.emergencyRuleSecondAnniversary (Procedure.months day 24).stamp)
  | .account2025 co f =>
      if later = MainStreet.second f.employer.employment then identified Answer.account (MainStreet.run co f)
      else .outside

def Offer (r : Release) : Answer → Prop
  | .offerCeilingIfBCApplicationAcceptedUnderE8 amount =>
      amount ≤ offerLimit r ∧ amount ≤ r.availableAfterEarlierApplicants ∧
        (amount = offerLimit r ∨ amount = r.availableAfterEarlierApplicants)
  | _ => False

def Statute (later : Bool) (q : Question) (y : Outcome Answer) : Prop :=
  match q with
  | .reviewOfCDTFADetermination issue =>
      Determination (issue = .dateOfReceipt ∨ issue = .timeOfReceipt) False
        (· = .administrativeAndJudicialReviewBarred) y
  | .fromCDTFAToFTB x => Assigned Answer.disclosure (DisclosureLaw later x) y
  | .application p => Assigned Answer.initialOffer (Initial later p) y
  | .waitlist r => Determination (later ∧ Waiting r) True (Offer r) y
  | .changeToIncome p day permit =>
      Determination (Revision later p day permit) True (· = .CDTFAAloneMayReplaceSalesWithIncome) y
  | .reductionOfExistingReservation x =>
      if later then Supported (documented x) dates
        (∃ mandatory discretionary, y = .ordinary (.reservationReview mandatory discretionary) ∧
           (mandatory ↔ Missed x) ∧ (discretionary ↔ x.clericalError ∨ x.employerRequestedReduction)) y
      else y = .outside
  | .emergencyProcedure day => Determination ((day.valid ∧ start later ≤ day.stamp) ∧ day.year ≤ 2025) False
      (· = .emergencyRuleSecondAnniversary (Procedure.months day 24).stamp) y
  | .account2025 co f => if later = MainStreet.second f.employer.employment then
      Assigned Answer.account (MainStreet.Law co f) y else y = .outside

theorem agrees (later : Bool) (q : Question) (y : Outcome Answer) :
    compute later q = y ↔ Statute later q y := by
  cases q with
  | reviewOfCDTFADetermination issue => exact determines (by simp) (by simp) (fun _ => eq_comm) y
  | fromCDTFAToFTB x => exact assigned (disclosures_agree later x) Answer.disclosure y
  | application p => exact assigned (original_amount later p) Answer.initialOffer y
  | waitlist r =>
    apply determines (by simp [returned_reservations]) (by simp)
    intro v
    cases v <;> simp [Offer]
    omega
  | changeToIncome p day permit =>
    exact determines (agency_window later p day permit) (by simp) (fun _ => eq_comm) y
  | reductionOfExistingReservation x =>
    simp only [compute,Statute]
    split
    · apply supported Iff.rfl
      constructor
      · rintro rfl
        exact ⟨_,_,rfl,fifteen_calendar_days x,by simp⟩
      · rintro ⟨m,d,rfl,h,g⟩
        have hm : m = pastDeadline x := Bool.eq_iff_iff.mpr (h.trans (fifteen_calendar_days x).symm)
        have hd : d = (x.clericalError || x.employerRequestedReduction) := by grind
        rw [hm,hd]
    · exact eq_comm
  | emergencyProcedure day => exact determines (by simp) (by simp) (fun _ => eq_comm) y
  | account2025 co f =>
    simp only [compute,Statute]
    split
    · exact assigned (MainStreet.accounts_agree co f) Answer.account y
    · exact eq_comm

def regime (later : Bool) := rule (Statute later) (compute later) (agrees later) (.fromCDTFAToFTB companyOnly)

theorem release_and_revision_expire_separately :
    let a := (StateProcedureLaw.shopReservation true).applicant
    let waiting : Release := ⟨{a with reservedAheadInReceiptOrder := 80000000},⟨2022,3,31⟩,2500,true,true⟩
    compute true (.waitlist waiting) = .special (.offerCeilingIfBCApplicationAcceptedUnderE8 2500) ∧
    compute true (.waitlist {waiting with releasedOn := ⟨2022,4,1⟩}) = .outside ∧
    compute true (.changeToIncome a ⟨2022,3,30⟩ .closed) = .special .CDTFAAloneMayReplaceSalesWithIncome ∧
    compute true (.changeToIncome a ⟨2022,3,31⟩ .closed) = .outside := by decide +kernel

theorem receipt_time_only (later : Bool) :
    compute later (.reviewOfCDTFADetermination .timeOfReceipt) = .ordinary .administrativeAndJudicialReviewBarred ∧
    compute later (.reviewOfCDTFADetermination .eligibility) = .outside := ⟨rfl,rfl⟩

theorem verification_then_balance :
    let request : FollowUp := ⟨⟨2025,3,6⟩,some ⟨2025,2,18⟩,some ⟨2025,3,5⟩,true,false⟩
    compute true (.reductionOfExistingReservation request) = .ordinary (.reservationReview false true) ∧
    compute true (.reductionOfExistingReservation {request with completedByAsOf := some ⟨2025,3,6⟩}) =
      .ordinary (.reservationReview true true) ∧
    compute true (.account2025 true (MainStreet.exampleBook true)) =
      .ordinary (.account (.income 241 21000 7000 ⟨4000,0,6,⟨2000,4000,0⟩⟩)) := by decide +kernel

end TaxLaw.CheckCorporate.ReservationData

namespace TaxLaw.CheckCorporate.ConservationGift
open Lean StatutoryCheck
open Charity (Organization donee)

def categoryAB : Organization → Bool
  | .government .. | .charity .. => true
  | _ => false

/-- Only §24359(a) and (b) supply §24357.7(b)(1). (c) and (d)
    can satisfy the general gift test but do not supply this test. -/
def directAB (o : Organization) := categoryAB o && donee true false o

/-- The additional domestic-use condition on a corporate gift to a trust,
    chest, fund or foundation is tested separately when computing the ceiling. -/
def NamedInAB : Organization → Prop
  | .government publicPurpose => publicPurpose
  | .charity domestic purposes noInurement lobbying noCampaign .. =>
      domestic ∧ purposes ∧ noInurement ∧ lobbying ∧ noCampaign
  | _ => False

theorem named_ab (o : Organization) : directAB o ↔ NamedInAB o := by
  cases o <;> simp [directAB,categoryAB,donee,NamedInAB,and_assoc]

inductive Control where
  | notControlledByEitherClass
  | controlledBy24359AB
  | controlledBy23701dAnd509a2
  deriving Repr, ToJson, FromJson, DecidableEq

structure Recipient where
  directCategory : Organization
  describedBy23701d : Bool
  publiclySupported509a2 : Bool
  supportingOrganization509a3 : Bool
  controller : Control
  deriving Repr, ToJson, FromJson

def evidenceOfOrganization (read23701d : Bool) (x : Recipient) :=
  directAB x.directCategory || (read23701d && x.describedBy23701d &&
    (x.publiclySupported509a2 ||
      (x.supportingOrganization509a3 && x.controller != .notControlledByEitherClass)))

def Additional (x : Recipient) :=
  x.describedBy23701d ∧
  (x.publiclySupported509a2 ∨
    (x.supportingOrganization509a3 ∧
      (x.controller = .controlledBy24359AB ∨ x.controller = .controlledBy23701dAnd509a2)))

def OrganizationShown (read23701d : Bool) (x : Recipient) :=
  NamedInAB x.directCategory ∨
    (read23701d ∧ Additional x)

theorem category_shown (o : Organization) : donee true true o ↔ AnnualTaxLaw.Eligible24359 o :=
  (AnnualTaxLaw.local_recipient o _).mp rfl

theorem organization_paths (substituted : Bool) (x : Recipient) :
    evidenceOfOrganization substituted x ↔ OrganizationShown substituted x := by
  simp only [evidenceOfOrganization, OrganizationShown, Additional, ←named_ab]
  cases x.controller <;> simp <;> grind

inductive Interest where
  | entire
  | entireExceptQualifiedMinerals
  | remainder (personalResidenceOrFarm : Bool)
  | useRestriction (grantedInPerpetuity : Bool)
  | otherPartialInterest (undividedPortionOfEntireInterest : Bool)
  deriving Repr, ToJson, FromJson, DecidableEq

def realInterest : Interest → Bool
  | .entire | .entireExceptQualifiedMinerals | .remainder _ => true
  | .useRestriction grantedForever => grantedForever
  | .otherPartialInterest _ => false

inductive ReservedMinerals where
  | none | subsurfaceOilGasOrOtherMinerals | rightOfAccess | subsurfaceAndAccess
  deriving Repr, ToJson, FromJson, DecidableEq

structure Protection where
  exclusivelyForConservation : Bool
  purposeProtectedInPerpetuityApartFromMinerals : Bool
  mineralInterestReserved : ReservedMinerals
  surfaceExtractionPossibleAtAnyTime : Bool
  estatesHaveBeenAndRemainSeparated : Bool
  surfaceMiningProbabilityNegligible : Bool
  deriving Repr, ToJson, FromJson

def permanent (r : Protection) :=
  r.exclusivelyForConservation && r.purposeProtectedInPerpetuityApartFromMinerals &&
    (r.mineralInterestReserved == .none || !r.surfaceExtractionPossibleAtAnyTime ||
      (r.estatesHaveBeenAndRemainSeparated && r.surfaceMiningProbabilityNegligible))

def Perpetual (r : Protection) :=
  r.exclusivelyForConservation ∧ r.purposeProtectedInPerpetuityApartFromMinerals ∧
    (r.mineralInterestReserved ≠ .none → r.surfaceExtractionPossibleAtAnyTime →
      r.estatesHaveBeenAndRemainSeparated ∧ r.surfaceMiningProbabilityNegligible)

theorem retained_rights (r : Protection) : permanent r ↔ Perpetual r := by
  simp [permanent, Perpetual]; grind

structure Site where
  nationalRegister : Bool
  buildingInRegisteredDistrictAtTransfer : Bool
  interiorCertificationAtTransfer : Bool
  buildingInRegisteredDistrictAtExtendedDueDate : Bool
  interiorCertificationAtExtendedDueDate : Bool
  deriving Repr, ToJson, FromJson

def district (s : Site) :=
  (s.buildingInRegisteredDistrictAtTransfer && s.interiorCertificationAtTransfer) ||
    (s.buildingInRegisteredDistrictAtExtendedDueDate && s.interiorCertificationAtExtendedDueDate)

structure LandUse where
  preservesForOutdoorRecreationOrEducationOfPublic : Bool
  protectsNaturalHabitatOrSimilarEcosystem : Bool
  preservesOpenSpace : Bool
  publicScenicEnjoyment : Bool
  clearlyDelineatedGovernmentPolicy : Bool
  significantPublicBenefit : Bool
  preservesImportantHistoricLand : Bool
  preservesStructure : Bool
  site : Site
  deriving Repr, ToJson, FromJson

/-- State (c)(3) places significant benefit in (B), and historic
    preservation in (C). Federal §170(h)(4)(A) groups them differently.
    Show the sensitivity independently of the donee citation. -/
def purpose (federalGrouping : Bool) (p : LandUse) :=
  let historic := p.preservesImportantHistoricLand ||
    (p.preservesStructure && (p.site.nationalRegister || district p.site))
  let scenic := p.preservesOpenSpace && p.publicScenicEnjoyment
  let policy := p.preservesOpenSpace && p.clearlyDelineatedGovernmentPolicy && p.significantPublicBenefit
  p.preservesForOutdoorRecreationOrEducationOfPublic || p.protectsNaturalHabitatOrSimilarEcosystem ||
    policy || (scenic && (!federalGrouping || p.significantPublicBenefit)) ||
    (historic && (federalGrouping || p.preservesOpenSpace))

def Purposes (parallelIRC : Bool) (p : LandUse) :=
  let historic := p.preservesImportantHistoricLand ∨
    (p.preservesStructure ∧ (p.site.nationalRegister ∨ district p.site))
  p.preservesForOutdoorRecreationOrEducationOfPublic ∨ p.protectsNaturalHabitatOrSimilarEcosystem ∨
  if parallelIRC then
    (p.preservesOpenSpace ∧ (p.publicScenicEnjoyment ∨ p.clearlyDelineatedGovernmentPolicy) ∧
      p.significantPublicBenefit) ∨ historic
  else
    p.preservesOpenSpace ∧ (p.publicScenicEnjoyment ∨
      (p.clearlyDelineatedGovernmentPolicy ∧ p.significantPublicBenefit) ∨ historic)

theorem purposes_shown (parallelIRC : Bool) (p : LandUse) :
    purpose parallelIRC p ↔ Purposes parallelIRC p := by
  cases parallelIRC <;> simp [purpose,Purposes] <;> grind

structure Exterior where
  preservesEntireExteriorIncludingHeight : Bool
  forbidsInconsistentChange : Bool
  bothPartiesCertifyQualifiedDoneeUnderPerjuryInWriting : Bool
  certificationCoversEnvironmentLandAndOpenSpace : Bool
  certifiesResourcesAndCommitmentToManageAndEnforce : Bool
  qualifiedAppraisalWithReturn : Bool
  entireExteriorPhotosWithReturn : Bool
  allDevelopmentRestrictionsWithReturn : Bool
  deriving Repr, ToJson, FromJson

def exteriorConditions (s : Site) (e : Option Exterior) :=
  !district s || e.isNone || e.any (fun d =>
    d.preservesEntireExteriorIncludingHeight && d.forbidsInconsistentChange &&
    d.bothPartiesCertifyQualifiedDoneeUnderPerjuryInWriting &&
    d.certificationCoversEnvironmentLandAndOpenSpace && d.certifiesResourcesAndCommitmentToManageAndEnforce &&
    d.qualifiedAppraisalWithReturn && d.entireExteriorPhotosWithReturn && d.allDevelopmentRestrictionsWithReturn)

def HistoricFacade (s : Site) (e : Option Exterior) :=
  district s → ∀ f, e = some f →
    (f.preservesEntireExteriorIncludingHeight ∧ f.forbidsInconsistentChange) ∧
    (f.bothPartiesCertifyQualifiedDoneeUnderPerjuryInWriting ∧
      f.certificationCoversEnvironmentLandAndOpenSpace ∧ f.certifiesResourcesAndCommitmentToManageAndEnforce) ∧
    f.qualifiedAppraisalWithReturn ∧ f.entireExteriorPhotosWithReturn ∧ f.allDevelopmentRestrictionsWithReturn

theorem required_attachments (s : Site) (e : Option Exterior) :
    exteriorConditions s e ↔ HistoricFacade s e := by
  cases e <;> simp [exteriorConditions, HistoricFacade]; grind

/-- One direct real-property gift considered for the calendar-2025
    corporate return. No donation is counted in two taxable years. -/
structure Gift where
  transferredOn : California.Date
  accrualBasis : Bool
  boardAuthorizedDuring2025 : Bool
  electedOnFiling2025Return : Bool
  interest : Interest
  recipient : Recipient
  protection : Protection
  landUse : LandUse
  exteriorRestriction : Option Exterior
  fairMarketValueCents : Nat
  adjustedBasisAllocatedToDonatedInterestCents : Nat
  hypotheticalTrustAllowanceCents : Nat
  modifiedNetIncome24358Dollars : Int
  otherCurrentGiftsChargedToOrdinaryLimitCents : Nat
  deriving Repr, ToJson, FromJson

def conservation (x : Gift) (parallelIRC substituted : Bool) :=
  realInterest x.interest && evidenceOfOrganization substituted x.recipient &&
    purpose parallelIRC x.landUse && permanent x.protection &&
    exteriorConditions x.landUse.site x.exteriorRestriction

def Qualifies (x : Gift) (parallelIRC substituted : Bool) :=
  (x.interest = .entire ∨ x.interest = .entireExceptQualifiedMinerals ∨
    (∃ t, x.interest = .remainder t) ∨ x.interest = .useRestriction true) ∧
  OrganizationShown substituted x.recipient ∧ Purposes parallelIRC x.landUse ∧
    Perpetual x.protection ∧ HistoricFacade x.landUse.site x.exteriorRestriction

theorem qualify_if_complete (x : Gift) (parallelIRC substituted : Bool) :
    conservation x parallelIRC substituted ↔ Qualifies x parallelIRC substituted := by
  simp only [conservation,Qualifies,←organization_paths,←purposes_shown,←retained_rights,←required_attachments]
  cases x.interest <;> simp [realInterest, and_assoc]

def netValue (x : Gift) :=
  x.fairMarketValueCents - (x.fairMarketValueCents - x.adjustedBasisAllocatedToDonatedInterestCents)

def room (x : Gift) :=
  10*x.modifiedNetIncome24358Dollars.toNat - x.otherCurrentGiftsChargedToOrdinaryLimitCents

theorem appreciated_gift (x : Gift) :
    netValue x = min x.fairMarketValueCents x.adjustedBasisAllocatedToDonatedInterestCents := by
  unfold netValue; omega

def partialFacts (x : Gift) (exception : Bool) : Charity.Partial :=
  ⟨x.interest == .entire, x.interest == .remainder true,
    x.interest == .otherPartialInterest true, exception,
    x.hypotheticalTrustAllowanceCents,netValue x⟩

structure Projection where
  conservationExceptionEstablished : Bool
  ceilingUnderPartialInterestTestCents : Nat
  ceilingAlsoTestingSection24359Cents : Nat
  ceilingWithAnnualTenPercentLimitCents : Nat
  deriving Repr, ToJson, DecidableEq

def conditional (x : Gift) (parallelIRC substituted : Bool) : Projection :=
  let qualified := conservation x parallelIRC substituted
  let ceiling := Charity.partialAmount (partialFacts x qualified)
  let direct := if donee true true x.recipient.directCategory then ceiling else 0
  ⟨qualified,ceiling,direct,min direct (room x)⟩

def Independent (i : Interest) :=
  i = .entire ∨ i = .remainder true ∨ i = .otherPartialInterest true

def Bounds (x : Gift) (parallelIRC substituted : Bool) (v : Projection) :=
  let unrestricted := v.conservationExceptionEstablished ∨ Independent x.interest
  let amount := v.ceilingUnderPartialInterestTestCents
  (v.conservationExceptionEstablished ↔ Qualifies x parallelIRC substituted) ∧
  (unrestricted → amount = netValue x) ∧
  (¬unrestricted → amount = min x.hypotheticalTrustAllowanceCents (netValue x)) ∧
  (AnnualTaxLaw.Eligible24359 x.recipient.directCategory → v.ceilingAlsoTestingSection24359Cents = amount) ∧
  (¬AnnualTaxLaw.Eligible24359 x.recipient.directCategory → v.ceilingAlsoTestingSection24359Cents = 0) ∧
  v.ceilingWithAnnualTenPercentLimitCents = min (room x) v.ceilingAlsoTestingSection24359Cents

theorem apply_both_limits (x : Gift) (parallelIRC substituted : Bool) (v : Projection) :
    conditional x parallelIRC substituted = v ↔ Bounds x parallelIRC substituted v := by
  cases v
  simp only [Bounds,←qualify_if_complete,←category_shown,conditional,Projection.mk.injEq,
    Charity.partialAmount,Charity.exceptionalPart,partialFacts,Independent]
  grind

theorem exception_is_not_a_general_deduction (x : Gift) (a b : Bool)
    (h : ¬AnnualTaxLaw.Eligible24359 x.recipient.directCategory) :
    (conditional x a b).ceilingAlsoTestingSection24359Cents = 0 :=
  ((apply_both_limits x a b _).mp rfl).2.2.2.2.1 h

theorem other_exceptions_survive (x : Gift) (a b : Bool) (h : Independent x.interest) :
    (conditional x a b).ceilingUnderPartialInterestTestCents = netValue x :=
  ((apply_both_limits x a b _).mp rfl).2.1 (.inr h)

theorem independent_donee (x : Gift) (parallelIRC : Bool) (h : directAB x.recipient.directCategory) :
    conditional x parallelIRC true = conditional x parallelIRC false := by
  simp [conditional,conservation,evidenceOfOrganization,h]

/-- For a direct gift, qualification by the alternative reference matters
    to the current ceiling only when all other limits leave room. -/
theorem exactly_when_deduction_ceiling_increases (x : Gift) (grouping : Bool) :
    (conditional x grouping false).ceilingWithAnnualTenPercentLimitCents <
      (conditional x grouping true).ceilingWithAnnualTenPercentLimitCents ↔
    AnnualTaxLaw.Eligible24359 x.recipient.directCategory ∧
    ¬Qualifies x grouping false ∧ Qualifies x grouping true ∧ ¬Independent x.interest ∧
    x.hypotheticalTrustAllowanceCents < netValue x ∧ x.hypotheticalTrustAllowanceCents < room x := by
  have a := (apply_both_limits x grouping false _).mp rfl
  have b := (apply_both_limits x grouping true _).mp rfl
  simp only [Bounds] at a b
  by_cases g : AnnualTaxLaw.Eligible24359 x.recipient.directCategory
  · simp only [g, true_implies, not_true_eq_false, false_implies, true_and] at a b ⊢
    by_cases h : Independent x.interest
    · simp [h] at a b ⊢; grind
    · simp only [h, or_false, not_false_eq_true, true_and] at a b ⊢
      by_cases f : Qualifies x grouping false <;> by_cases t : Qualifies x grouping true <;>
        simp_all <;> omega
  · simp [g] at a b ⊢; grind

structure Readings where
  underPrintedClauses : Projection
  if23701dSubstituted : Projection
  ifPurposeGroupedAsIn170h4 : Projection
  ifBothAccepted : Projection
  deriving Repr, ToJson, DecidableEq

def project (x : Gift) : Readings :=
  ⟨conditional x false false, conditional x false true, conditional x true false, conditional x true true⟩

def changes (v : Readings) :=
  v.underPrintedClauses != v.if23701dSubstituted || v.underPrintedClauses != v.ifPurposeGroupedAsIn170h4 ||
    v.underPrintedClauses != v.ifBothAccepted

def ReadCharter (x : Gift) (v : Readings) :=
  Bounds x false false v.underPrintedClauses ∧ Bounds x false true v.if23701dSubstituted ∧
  Bounds x true false v.ifPurposeGroupedAsIn170h4 ∧ Bounds x true true v.ifBothAccepted

theorem four_projections (x : Gift) (v : Readings) : project x = v ↔ ReadCharter x v := by
  cases v; simp [project,ReadCharter, ←apply_both_limits]

def Disputed (x : Gift) :=
  ∃ a b v w, Bounds x false false v ∧ Bounds x a b w ∧ v ≠ w

theorem disagreement (x : Gift) : changes (project x) ↔ Disputed x := by
  simp [Disputed,←apply_both_limits,changes,project,Bool.exists_bool]; grind

def paymentYear (x : Gift) :=
  Charity.paid2025 x.transferredOn.stamp x.accrualBasis x.boardAuthorizedDuring2025 x.electedOnFiling2025Return

def Paid (x : Gift) :=
  let day := x.transferredOn.stamp
  (20250101 ≤ day ∧ day ≤ 20251231) ∨
    (20260101 ≤ day ∧ day ≤ 20260415 ∧ x.accrualBasis ∧ x.boardAuthorizedDuring2025 ∧ x.electedOnFiling2025Return)

theorem year_of_payment (x : Gift) : paymentYear x ↔ Paid x := by
  simp [paymentYear,Charity.paid2025,Paid]; grind

def sufficient (x : Gift) :=
  x.transferredOn.valid &&
    (x.interest != .entireExceptQualifiedMinerals || x.protection.mineralInterestReserved != .none)

def missing := "核实捐赠日及保留的地下矿产或进入权"

def compute (x : Gift) :=
  requireFacts (sufficient x) missing <|
    assess (paymentYear x) (changes (project x)) (project x)

def Statute (x : Gift) (y : Outcome Readings) :=
  Supported (sufficient x) missing
    (Determination (Paid x) (Disputed x) (ReadCharter x) y) y

theorem agrees (x : Gift) (y : Outcome Readings) : compute x = y ↔ Statute x y := by
  exact supported Iff.rfl (determines (year_of_payment x) (disagreement x) (four_projections x) y)

def dedication : Gift :=
  ⟨⟨2025,6,12⟩,false,false,false,.useRestriction true,
   ⟨.charity false true true true true false false,true,true,false,.notControlledByEitherClass⟩,
   ⟨true,true,.none,false,false,false⟩,⟨true,false,false,false,false,false,false,false,
     ⟨false,false,false,false,false⟩⟩,none,990000,880000,0,60000,40000⟩

def regime := rule Statute compute agrees dedication

theorem donation_and_recipient_are_separate :
    compute dedication = .special ⟨⟨false,0,0,0⟩,⟨true,880000,0,0⟩,⟨false,0,0,0⟩,⟨true,880000,0,0⟩⟩ ∧
    conditional {dedication with recipient := ⟨.government true,false,false,false,.notControlledByEitherClass⟩}
      false false = ⟨true,880000,880000,560000⟩ ∧
    evidenceOfOrganization true ⟨.disqualified,true,false,true,.notControlledByEitherClass⟩ = false ∧
    evidenceOfOrganization true ⟨.disqualified,true,false,true,.controlledBy24359AB⟩ = true := by decide +kernel

theorem year_end_and_use :
    let deferred := { dedication with
      transferredOn := ⟨2026,4,15⟩
      accrualBasis := true
      boardAuthorizedDuring2025 := true
      electedOnFiling2025Return := true }
    let domesticTrust := Organization.charity true true true true true true false
    paymentYear deferred = true ∧
    paymentYear {deferred with transferredOn := ⟨2026,4,16⟩} = false ∧
    directAB domesticTrust = true ∧ donee true true domesticTrust = false := by decide +kernel

theorem exterior_and_protected_purpose :
    let districtBuilding : Site := ⟨false,false,false,true,true⟩
    let forms : Exterior := ⟨true,true,true,true,true,true,false,true⟩
    let historical : LandUse := ⟨false,false,false,false,false,false,false,true,districtBuilding⟩
    let scenic := {historical with preservesStructure := false, preservesOpenSpace := true, publicScenicEnjoyment := true}
    exteriorConditions districtBuilding (some forms) = false ∧
    exteriorConditions districtBuilding (some {forms with entireExteriorPhotosWithReturn := true}) = true ∧
    exteriorConditions ⟨true,false,false,false,false⟩ (some forms) = true ∧
    purpose false historical = false ∧ purpose true historical = true ∧
    purpose false scenic = true ∧ purpose true scenic = false ∧
    (conditional {dedication with
        recipient := ⟨.government true,false,false,false,.notControlledByEitherClass⟩
        landUse := scenic} false false).ceilingWithAnnualTenPercentLimitCents = 560000 ∧
    (conditional {dedication with
        recipient := ⟨.government true,false,false,false,.notControlledByEitherClass⟩
        landUse := scenic} true false).ceilingWithAnnualTenPercentLimitCents = 0 ∧
    permanent ⟨true,true,.rightOfAccess,true,false,true⟩ = false ∧
    permanent ⟨true,true,.rightOfAccess,true,true,true⟩ = true := by decide +kernel

end TaxLaw.CheckCorporate.ConservationGift
