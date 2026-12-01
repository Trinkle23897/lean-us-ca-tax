import TaxLaw.ReviewFederalBasics
import TaxLaw.OversightAndDisputeCalendar

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (BoardAction boardNominated boardWorker agencyMeeting)

inductive BoardEmployment where
  | temporary (daysEstimatedPer365 : Nat)
  | otherStatutorySpecial
  | regular
  deriving Repr, ToJson, FromJson

def specialAppointee (b : BoardAction) (e : BoardEmployment) : Bool :=
  boardNominated b &&
    match e with
    | .temporary days => days ≤ 130
    | .otherStatutorySpecial => true
    | .regular => false

inductive BoardForum where
  | boardOrIrs
  | treasury (revenueLawOrIrsManagementOrOperations : Bool)
  | justice (litigation : Bool) (boardIrsOrCoveredTreasuryMatter : Bool)
  | other
  deriving Repr, ToJson, FromJson

def speciallyRestricted : BoardForum → Bool
  | .boardOrIrs => true
  | .treasury involved => involved
  | .justice lawsuit involved => lawsuit && involved
  | .other => false

inductive LaborAuthority where
  | federal71 | postal1004or12 | tva3 | foreignService10 | otherFederalOrDcLaborLaw
  deriving Repr, ToJson, FromJson

structure EmployeeAssociation where
  nonprofitEmployeeOrganization : Bool
  membership : Nat
  currentUsOrDcEmployeesOfficersSpousesOrDependentChildren : Nat
  partyToProceeding : Bool
  federalGrantContractOrAgreementForDisbursement : Bool
  deriving Repr, ToJson, FromJson

def associationException (q : EmployeeAssociation) :=
  let members := q.currentUsOrDcEmployeesOfficersSpousesOrDependentChildren
  q.nonprofitEmployeeOrganization && members ≤ q.membership && 2*members > q.membership &&
    !q.partyToProceeding && !q.federalGrantContractOrAgreementForDisbursement

structure BoardRepresentation where
  board : BoardAction
  currentAppointee : Bool
  employment : BoardEmployment
  forum : BoardForum
  representsAnother : Bool
  properOfficialDuties : Bool := false
  paid : Bool := false
  particularMatterWithSpecificParties : Bool := false
  usPartyOrDirectSubstantialInterest : Bool := false
  agentOrAttorneyBeforeUsTribunalAgencyOrOfficer : Bool := false
  asAgentOrAttorneyProsecutesUsClaim : Bool := false
  personalSubstantialParticipation : Bool := false
  pendingInOwnAgency : Bool := false
  daysInAgencyLast365 : Nat := 0
  consistentWithFaithfulPerformance : Bool := false
  representingSubjectInPersonnelProceeding : Bool := false
  employeeGroup : Option EmployeeAssociation := none
  groupMatterIsUsOrDcClaim : Bool := false
  representingParentChildSpouseOrAsPersonalFiduciary : Bool := false
  officialResponsibilityForMatter : Bool := false
  appointingOfficialApproved : Bool := false
  usGrantOrContractPerformance : Bool := false
  agencyHeadNationalInterestCertificateWritten : Bool := false
  certificatePublishedInFederalRegister : Bool := false
  swornTestimonyOrStatementRequiredUnderPerjuryOrContempt : Bool := false
  laborAuthorityExercised : Option LaborAuthority := none
  deriving Repr, ToJson, FromJson

def limitedToSpecificParties (q : BoardRepresentation) :=
  q.particularMatterWithSpecificParties &&
    (q.personalSubstantialParticipation || (q.pendingInOwnAgency && q.daysInAgencyLast365 > 60))

def exception205 (x : BoardRepresentation) :=
  let group := x.employeeGroup.any associationException && !x.groupMatterIsUsOrDcClaim &&
    !x.asAgentOrAttorneyProsecutesUsClaim
  let unpaid := !x.paid && x.consistentWithFaithfulPerformance &&
    (x.representingSubjectInPersonnelProceeding || group)
  let family := x.representingParentChildSpouseOrAsPersonalFiduciary &&
    !x.personalSubstantialParticipation && !x.officialResponsibilityForMatter && x.appointingOfficialApproved
  let contract := x.usGrantOrContractPerformance && x.agencyHeadNationalInterestCertificateWritten &&
    x.certificatePublishedInFederalRegister
  unpaid || family || contract || x.swornTestimonyOrStatementRequiredUnderPerjuryOrContempt ||
    x.laborAuthorityExercised.isSome

def additionalBar (x : BoardRepresentation) :=
  x.currentAppointee && specialAppointee x.board x.employment && x.representsAnother &&
  !x.properOfficialDuties && speciallyRestricted x.forum && !exception205 x

def ethicsReview (x : BoardRepresentation) : Findings :=
  let special := x.currentAppointee && specialAppointee x.board x.employment
  let conduct := x.asAgentOrAttorneyProsecutesUsClaim ||
    (x.agentOrAttorneyBeforeUsTribunalAgencyOrOfficer && x.usPartyOrDirectSubstantialInterest)
  let covered := special && !x.properOfficialDuties && conduct && limitedToSpecificParties x
  [test "Current §7802(b)(1)(A) or (D) special Government employee" special,
   exceptWhen covered (exception205 x) (.barred "Specified representation or claim prosecution under 18 USC 205(a),(c) before any separate waiver"),
   whenTrue (additionalBar x) (.barred "Representation under §7802(b)(3)(C)(i)"),
   whenTrue (!special) (.reference "18 USC 205 for the person's actual status"),
   whenTrue (boardWorker x.board && x.board.nominationWaiver)
     (.missing "Written §7802(b)(3)(D) waiver terms submitted with nomination, if relied upon for a chapter 11 restriction")]

def boardExample : BoardRepresentation :=
  {board := agencyMeeting, currentAppointee := true, employment := .temporary 75,
   forum := .boardOrIrs, representsAnother := true,daysInAgencyLast365 := 35}

def boardRepresentation : Rule :=
  follow "Member, agency and matter, representation and §205(d)–(i) facts" ethicsReview boardExample

theorem broader_than_specific_party_rule :
    limitedToSpecificParties boardExample = false ∧ additionalBar boardExample = true ∧
    additionalBar {boardExample with forum := .treasury false} = false ∧
    additionalBar {boardExample with forum := .justice false true} = false ∧
    additionalBar {boardExample with forum := .justice true true,paid := true} = true :=
  by decide +kernel

theorem unpaid_employee_majority :
    let org : EmployeeAssociation := ⟨true,40,21,false,false⟩
    let q := {boardExample with consistentWithFaithfulPerformance := true,employeeGroup := some org}
    additionalBar q = false ∧ additionalBar {q with paid := true} = true ∧
    additionalBar {q with groupMatterIsUsOrDcClaim := true} = true ∧
    associationException ⟨true,40,20,false,false⟩ = false :=
  by decide +kernel

theorem agency_service_boundary :
    let q := {boardExample with particularMatterWithSpecificParties := true,pendingInOwnAgency := true}
    limitedToSpecificParties {q with daysInAgencyLast365 := 60} = false ∧
    limitedToSpecificParties {q with daysInAgencyLast365 := 61} = true ∧
    limitedToSpecificParties {q with daysInAgencyLast365 := 1,personalSubstantialParticipation := true} = true :=
  by decide +kernel

structure SharedCompensation where
  member : BoardAction
  currentAppointee : Bool
  employment : BoardEmployment
  federalInterestAndCoveredForum : Bool
  particularMatter : Bool
  sharedFromAnotherCents : Nat
  earnedPersonallyCents : Nat
  deriving Repr, ToJson, FromJson

def exemptShare (x : SharedCompensation) :=
  if x.currentAppointee && specialAppointee x.member x.employment &&
      x.federalInterestAndCoveredForum && x.particularMatter
  then x.sharedFromAnotherCents else 0

def sharedFees : Rule :=
  follow "Member status, matter, and separate amounts for another's and the member's own services"
    (fun x : SharedCompensation =>
      let exempt := exemptShare x
      [give (.units "Shared cents outside §203(a)(1) for the appointee and §203(a)(2) for the sharer" exempt),
       give (.units "Cents outside this sharing exception" (x.earnedPersonallyCents+x.sharedFromAnotherCents-exempt)),
       give (.reference "18 USC 203 including special employee scope and independent exceptions")])
    ⟨agencyMeeting,true,.temporary 90,true,true,18000,2500⟩

theorem personal_services_outside_sharing (x : SharedCompensation) (n : Nat) :
    exemptShare {x with earnedPersonallyCents := n} = exemptShare x ∧
    x.earnedPersonallyCents ≤ x.earnedPersonallyCents + x.sharedFromAnotherCents - exemptShare x := by
  constructor
  · rfl
  · unfold exemptShare
    split <;> omega

end TaxLaw.ReviewFederal
