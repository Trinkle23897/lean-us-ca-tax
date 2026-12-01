import TaxLaw.CheckCorporateSuspendedTaxpayer

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

/-- Security works on both applications and can postpone the filing
    prerequisite. Acceptance does not discharge or concede a debt. -/
inductive Protection where
  | absent | debtAssumption | bond | deposit | other
  deriving Repr,ToJson,FromJson,DecidableEq

structure Tender where
  form : Protection
  acceptedByFTBForLiability : Bool
  deriving Repr,ToJson,FromJson

def acceptedTender (t : Tender) := t.form != .absent && t.acceptedByFTBForLiability

def SecuredDebt (t : Tender) :=
  t.acceptedByFTBForLiability ∧ (t.form = .debtAssumption ∨ t.form = .bond ∨ t.form = .deposit ∨ t.form = .other)

theorem accepted_security (t : Tender) : acceptedTender t ↔ SecuredDebt t := by
  cases h : t.form <;> simp [acceptedTender,SecuredDebt,h]

inductive ApplicantKind where
  | shareholder | creditor | survivingBoard (supporting surviving : Nat) | officer | interestedOther | noInterest
  deriving Repr,ToJson,FromJson

def mayApply : ApplicantKind → Bool
  | .noInterest => false
  | .survivingBoard forIt surviving => forIt * 2 > surviving && forIt ≤ surviving
  | _ => true

def Standing : ApplicantKind → Prop
  | .shareholder | .creditor | .officer | .interestedOther => True
  | .survivingBoard n all => n ≤ all ∧ all - n < n
  | .noInterest => False

theorem surviving_majority (a : ApplicantKind) : mayApply a ↔ Standing a := by
  cases a <;> simp [mayApply,Standing]
  omega

inductive Endorsement where
  | corp201b | llc17701_08b | foreign2106b | foreign17708_05
  deriving Repr,ToJson,FromJson,DecidableEq

def nameCode (domestic llc : Bool) : Endorsement :=
  if domestic then (if llc then .llc17701_08b else .corp201b)
  else if llc then .foreign17708_05 else .foreign2106b

def NameProvision (d l : Bool) : Endorsement → Prop
  | .corp201b => d ∧ ¬l
  | .llc17701_08b => d ∧ l
  | .foreign2106b => ¬d ∧ ¬l
  | .foreign17708_05 => ¬d ∧ l

theorem name_before_certificate (d l : Bool) (e : Endorsement) : nameCode d l = e ↔ NameProvision d l e := by
  cases d <;> cases l <;> cases e <;> simp [nameCode,NameProvision]

structure RevivorPetition where
  applicant : ApplicantKind
  actorAtSuspension : CompanyGroupLaw.BusinessForm
  foreignHasQualifiedUnderNameProvisions : Bool
  suspendedUnder23301or23301_5 : Bool
  madeWrittenApplicationToFTB : Bool
  nameEndorsedBySecretary : Option Endorsement
  returnsUnfiled : Nat
  arrearsOfAllKindsCents : Nat
  otherPart11LiabilitiesDueCents : Nat
  tender : Tender
  ftbFindsBetterCollectionProspects : Bool
  revivalGrantedToImproveCollection : Bool
  ftbLaterFindsProspectsNotImproved : Bool
  deriving Repr,ToJson,FromJson

def requiredEndorsement (x : RevivorPetition) : Option Endorsement :=
  let actor := x.actorAtSuspension
  if actor.domestic || x.foreignHasQualifiedUnderNameProvisions
  then some (nameCode actor.domestic (CompanyGroupLaw.treatsLLC actor)) else none

def NameRequired (x : RevivorPetition) (k : Option Endorsement) :=
  let actor := x.actorAtSuspension
  (¬actor.domestic ∧ ¬x.foreignHasQualifiedUnderNameProvisions ∧ k = none) ∨
  ((x.foreignHasQualifiedUnderNameProvisions ∨ actor.domestic) ∧
    ∃ n, k = some n ∧ NameProvision actor.domestic (CompanyGroupLaw.treatsLLC actor) n)

theorem qualification_for_endorsement (x : RevivorPetition) (k : Option Endorsement) :
    requiredEndorsement x = k ↔ NameRequired x k := by
  simp [requiredEndorsement,NameRequired,←name_before_certificate]
  grind

def presented (x : RevivorPetition) :=
  (CompanyGroupLaw.classAndReach x.actorAtSuspension).2.2 && x.suspendedUnder23301or23301_5 &&
    x.madeWrittenApplicationToFTB && mayApply x.applicant &&
    (requiredEndorsement x).all (fun n => x.nameEndorsedBySecretary == some n)

def ReadyApplicant (x : RevivorPetition) :=
  x.suspendedUnder23301or23301_5 ∧ x.madeWrittenApplicationToFTB ∧ Standing x.applicant ∧
    ArticleTaxpayer x.actorAtSuspension ∧ (x.actorAtSuspension.domestic ∨ x.actorAtSuspension.actuallyRegisteredOrQualified) ∧
    ∀ n, NameRequired x (some n) → x.nameEndorsedBySecretary = some n

theorem proper_application (x : RevivorPetition) : presented x ↔ ReadyApplicant x := by
  have a := (CompanyGroupLaw.actual_registration x.actorAtSuspension (CompanyGroupLaw.classAndReach x.actorAtSuspension)).mp rfl
  cases h : requiredEndorsement x <;>
    simp [ReadyApplicant,ArticleTaxpayer,presented,←qualification_for_endorsement,h,surviving_majority] <;> grind

structure CertificateRoutes where
  requiredNameEndorsement : Option Endorsement
  foreignAmendedStatementMaySetNewOrAssumedName : Bool
  regularCertificateAvailable : Bool
  mustIssueOnAcceptedSecurity : Bool
  mayIssueWithTimeOrFunctionLimits : Bool
  maySuspendOrForfeitAgain : Bool
  deriving Repr,ToJson,DecidableEq

def routes (x : RevivorPetition) : CertificateRoutes :=
  let ok := presented x
  let paid := x.arrearsOfAllKindsCents + x.otherPart11LiabilitiesDueCents == 0
  ⟨requiredEndorsement x,!x.actorAtSuspension.domestic,ok && x.returnsUnfiled == 0 && paid,
   ok && acceptedTender x.tender,ok && x.returnsUnfiled == 0 && x.ftbFindsBetterCollectionProspects,
   x.revivalGrantedToImproveCollection && x.ftbLaterFindsProspectsNotImproved⟩

def AvailableRoutes (x : RevivorPetition) (v : CertificateRoutes) :=
  NameRequired x v.requiredNameEndorsement ∧
  (v.foreignAmendedStatementMaySetNewOrAssumedName ↔ ¬x.actorAtSuspension.domestic) ∧
  (v.regularCertificateAvailable ↔ x.arrearsOfAllKindsCents = 0 ∧ x.otherPart11LiabilitiesDueCents = 0 ∧
      x.returnsUnfiled = 0 ∧ ReadyApplicant x) ∧
  (v.mustIssueOnAcceptedSecurity ↔ SecuredDebt x.tender ∧ ReadyApplicant x) ∧
  (v.mayIssueWithTimeOrFunctionLimits ↔ x.ftbFindsBetterCollectionProspects ∧ x.returnsUnfiled=0 ∧ ReadyApplicant x) ∧
  (v.maySuspendOrForfeitAgain ↔ x.ftbLaterFindsProspectsNotImproved ∧ x.revivalGrantedToImproveCollection)

theorem conditions_for_revival (x : RevivorPetition) (v : CertificateRoutes) :
    routes x = v ↔ AvailableRoutes x v := by
  rcases v with ⟨name,a,b,c,d,e⟩
  simp only [routes,CertificateRoutes.mk.injEq]
  rw [Bool.eq_iff_iff (b := a),Bool.eq_iff_iff (b := b),Bool.eq_iff_iff (b := c),
      Bool.eq_iff_iff (b := d),Bool.eq_iff_iff (b := e)]
  simp [AvailableRoutes,←qualification_for_endorsement,←proper_application,←accepted_security,
       and_comm,and_left_comm,and_assoc,iff_comm]

structure PledgeObligations where
  notifyApplicantOfTermsOrRequiredAmount : Bool
  satisfiesDebtPaymentCondition : Bool
  returnsPermittedWithinReasonableTimeAfterRelief : Bool
  isAdmissionOrForgivesAnyLiability : Bool
  deriving Repr,ToJson,DecidableEq

def securityDuties (t : Tender) : PledgeObligations :=
  ⟨true,acceptedTender t,acceptedTender t,false⟩

def ConditionsOnSecuredApplication (t : Tender) (v : PledgeObligations) :=
  v.notifyApplicantOfTermsOrRequiredAmount ∧ ¬v.isAdmissionOrForgivesAnyLiability ∧
  (v.satisfiesDebtPaymentCondition ↔ SecuredDebt t) ∧
  v.returnsPermittedWithinReasonableTimeAfterRelief = v.satisfiesDebtPaymentCondition

theorem no_admission_or_release (t : Tender) (v : PledgeObligations) :
    securityDuties t = v ↔ ConditionsOnSecuredApplication t v := by
  cases v
  simp [securityDuties,ConditionsOnSecuredApplication,←accepted_security]
  grind

def collectionPetition : RevivorPetition :=
  ⟨.creditor,⟨false,true,false,false,true,true⟩,true,true,true,some .foreign17708_05,0,
    155000,80000,⟨.absent,false⟩,true,false,false⟩

theorem board_must_have_majority :
    ¬mayApply (.survivingBoard 2 4) ∧ mayApply (.survivingBoard 3 4) ∧
    ¬(routes collectionPetition).regularCertificateAvailable ∧
    (routes collectionPetition).mayIssueWithTimeOrFunctionLimits := by decide +kernel
theorem at_forfeiture_and_at_revival :
    let foreign := {collectionPetition with
      arrearsOfAllKindsCents := 0,otherPart11LiabilitiesDueCents := 0,nameEndorsedBySecretary := none,
      foreignHasQualifiedUnderNameProvisions := false}
    (routes foreign).regularCertificateAvailable ∧
    ¬(routes {foreign with foreignHasQualifiedUnderNameProvisions := true}).regularCertificateAvailable ∧
    ¬(routes {foreign with actorAtSuspension := {foreign.actorAtSuspension with
        actuallyRegisteredOrQualified := false}}).regularCertificateAvailable := by decide +kernel

end TaxLaw.CheckCorporate
