import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive HazardousFee where
  | hsc25205_2 | hsc25205_25b | hsc25205_25c | hsc25205_5 | former25205_5_2 | other
  deriving Repr, DecidableEq, ToJson, FromJson

def pairedFees (afterSB166 : Bool) (left right : HazardousFee) : Bool :=
  let paired := fun x => x == .hsc25205_25c || (!afterSB166 && x == .hsc25205_25b)
  (left == .hsc25205_2 && paired right) || (right == .hsc25205_2 && paired left)

def alternativeFees (later : Bool) (l r : HazardousFee) : Prop :=
  let g := HazardousFee.hsc25205_2
  (l = .hsc25205_25c ∧ r = g) ∨ (l = g ∧ r = .hsc25205_25c) ∨
    (¬later ∧ ((l = .hsc25205_25b ∧ r = g) ∨ (l = g ∧ r = .hsc25205_25b)))

theorem pairedFees_agree (later : Bool) (l r : HazardousFee) :
    pairedFees later l r = true ↔ alternativeFees later l r := by
  simp [pairedFees,alternativeFees]
  grind

inductive SiteDisposition where
  | noProceeding | pending | finalDayUnknown | finalOn (d : Date)
  deriving Repr, DecidableEq, ToJson, FromJson

def siteDay : SiteDisposition → Option Date
  | .finalOn d => some d
  | _ => none

def unsettled (a : SiteDisposition) := a == .pending || a == .finalDayUnknown

structure SiteFeeHistory where
  proposedFee : HazardousFee
  period : String
  site : String
  otherFee : HazardousFee
  otherPeriod : String
  otherSite : String
  noticeForOtherFeeUnder : Option Nat
  otherFeePaid : Bool
  department : SiteDisposition
  court : SiteDisposition
  deriving Repr, ToJson, FromJson

def lastSiteAction (x : SiteFeeHistory) : Option Date :=
  if unsettled x.department || unsettled x.court then none else
    match (siteDay x.department) with
    | none => (siteDay x.court)
    | some d => some (Procedure.later d (siteDay x.court))

def finalSiteAction (x : SiteFeeHistory) (a : Date) : Prop :=
  x.department ≠ .finalDayUnknown ∧ x.court ≠ .finalDayUnknown ∧
  x.department ≠ .pending ∧ x.court ≠ .pending ∧
  (((siteDay x.department) = some a ∧ ∀ j, (siteDay x.court) = some j → j.stamp ≤ a.stamp) ∨
   ((siteDay x.court) = some a ∧ ∀ d, (siteDay x.department) = some d → d.stamp < a.stamp))

theorem finalSiteAction_agrees (x : SiteFeeHistory) (a : Date) :
    lastSiteAction x = some a ↔ finalSiteAction x a := by
  unfold lastSiteAction finalSiteAction
  cases (siteDay x.department) <;> cases (siteDay x.court) <;> simp [Procedure.later,unsettled] <;> grind

def swapLiability (later : Bool) (x : SiteFeeHistory) : Bool :=
  pairedFees later x.proposedFee x.otherFee && x.site == x.otherSite && x.period == x.otherPeriod &&
   (x.otherFeePaid || x.noticeForOtherFeeUnder.any (fun n => n == 43201 || n == 43350))

def reciprocalNotice (later : Bool) (x : SiteFeeHistory) : Prop :=
  (x.noticeForOtherFeeUnder = some 43350 ∨ x.noticeForOtherFeeUnder = some 43201 ∨ x.otherFeePaid) ∧
  x.otherSite = x.site ∧ x.otherPeriod = x.period ∧ alternativeFees later x.proposedFee x.otherFee

theorem swapLiability_agrees (later : Bool) (x : SiteFeeHistory) :
    swapLiability later x = true ↔ reciprocalNotice later x := by
  unfold swapLiability reciprocalNotice
  cases x.noticeForOtherFeeUnder <;> simp [pairedFees_agree] <;> grind

structure HazardousDeficiency where
  notice : DeficiencyYear
  siteHistory : SiteFeeHistory
  willfulOrKnowingIncorrectInformationOrWithholding : Bool
  departmentFoundShortPaymentByPreponderance : Bool
  deriving Repr, ToJson, FromJson

inductive FacilityLimit where
  | withinNinetyDaysOfLaterFinalAction (last : Option Date)
  | additionalAmount (rule : DeficiencyLimit)
  deriving Repr, DecidableEq, ToJson

def specificFacilityLaw (x : HazardousDeficiency) : Bool :=
  [HazardousFee.hsc25205_5,.former25205_5_2].contains x.siteHistory.proposedFee &&
    decide (x.notice.statutoryPaymentOrReturnDue.stamp ≥ (Date.mk 2024 11 30).stamp)

def section43201_01 (x : HazardousDeficiency) : Prop :=
  (Date.mk 2024 11 30).stamp ≤ x.notice.statutoryPaymentOrReturnDue.stamp ∧
    (x.siteHistory.proposedFee = .hsc25205_5 ∨ x.siteHistory.proposedFee = .former25205_5_2)

theorem facilityScope_agrees (x : HazardousDeficiency) :
    specificFacilityLaw x = true ↔ section43201_01 x := by
  simp [specificFacilityLaw,section43201_01,and_comm]

def facilityDeadline (later : Bool) (x : HazardousDeficiency) : FacilityLimit :=
  if swapLiability later x.siteHistory then
    .withinNinetyDaysOfLaterFinalAction ((lastSiteAction x.siteHistory).map (Statute.plusDays 90))
  else if later && specificFacilityLaw x then
    if x.willfulOrKnowingIncorrectInformationOrWithholding && x.departmentFoundShortPaymentByPreponderance
    then .additionalAmount .limitDisplacedForThisNotice
    else .additionalAmount (.serveNoticeBy (regularNoticeEnd .hazardous x.notice))
  else .additionalAmount (lastService .hazardous x.notice)

def hazardousTerm (later : Bool) (x : HazardousDeficiency) : FacilityLimit → Prop
  | .withinNinetyDaysOfLaterFinalAction endDay => reciprocalNotice later x.siteHistory ∧
      (∀ endAt, endDay = some endAt ↔ ∃ d, finalSiteAction x.siteHistory d ∧ endAt = Statute.plusDays 90 d)
  | .additionalAmount r =>
    let distinct := later ∧ section43201_01 x
    let misconduct := x.departmentFoundShortPaymentByPreponderance ∧ x.willfulOrKnowingIncorrectInformationOrWithholding
    ¬reciprocalNotice later x.siteHistory ∧
      ((¬distinct ∧ serviceAnniversary .hazardous x.notice r) ∨
       (distinct ∧ ((misconduct ∧ r = .limitDisplacedForThisNotice) ∨
         (¬misconduct ∧ ∃ a, assessmentAnniversary .hazardous x.notice a ∧ r = .serveNoticeBy a))))

theorem hazardousTerm_agrees (later : Bool) (x : HazardousDeficiency) (r : FacilityLimit) :
    facilityDeadline later x = r ↔ hazardousTerm later x r := by
  cases r with
  | withinNinetyDaysOfLaterFinalAction last =>
    by_cases h : swapLiability later x.siteHistory = true
    · simp [hazardousTerm,facilityDeadline,←swapLiability_agrees,h,←finalSiteAction_agrees]
      rw [option_iff_some]
      cases lastSiteAction x.siteHistory <;> simp [eq_comm]
    · simp [hazardousTerm,facilityDeadline,←swapLiability_agrees,h]
      grind
  | additionalAmount d =>
    simp [hazardousTerm,facilityDeadline,←swapLiability_agrees,←lastService_agrees,
      ←facilityScope_agrees,←regularNoticeEnd_agrees]
    grind

structure HazardousPeriods where
  governing2025 : FacilityLimit
  amendedTextFromJuly6_2026ForComparison : FacilityLimit
  deriving Repr, DecidableEq, ToJson

def siteEntered (x : SiteFeeHistory) : Bool :=
  (siteDay x.department).all Date.valid && (siteDay x.court).all Date.valid &&
    (!pairedFees false x.proposedFee x.otherFee ||
      (x.period != "" && x.site != "" && x.otherPeriod != "" && x.otherSite != ""))

def siteEvidence (x : SiteFeeHistory) : Prop :=
  (alternativeFees false x.proposedFee x.otherFee →
    x.period ≠ "" ∧ x.otherPeriod ≠ "" ∧ x.site ≠ "" ∧ x.otherSite ≠ "") ∧
  (∀ a, (siteDay x.court) = some a → a.valid) ∧ (∀ a, (siteDay x.department) = some a → a.valid)

theorem siteEntered_agrees (x : SiteFeeHistory) : siteEntered x = true ↔ siteEvidence x := by
  unfold siteEntered siteEvidence
  cases (siteDay x.department) <;> cases (siteDay x.court) <;> simp [←pairedFees_agree] <;> grind

def hazardNoticeRun (x : HazardousDeficiency) : Outcome HazardousPeriods :=
  recordWhen (x.notice.account == .hazardous) (datesConsistent x.notice && siteEntered x.siteHistory)
    "Check notice dates, site and fee periods." ⟨facilityDeadline false x, facilityDeadline true x⟩

def hazardNoticeLaw (x : HazardousDeficiency) : Outcome HazardousPeriods → Prop :=
  recordLaw (x.notice.account = .hazardous) (siteEvidence x.siteHistory ∧ statutoryDates x.notice)
    "Check notice dates, site and fee periods." fun a =>
      hazardousTerm false x a.governing2025 ∧ hazardousTerm true x a.amendedTextFromJuly6_2026ForComparison

theorem hazardNotice_agrees (x : HazardousDeficiency) (y : Outcome HazardousPeriods) :
    hazardNoticeRun x = y ↔ hazardNoticeLaw x y := by
  apply record_agrees
  · simp
  · simp [statutoryDates_agree,siteEntered_agrees,and_comm]
  · rintro ⟨a,b⟩
    simp [hazardousTerm_agrees]

def bothSiteFees : HazardousDeficiency :=
  ⟨ordinaryAssessment .hazardous,
   ⟨.hsc25205_2,"2021","site",.hsc25205_25b,"2021","site",some 43201,false,
     .finalOn ⟨2025,3,1⟩,.finalOn ⟨2025,4,1⟩⟩,false,false⟩

def facilityNotice : Rule := rule hazardNoticeLaw hazardNoticeRun hazardNotice_agrees bothSiteFees

theorem later_edition_changes_fee_scope :
    hazardNoticeRun bothSiteFees =
    .ordinary ⟨.withinNinetyDaysOfLaterFinalAction (some ⟨2025,6,30⟩),
      .additionalAmount (.serveNoticeBy ⟨2025,2,10⟩)⟩ := by decide +kernel

def specifiedGenerator (day : Nat) : HazardousDeficiency :=
  { bothSiteFees with
    siteHistory := { bothSiteFees.siteHistory with proposedFee := .hsc25205_5 }
    notice := { bothSiteFees.notice with statutoryPaymentOrReturnDue := ⟨2024,11,day⟩, filed := none }
    willfulOrKnowingIncorrectInformationOrWithholding := true
    departmentFoundShortPaymentByPreponderance := true }

theorem generator_provision_begins_at_due_date :
    facilityDeadline true (specifiedGenerator 29) = .additionalAmount (.serveNoticeBy ⟨2032,11,29⟩) ∧
    facilityDeadline true (specifiedGenerator 30) = .additionalAmount .limitDisplacedForThisNotice ∧
    facilityDeadline false (specifiedGenerator 30) = .additionalAmount (.serveNoticeBy ⟨2032,11,30⟩) := by decide +kernel

theorem unknown_final_day_differs_from_absent_proceeding :
    facilityDeadline false {bothSiteFees with
      siteHistory := {bothSiteFees.siteHistory with court := .finalDayUnknown}} =
        .withinNinetyDaysOfLaterFinalAction none ∧
    facilityDeadline false {bothSiteFees with
      siteHistory := {bothSiteFees.siteHistory with court := .noProceeding}} =
        .withinNinetyDaysOfLaterFinalAction (some ⟨2025,5,30⟩) := by decide +kernel

end TaxLaw.CheckCalifornia
