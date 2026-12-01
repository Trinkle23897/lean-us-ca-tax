import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.SalesRefund

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck
open Procedure (months quarterEnd monthEndAfter)

inductive LevySide where
  | sale | use | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure EarlierDetermination where
  levy : LevySide
  servedUnder : String
  propertyRecord : String
  deriving Repr, ToJson, FromJson

structure DeficiencyYear where
  account : Account
  periodEnd : Date
  annualSaleOrUsePeriod : Bool
  reportingUnder6452_1 : Bool
  statutoryPaymentOrReturnDue : Date
  filed : Option Date
  fraud : Bool
  intentToEvadeTax : Bool
  intentToEvadeOtherProvisionsOrRules : Bool
  levy : LevySide
  propertyRecord : String
  relatedNoticesServed : List EarlierDetermination
  noticeProvision : String
  addressedToSupplier : Bool
  deriving Repr, ToJson, FromJson

def contraryBases := ["6487(a)","6487(b)","6486","6515","6536"]

def contraryTax (x : DeficiencyYear) (n : EarlierDetermination) : Bool :=
  ((x.levy == .sale && n.levy == .use) || (x.levy == .use && n.levy == .sale)) &&
    n.propertyRecord == x.propertyRecord && contraryBases.contains n.servedUnder

def otherLevyServed (x : DeficiencyYear) (n : EarlierDetermination) : Prop :=
  n.servedUnder ∈ contraryBases ∧ x.propertyRecord = n.propertyRecord ∧
    ((n.levy = .sale ∧ x.levy = .use) ∨ (n.levy = .use ∧ x.levy = .sale))

theorem contraryTax_agrees (x : DeficiencyYear) (n : EarlierDetermination) :
    contraryTax x n = true ↔ otherLevyServed x n := by
  simp [contraryTax,otherLevyServed]
  grind

def noRegularNoticeLimit (p : Account) (x : DeficiencyYear) : Bool :=
  x.fraud || (p != .insurance && x.intentToEvadeTax) ||
    (![Account.insurance,.useFuel,.cigarettes].contains p && x.intentToEvadeOtherProvisionsOrRules) ||
    (p == .sales && x.relatedNoticesServed.any (contraryTax x))

def exceptedNotice (p : Account) (x : DeficiencyYear) : Prop :=
  (p = .sales ∧ ∃ n ∈ x.relatedNoticesServed, otherLevyServed x n) ∨ x.fraud ∨
  (x.intentToEvadeTax ∧ p ≠ .insurance) ∨
  (x.intentToEvadeOtherProvisionsOrRules ∧ p ≠ .cigarettes ∧ p ≠ .useFuel ∧ p ≠ .insurance)

theorem noticeException_agrees (p : Account) (x : DeficiencyYear) :
    noRegularNoticeLimit p x = true ↔ exceptedNotice p x := by
  simp [noRegularNoticeLimit,exceptedNotice,contraryTax_agrees]
  grind

def defOrigin (p : Account) (x : DeficiencyYear) : Date :=
  let d := x.periodEnd
  match p with
  | .sales => monthEndAfter (if x.annualSaleOrUsePeriod then d else quarterEnd d) 1
  | .timber | .energy => monthEndAfter (quarterEnd d) 1
  | .emergencyPhone => monthEndAfter d 2
  | .useFuel | .motorFuel | .diesel => monthEndAfter d 1
  | .cigarettes | .oil => { monthEndAfter d 1 with day := 25 }
  | .insurance => ⟨d.year+1,4,1⟩
  | _ => x.statutoryPaymentOrReturnDue

def unfiledOrigin (p : Account) (x : DeficiencyYear) : Date :=
  if [Account.motorFuel,.diesel,.cigarettes,.oil].contains p then x.statutoryPaymentOrReturnDue else defOrigin p x

def filedMonths (p : Account) := if p == .insurance then 48 else 36

def regularNoticeEnd (p : Account) (x : DeficiencyYear) : Date :=
  match x.filed with
  | none => months (unfiledOrigin p x) 96
  | some f =>
    Procedure.later (months (defOrigin p x) (filedMonths p)) (some (months f (filedMonths p)))

def laterTerm (a b e : Date) : Prop :=
  (a.stamp ≥ b.stamp ∧ e = a) ∨ (a.stamp < b.stamp ∧ e = b)

theorem laterTerm_agrees (a b e : Date) : Procedure.later a (some b) = e ↔ laterTerm a b e := by
  simp [Procedure.later,laterTerm]
  grind

def assessmentAnniversary (p : Account) (x : DeficiencyYear) (d : Date) : Prop :=
  let normal := defOrigin p x
  (x.filed = none ∧
   ((p ∈ [Account.cigarettes,.oil,.diesel,.motorFuel] ∧ d = months x.statutoryPaymentOrReturnDue (8*12)) ∨
    (p ∉ [Account.cigarettes,.oil,.diesel,.motorFuel] ∧ d = months normal (8*12)))) ∨
  (∃ f, x.filed = some f ∧
    ((p = .insurance ∧ laterTerm (months normal (4*12)) (months f (4*12)) d) ∨
     (p ≠ .insurance ∧ laterTerm (months normal (3*12)) (months f (3*12)) d)))

theorem regularNoticeEnd_agrees (p : Account) (x : DeficiencyYear) (d : Date) :
    regularNoticeEnd p x = d ↔ assessmentAnniversary p x d := by
  cases h : x.filed with
  | none => simp [regularNoticeEnd,assessmentAnniversary,unfiledOrigin,h]; grind
  | some f =>
    by_cases i : p = .insurance <;> simp [regularNoticeEnd,assessmentAnniversary,h,filedMonths,i,laterTerm_agrees]

inductive DeficiencyLimit where
  | limitDisplacedForThisNotice
  | provenEvasionMayExtendPastOrdinaryEightYears (ordinaryLast : Date)
  | annualGeneralDateSubjectToQualifiedUseRule6487_3 (ordinaryLast : Date)
  | serveNoticeBy (statutoryAnniversary : Date)
  deriving Repr, DecidableEq, ToJson

def unfiledEvasion (p : Account) (x : DeficiencyYear) :=
  noRegularNoticeLimit p x && x.filed.isNone &&
  !(p == .sales && x.relatedNoticesServed.any (contraryTax x))

def unfiledOverlap (p : Account) (x : DeficiencyYear) : Prop :=
  x.filed = none ∧ exceptedNotice p x ∧
  ¬(p = .sales ∧ ∃ n ∈ x.relatedNoticesServed, otherLevyServed x n)

theorem unfiledOverlap_agrees (p : Account) (x : DeficiencyYear) :
    unfiledEvasion p x = true ↔ unfiledOverlap p x := by
  simp [unfiledEvasion,unfiledOverlap,noticeException_agrees,contraryTax_agrees]
  grind

def annualQualified (p : Account) (x : DeficiencyYear) :=
  p == .sales && x.annualSaleOrUsePeriod && x.reportingUnder6452_1 && x.levy == .use

def specialUse (p : Account) (x : DeficiencyYear) : Prop :=
  x.reportingUnder6452_1 ∧ x.annualSaleOrUsePeriod ∧ x.levy = .use ∧ p = .sales

theorem specialUse_agrees (p : Account) (x : DeficiencyYear) :
    annualQualified p x = true ↔ specialUse p x := by
  simp [annualQualified,specialUse,and_comm,and_assoc,and_left_comm]

def lastService (p : Account) (x : DeficiencyYear) : DeficiencyLimit :=
  if unfiledEvasion p x then .provenEvasionMayExtendPastOrdinaryEightYears (regularNoticeEnd p x)
  else if noRegularNoticeLimit p x then .limitDisplacedForThisNotice
  else if annualQualified p x then .annualGeneralDateSubjectToQualifiedUseRule6487_3 (regularNoticeEnd p x)
  else .serveNoticeBy (regularNoticeEnd p x)

def serviceAnniversary (p : Account) (x : DeficiencyYear) : DeficiencyLimit → Prop
  | .limitDisplacedForThisNotice => exceptedNotice p x ∧ ¬unfiledOverlap p x
  | .provenEvasionMayExtendPastOrdinaryEightYears d =>
      unfiledOverlap p x ∧ assessmentAnniversary p x d
  | .annualGeneralDateSubjectToQualifiedUseRule6487_3 d =>
      ¬exceptedNotice p x ∧ specialUse p x ∧ assessmentAnniversary p x d
  | .serveNoticeBy d =>
      ¬exceptedNotice p x ∧ ¬specialUse p x ∧ assessmentAnniversary p x d

theorem lastService_agrees (p : Account) (x : DeficiencyYear) (a : DeficiencyLimit) :
    lastService p x = a ↔ serviceAnniversary p x a := by
  have overlap : unfiledEvasion p x = true → noRegularNoticeLimit p x = true := by
    simp [unfiledEvasion]; grind
  cases a <;>
    simp [lastService,serviceAnniversary,←noticeException_agrees,←unfiledOverlap_agrees,
      ←specialUse_agrees,←regularNoticeEnd_agrees] <;> grind

def deficienciesHere (p : Account) (x : DeficiencyYear) : Bool :=
  p == x.account && (p != .sales || x.annualSaleOrUsePeriod || !x.reportingUnder6452_1) &&
   (p != .motorFuel || x.addressedToSupplier) &&
   (p != .insurance || (x.noticeProvision != "12430" && x.noticeProvision != "12431"))

def relevantDetermination (p : Account) (x : DeficiencyYear) : Prop :=
  x.account = p ∧ (p = .insurance → x.noticeProvision ∉ ["12430","12431"]) ∧
    (p = .sales → x.reportingUnder6452_1 → x.annualSaleOrUsePeriod) ∧ (p = .motorFuel → x.addressedToSupplier)

def datesConsistent (x : DeficiencyYear) : Bool :=
  x.periodEnd.valid && x.statutoryPaymentOrReturnDue.valid && x.filed.all Date.valid

def statutoryDates (x : DeficiencyYear) : Prop :=
  (∀ f, x.filed = some f → f.valid) ∧ x.periodEnd.valid ∧ x.statutoryPaymentOrReturnDue.valid

theorem statutoryDates_agree (x : DeficiencyYear) : datesConsistent x = true ↔ statutoryDates x := by
  unfold datesConsistent statutoryDates
  cases x.filed <;> simp <;> grind

def insurerConflict (p : Account) (x : DeficiencyYear) :=
  p == .insurance && x.filed.isNone && x.fraud

def noticeDatesNeeded (p : Account) (x : DeficiencyYear) :=
  if insurerConflict p x then "Check BOE authority on fraudulent nonfiling and the eight-year period in §12432."
  else "Supply filing and period dates and identify the same property in opposite tax notices."

def deficiencyServiceRun (p : Account) (x : DeficiencyYear) : Outcome DeficiencyLimit :=
  recordWhen (deficienciesHere p x)
    (datesConsistent x && !insurerConflict p x && (!annualQualified p x || x.filed.isSome) &&
      (p != .sales || x.relatedNoticesServed.isEmpty || !x.propertyRecord.toList.all Char.isWhitespace))
    (noticeDatesNeeded p x) (lastService p x)

def deficiencyServiceLaw (p : Account) (x : DeficiencyYear) : Outcome DeficiencyLimit → Prop :=
  recordLaw (relevantDetermination p x)
    (statutoryDates x ∧ (p = .insurance → x.filed = none → ¬x.fraud) ∧
      (specialUse p x → x.filed.isSome) ∧
      (p = .sales → x.relatedNoticesServed ≠ [] → x.propertyRecord.toList.all Char.isWhitespace = false))
    (noticeDatesNeeded p x) (serviceAnniversary p x)

theorem deficiencyService_agrees (p : Account) (x : DeficiencyYear) (y : Outcome DeficiencyLimit) :
    deficiencyServiceRun p x = y ↔ deficiencyServiceLaw p x y := by
  apply record_agrees
  · simp [deficienciesHere,relevantDetermination]; grind
  · cases h : x.filed <;> simp [statutoryDates_agree,insurerConflict,h,←specialUse_agrees] <;> grind
  · exact lastService_agrees p x

def ordinaryAssessment (p : Account) : DeficiencyYear :=
  ⟨p,⟨2021,12,31⟩,false,false,⟨2022,1,31⟩,some ⟨2022,2,10⟩,
    false,false,false,if p == .sales then .sale else .other,"example",[],"",true⟩

def statutoryService (p : Account) : Rule :=
  rule (deficiencyServiceLaw p) (deficiencyServiceRun p) (deficiencyService_agrees p) (ordinaryAssessment p)

theorem due_date_and_month_end :
    regularNoticeEnd .emergencyPhone (ordinaryAssessment .emergencyPhone) = ⟨2025,2,28⟩ ∧
    regularNoticeEnd .insurance (ordinaryAssessment .insurance) = ⟨2026,4,1⟩ ∧
    regularNoticeEnd .diesel { ordinaryAssessment .diesel with
      statutoryPaymentOrReturnDue := ⟨2022,1,25⟩, filed := none } = ⟨2030,1,25⟩ := by decide +kernel

theorem other_levy_must_concern_same_property :
    lastService .sales { ordinaryAssessment .sales with
      relatedNoticesServed := [⟨.use,"6515","example"⟩] } = .limitDisplacedForThisNotice ∧
    lastService .sales { ordinaryAssessment .sales with
      relatedNoticesServed := [⟨.use,"6515","different"⟩] } = .serveNoticeBy ⟨2025,2,10⟩ := by decide +kernel

def fraudulentNonfiler (p : Account) : DeficiencyYear :=
  {ordinaryAssessment p with
    periodEnd := ⟨2025,3,31⟩
    statutoryPaymentOrReturnDue := ⟨2025,4,30⟩
    filed := none
    fraud := true }

theorem proven_evasion_in_the_unfiled_period :
    deficiencyServiceRun .sales (fraudulentNonfiler .sales) =
      .ordinary (.provenEvasionMayExtendPastOrdinaryEightYears ⟨2033,4,30⟩) ∧
    lastService .motorFuel (fraudulentNonfiler .motorFuel) =
      .provenEvasionMayExtendPastOrdinaryEightYears ⟨2033,4,30⟩ ∧
    deficiencyServiceRun .insurance (fraudulentNonfiler .insurance) =
      .needs (noticeDatesNeeded .insurance (fraudulentNonfiler .insurance)) := by decide +kernel

def annualUseReturn : DeficiencyYear :=
  {ordinaryAssessment .sales with
    periodEnd := ⟨2025,12,31⟩
    statutoryPaymentOrReturnDue := ⟨2026,4,15⟩
    filed := some ⟨2026,3,1⟩
    annualSaleOrUsePeriod := true
    reportingUnder6452_1 := true
    levy := .use}

theorem annual_election_subject_to_specific_rule :
    deficiencyServiceRun .sales annualUseReturn =
      .ordinary (.annualGeneralDateSubjectToQualifiedUseRule6487_3 ⟨2029,3,1⟩) ∧
    deficiencyServiceRun .sales {annualUseReturn with annualSaleOrUsePeriod := false} =
      .outside := by decide +kernel

end TaxLaw.CheckCalifornia
