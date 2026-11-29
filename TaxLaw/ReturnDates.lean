import TaxLaw.Procedure
import TaxLaw.Secured
import California.Nominal

namespace TaxLaw.Returns
open SourceReading Lean California

structure ComputeRequest where
  itemized : Bool
  described6012a1Ci : Bool
  onlyEmployeeDividendsOrInterest : Bool
  gross : Nat
  nonWage : Nat
  prescribedFormAndJointRules : Bool
  otherAuthorizationByRegulation : Bool

def mayOmitTax (q : ComputeRequest) :=
  q.prescribedFormAndJointRules && (q.otherAuthorizationByRegulation ||
    (!q.itemized && !q.described6012a1Ci && q.onlyEmployeeDividendsOrInterest &&
      q.gross < 10000 && q.nonWage ≤ 100))

theorem no_omission (x : ComputeRequest) (ordinary : x.otherAuthorizationByRegulation = false)
    (over : x.gross ≥ 10000 ∨ x.nonWage > 100) : mayOmitTax x = false := by
  simp [mayOmitTax,ordinary]; grind

def computeBySecretary : Article "US:6014" := ⟨direct mayOmitTax
  (fun _ => "Secretary computes section 1 tax and mails amount payable. Tax itself is not waived.")⟩

-- §6151(b)(1) with the early-notice protection of Reg. §1.6151-1(b)(1).
-- These are nominal dates. Weekends, holidays and disaster postponements
-- must be resolved separately.
def noticeBill (ordinaryDue mailed : Date) :=
  let nominal := Statute.plusDays 30 mailed
  if nominal.stamp < ordinaryDue.stamp then ordinaryDue else nominal

def payBy (ordinaryDue : Date) (compute : Bool) (noticeAndDemandMailed : Option Date) :=
  if compute then noticeAndDemandMailed.map (noticeBill ordinaryDue) else some ordinaryDue

structure PayDate where
  unextended : Date
  election6014Effective : Bool
  notice : Option Date

def payable : Article "US:6151" := ⟨direct (fun _ : PayDate => true)
  fun p => payBy p.unextended p.election6014Effective p.notice⟩

def fifteenth (endDate : Date) (n : Nat) := Procedure.months {endDate with day := 15} n

inductive TaxForm where
  | ordinary | partnershipOrS | disc | nra (wagesWithheld : Bool)
  | foreignCorp (usOfficeOrFormerFSC : Bool)
  | coop (exemptOrMeetsHalfDividendTest : Bool)
  | exempt501 (employeeTrust : Bool)
  | cCorp (juneEndBefore2026Start : Bool)

def dueMonth : TaxForm → Nat
  | .partnershipOrS | .cCorp true => 3
  | .nra false | .foreignCorp false => 6
  | .exempt501 false => 5
  | .disc | .coop true => 9
  | _ => 4

def dueUS : Article "US:6072" := ⟨direct (fun x : TaxForm × Date => x.2.valid)
  (fun x => fifteenth x.2 (dueMonth x.1))⟩
def dueCA : Article "CA:18566" := ⟨direct Date.valid (fun x => fifteenth x 4)⟩

theorem first_open (last chosen : Date) (closed : List Date) (h : following last closed = some chosen) :
    Secured.openDay closed chosen ∧ ∃ before after,
      (List.range 32).map (fun n => Statute.plusDays n last) = before ++ chosen :: after ∧
      ∀ day ∈ before, !(Secured.openDay closed day) := by
  unfold following at h
  split at h
  · contradiction
  · exact List.find?_eq_some_iff_append.mp h

def weekend : Article "US:7503" := ⟨direct (fun x : Date × List Date => x.1.valid)
  (fun x => following x.1 x.2)⟩

structure FederalExtension where
  filerAbroad : Bool
  corporateFormAndPayment : Bool
  cCorp : Bool
  beginYear : Nat
  lastMD : Nat
  noticeToTerminateMailed : Bool
  daysOfNotice : Nat

structure AvailableTime where
  generalMaxMonths : Option Nat
  statutoryCorporateAutomaticMonths : Option Nat
  mayTerminateByNotice : Bool

-- Separate §6081(a) and (b). Form 7004 has a six-month procedure
-- even where §6081(b)'s December transitional rule says five.
def extensionUS (x : FederalExtension) : AvailableTime :=
  let special := x.cCorp && x.beginYear < 2026
  let months := if special && x.lastMD == 1231 then 5 else if special && x.lastMD == 630 then 7 else 6
  ⟨if x.filerAbroad then none else some 6,if x.corporateFormAndPayment then some months else none,
    x.corporateFormAndPayment && x.noticeToTerminateMailed && x.daysOfNotice ≥ 10⟩
def extended : Article "US:6081" := ⟨direct (fun _ => true) extensionUS⟩

structure TimeCA where
  yearEnd : Date
  filingDue : Date
  ordinaryPaymentDue : Date
  abroad : Bool
  partnership18633or18633_5 : Bool
  extensionMonthsGranted : Nat
  requirementsMetByAbroadDate : Bool
  separateReasonableGoodCausePaymentOrder : Option Date

def extendedCA (x : TimeCA) : Option Date :=
  if x.abroad && !x.requirementsMetByAbroadDate then some (fifteenth x.yearEnd 6)
  else if x.abroad then none -- apply actual terms, no ordinary six-month limit is inferred
  else if x.extensionMonthsGranted ≤ (if x.partnership18633or18633_5 then 7 else 6) then
    some (Procedure.months x.filingDue x.extensionMonthsGranted) else none

def finalDates (x : TimeCA) :=
  (extendedCA x,x.separateReasonableGoodCausePaymentOrder.getD x.ordinaryPaymentDue)

theorem payment_independent (x : TimeCA) (months : Nat) :
    (finalDates {x with extensionMonthsGranted := months}).2 = (finalDates x).2 := rfl

def extensionsCA : Article "CA:18567" := ⟨direct (fun x => x.yearEnd.valid) finalDates⟩

structure Checkboxes where
  returnYear : Nat
  residentReturn : Bool
  signed : Date
  ownWrittenConsent : Bool

def designation : Article "CA:18542" := ⟨direct (fun otherwiseAuthorized : Bool => otherwiseAuthorized)
  (fun _ => "FTB may design fund contribution schedule attached to primary form")⟩
def exchange : Article "CA:18543" := ⟨direct (fun x : Checkboxes => x.returnYear ≥ 2023)
  (fun x => ("Provide individual coverage checkbox for notification",x.ownWrittenConsent))⟩
def consentEnd (x : Checkboxes) :=
  if x.ownWrittenConsent && x.signed.valid then some (Procedure.months x.signed 12) else none

theorem no_implied_consent (x : Checkboxes) (declined : x.ownWrittenConsent = false) :
    consentEnd x = none := by simp [consentEnd,declined]

def donate : Article "CA:18544" := ⟨direct (fun x : Checkboxes => x.returnYear ≥ 2025 && x.residentReturn)
  (fun x => ("MOU wording. Provide own checkbox for enrollment and information sharing.",
    consentEnd x))⟩
def employer : Article "CA:18551" := ⟨direct (fun requiredToWithhold : Bool => requiredToWithhold)
  (fun _ => "Unemployment Insurance Code §13021 applies to wage withholding, filing and payment.")⟩

end TaxLaw.Returns
