import TaxLaw.CheckAlternatives
import TaxLaw.HouseholdDataExchange
import TaxLaw.FranchiseOverpaymentRecipients

namespace TaxLaw.CheckFederalCaliforniaAgency
open Lean StatutoryCheck

open StateProcedureLaw
open California (Date)

/-- Tax year 2025. The instructions and access controls use the date
    the agency acts. Scope here is the two versions in 2025–26. -/
def period (d : Date) := d.valid && (d.year == 2025 || d.year == 2026)

structure Instructions where
  revised : Date
  article18501 : Bool
  college : DescriptionToFTB
  able : DescriptionToFTB
  deriving Repr, ToJson, FromJson

structure Contents where
  requireCostEffectiveRevision : Bool
  includeScholarShare : Bool
  includeCalABLE : Bool
  collegeTimelyAndWithinFiveLines : Bool
  ableTimelyAndWithinFiveLines : Option Bool
  deriving Repr, DecidableEq, ToJson

def after (d : Date) := decide (d.stamp ≥ 20260101)

def content (p : Instructions) : Contents :=
  ⟨true,true,after p.revised,timelyDescription p.college,
    if after p.revised then some (timelyDescription p.able) else none⟩

def Timely (q : DescriptionToFTB) : Prop :=
  q.specifiedByFTB.valid ∧ 1 ≤ q.lines ∧ q.lines < 6 ∧
    ∃ d, q.delivered = some d ∧ d.valid ∧ d.stamp ≤ q.specifiedByFTB.stamp

theorem five_lines (d : DescriptionToFTB) :
    timelyDescription d = true ↔ Timely d := by
  cases e : d.delivered <;> simp [timelyDescription,Timely,e]
  grind

def Duty (p : Instructions) (c : Contents) : Prop :=
  c.requireCostEffectiveRevision ∧ c.includeScholarShare ∧
  (c.collegeTimelyAndWithinFiveLines ↔ Timely p.college) ∧
  ((¬after p.revised ∧ ¬c.includeCalABLE ∧ c.ableTimelyAndWithinFiveLines = none) ∨
   (after p.revised ∧ c.includeCalABLE ∧ ∃ met,
    c.ableTimelyAndWithinFiveLines = some met ∧ (met = true ↔ Timely p.able)))

def checkDate : Outcome Contents := .needs "Check whether these instructions were revised in 2025 or in 2026."
def instructions (p : Instructions) :=
  if !p.article18501 then .outside
  else if period p.revised then .ordinary (content p)
  else checkDate

theorem instructions_agree (p : Instructions) (y : Outcome Contents) :
    instructions p = y ↔
      (¬p.article18501 ∧ y = .outside) ∨
      (p.article18501 ∧ ((¬period p.revised ∧ y = checkDate) ∨
        (period p.revised ∧ ∃ v, Duty p v ∧ y = .ordinary v))) := by
  have e : ∀ v, content p = v ↔ Duty p v := by
    intro v
    cases v
    cases a : after p.revised <;> simp [content,Duty,a,← five_lines] <;> grind
  by_cases a : p.article18501 <;> by_cases b : period p.revised <;>
    simp [instructions, a,b,← e,eq_comm]

def packet (year : Nat) : Instructions :=
  let college := DescriptionToFTB.mk ⟨year,1,15⟩ (some ⟨year,1,15⟩) 5
  ⟨⟨year,2,1⟩,true,college,{college with lines := 6}⟩
def deposits := rule _ instructions instructions_agree (packet 2026)

theorem procedure_date_controls :
    instructions (packet 2025) = .ordinary ⟨true,true,false,true,none⟩ ∧
    instructions (packet 2026) = .ordinary ⟨true,true,true,true,some false⟩ :=
  by decide +kernel

/-- This exchange uses only synthetic aggregate amounts. The applicant
    and statutory household must already have been matched. -/
structure Reply where
  latestYear : Nat
  federalAGI : Int
  stateAGI : Int
  exemptInterest : Nat
  exemptSocialSecurity : Nat
  foreignIncome : Nat
  reportedFamilySize : Nat
  householdCount : Nat
  computedFamilySize : Nat
  deriving Repr, ToJson, DecidableEq

def fields (v : VerificationYear) : Reply :=
  ⟨v.year,v.federalAGIReportedToStateCents,v.ftbAdjustedAGICents.getD v.californiaAGICents,
    v.exemptInterestCents,v.exemptSocialSecurityCents,foreignVerificationAmount v,
    v.family.reportedFamilySize,householdVerificationSize v.family,familyVerificationSize v.family⟩

inductive Response where
  | returnOrDestroy
  | obtainAgreement
  | healthMustProvideNameAndNumber
  | ftbMustSendWithIdentification (figures : Reply)
  deriving Repr, ToJson, DecidableEq

structure Exchange where
  healthCode121022Subdivision : String
  duty : Response
  deriving Repr, ToJson, DecidableEq

def covered (q : MeansVerification) :=
  q.agency == .publicHealth120962 && q.coveredApplicantRecipientOrParticipant && q.statutoryEligibilityPurpose
def needsSignature (q : MeansVerification) :=
  q.staffAccessToConfidentialHealthRecords && !q.currentAnnualSignedAgreement
def selected (q : MeansVerification) := uniqueVerificationYear q (recentRecordLabel q)
def issued (q : MeansVerification) (r : Response) : Outcome Exchange :=
  .ordinary ⟨if after q.verificationDate then "j" else "h", r⟩
def missing : Outcome Exchange := .needs "Verify the access date, permitted data and unique latest available year."

def exchange (q : MeansVerification) :=
  if !covered q then .outside
  else if !period q.verificationDate then missing
  else if !q.receivedFromAgencyForThisPerson then issued q .healthMustProvideNameAndNumber
  else if q.exchangeComplete then issued q .returnOrDestroy
  else if needsSignature q then issued q .obtainAgreement
  else if q.federallyProtectedTaxInformation then missing
  else match selected q with
    | none => missing
    | some v => issued q (.ftbMustSendWithIdentification (fields v))

def Pending (q : MeansVerification) (y : Outcome Exchange) : Prop :=
  (needsSignature q ∧ y = issued q .obtainAgreement) ∨
  (¬needsSignature q ∧ (
    ((q.federallyProtectedTaxInformation ∨ selected q = none) ∧ y = missing) ∨
    (¬q.federallyProtectedTaxInformation ∧ ∃ v,
      selected q = some v ∧ y = issued q (.ftbMustSendWithIdentification (fields v)))))

def Procedure (q : MeansVerification) (y : Outcome Exchange) : Prop :=
  (¬covered q ∧ y = .outside) ∨ (covered q ∧
    ((¬period q.verificationDate ∧ y = missing) ∨
     (period q.verificationDate ∧ (
      (¬q.receivedFromAgencyForThisPerson ∧ y = issued q .healthMustProvideNameAndNumber) ∨
      (q.receivedFromAgencyForThisPerson ∧ ((q.exchangeComplete ∧ y = issued q .returnOrDestroy) ∨
       (¬q.exchangeComplete ∧ Pending q y)))))))

theorem procedure_agrees (q : MeansVerification) (y : Outcome Exchange) :
    exchange q = y ↔ Procedure q y := by
  cases h : selected q <;> simp [exchange,Procedure,Pending,h] <;> grind

def verifyIncome (year : Nat) :=
  let q := meansTestExample "19548.2"
  {q with exchangeComplete := false, verificationDate := ⟨year,10,15⟩}
def records := rule Procedure exchange procedure_agrees (verifyIncome 2025)

theorem annual_signature_survives_change :
    exchange {verifyIncome 2025 with currentAnnualSignedAgreement := false} =
      .ordinary ⟨"h",.obtainAgreement⟩ ∧
    exchange {verifyIncome 2026 with currentAnnualSignedAgreement := false} =
      .ordinary ⟨"j",.obtainAgreement⟩ ∧
    exchange {verifyIncome 2025 with exchangeComplete := true} = .ordinary ⟨"h",.returnOrDestroy⟩ :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaAgency
