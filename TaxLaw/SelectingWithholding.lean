import TaxLaw.ReadingEveryParagraph
import TaxLaw.ImputedUnderpayments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive Supplement where
 | ordinary | overtime | commission | award | backPay | nondeductibleMove
 | otherSupplement | bonus | optionWages
 deriving Repr,ToJson,FromJson,DecidableEq

structure WageCheck where
  paid : Date
  residentOrServicesInState : Bool
  taxableHereCents : Nat
  typeOfPay : Supplement
  separateSupplementUsingFlatRate : Bool
  estimatedTaxAfter17054Cents : Nat
  deriving Repr,ToJson,FromJson

def bonusOrOptions (w : WageCheck) :=
  w.paid.year≥2002 && (w.typeOfPay == .bonus || w.typeOfPay == .optionWages)
def enhancedTable (w : WageCheck) := decide (w.paid.stamp≥20091101)
def useSupplement (w : WageCheck) :=
  w.residentOrServicesInState && w.paid.valid && w.paid.year≥1992 &&
    w.separateSupplementUsingFlatRate && w.typeOfPay  !=  .ordinary
def flat18663 (w : WageCheck) :=
  if !useSupplement w then 0 else
  if bonusOrOptions w then (if enhancedTable w then 1023 else 930)
  else if enhancedTable w then 660 else 600

-- Compare a periodic wage withholding target, before statutory
-- table rounding, to a separately paid qualifying supplement.
def payTarget (w : WageCheck) :=
  if !w.paid.valid || !w.residentOrServicesInState then 0
  else if useSupplement w then flat18663 w*w.taxableHereCents
  else (if enhancedTable w then 11000 else 10000)*w.estimatedTaxAfter17054Cents

inductive FinanceFirm where
 | depository1813c | institutionalParty1813u | creditUnionOrAssociatedParty | other
 deriving Repr,ToJson,FromJson,DecidableEq

structure BackupPayment where
  year : Nat
  amountCents : Nat
  federallyReportable : Bool
  otherFixedIncome18662 : Bool
  backupTriggerSubjectTo3406Exceptions : Bool
  interestOrDividend : Bool
  ordinaryLoanRelease : Bool
  issuer : FinanceFirm
  otherwiseArticleWithheldCents : Nat
  deriving Repr,ToJson,FromJson

def bankRelease (q : BackupPayment) := q.issuer  !=  .other && q.ordinaryLoanRelease
def backupHere (q : BackupPayment) :=
   q.year≥2010 && (q.federallyReportable || q.otherFixedIncome18662) &&
    q.backupTriggerSubjectTo3406Exceptions && !q.interestOrDividend && !bankRelease q
def withholding18664 (q : BackupPayment) :=
  if backupHere q then 700*q.amountCents else 10000*q.otherwiseArticleWithheldCents

theorem one_withholding_only (q : BackupPayment) (h : backupHere q) :
   withholding18664 q=700*q.amountCents := by simp [withholding18664,h]

inductive PaymentInstruction where
 | payeeIdentification (necessaryForArticleOrInformationReturn payerDemands : Bool)
 | wageTable (x : WageCheck)
 | backupPayment (x : BackupPayment)
 | calendarChange (chaptered operative : Nat) (specificRule : Bool)
 | certificateReview (required foundInvalid petitionPrescribedAndTimely reviewed : Bool)
 | refundRouting (agentWithheldArticleOr13020 writtenOnRemittance : Bool)
 | serveState (authorized exempt otherRequirements metAtAgencyBeforePresentation : Bool)
 deriving Repr,ToJson,FromJson

def paymentPlan : PaymentInstruction → Plan AuditOutcome
 | .payeeIdentification necessary demand =>
    sentence "18661" (clause (necessary ∧ demand) False
      (.instruct "Furnish recipient name, address and SSN or other taxpayer identification number."))
 | .wageTable w =>
    let applies := w.residentOrServicesInState && w.paid.valid
    let enhanced := enhancedTable w
    let rate := flat18663 w
    ⟨"18663",[
    [clause True False (.instruct "FTB supplies EDD tables annually or more often. Employers withhold by period accounting for 17054."),
     clause applies False (.scaledCents (payTarget w)),
     clause (¬w.paid.valid) False .dateOrTimeFactsNeeded],
    [clause (applies ∧ enhanced) (useSupplement w) (.rateBps 11000)],
    [clause (rate=600) False (.rateBps 600)],
    [clause (rate=660) False (.rateBps 660)],
    [clause True False (.check (w.typeOfPay  !=  .ordinary))],
    [clause (rate=930) False (.rateBps 930)],
    [clause (rate=1023) False (.rateBps 1023)]]⟩
 | .backupPayment x =>
    let active := backupHere x
    ⟨"18664",[
    [clause True False (.check (active))],
    [clause True False (.check (x.federallyReportable || x.otherFixedIncome18662))],
    [clause True False (.check (x.interestOrDividend || bankRelease x))],
    [clause True False (.check (x.interestOrDividend))],
    [clause True False (.check (bankRelease x))],
    [clause True False (.check (x.issuer  !=  .other))],
    [clause True False (.check (x.issuer == .depository1813c))],
    [clause True False (.check (x.issuer == .institutionalParty1813u))],
    [clause True False (.check (x.issuer == .creditUnionOrAssociatedParty))],
    [clause active False (.rateBps 700)],
    [clause True False (.scaledCents (withholding18664 x))],
    [clause active False (.instruct "Notify payee as prescribed by FTB forms and instructions.")],
    [clause True False (.check (decide (x.year≥2010)))]]⟩
 | .calendarChange enacted effective specific =>
    sentence "18665" (clause True specific (.year (max (enacted+1) effective)))
 | .certificateReview copies rejected request reviewed =>
    ⟨"18667",[
    [clause copies False (.instruct "Employer submits withholding exemption certificates to FTB."),
     clause rejected False (.instruct "FTB notifies employer and employee."),
     clause (rejected ∧ request) False (.instruct "Employee may seek review by written petition."),
     clause reviewed False (.instruct "FTB sends written decision to both employer and employee.")]]⟩
 | .refundRouting covered agent =>
    ⟨"18675",[
    [clause covered False (.instruct "Chapter 6 Articles 1 and 3 remedies available."),
     clause (covered ∧ agent) False (.instruct "Refund withholding agent on written request at remittance."),
     clause (covered ∧ ¬agent) False (.instruct "Refund directly to taxpayer.")]]⟩
 | .serveState authorized waived other served =>
    sentence "18676" (clause (authorized ∧ other) False (.check (waived || served)))

def supplementalPay (kind : Supplement) : WageCheck :=
  ⟨⟨2025,8,1⟩,true,1000000,kind,true,60000⟩
def backupRent : BackupPayment := ⟨2025,1000000,true,true,true,false,false,.other,70000⟩

theorem identical_checks :
    payTarget (supplementalPay .overtime)=66000*10000 ∧
    payTarget (supplementalPay .bonus)=102300*10000 ∧
    withholding18664 backupRent=70000*10000 := by decide +kernel


abbrev PaymentInstructionOutcome := Judgments AuditOutcome
abbrev paymentSourceRule := readPlan paymentPlan

theorem paymentSource_cases (k : String) (x : PaymentInstruction) (v : PaymentInstructionOutcome) :
    resolve (paymentSourceRule k) x=some v ↔ permits (paymentSourceRule k) x v :=
  prescribed_effect (paymentSourceRule k) x v
end TaxLaw.HouseholdCreditsLaw
