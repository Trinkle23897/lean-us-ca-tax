import TaxLaw.PensionPayCertificates
import TaxLaw.BackupTriggerDates
import TaxLaw.PayrollTaxReturns
import TaxLaw.RetirementIncome

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure NonWageReturn where
  /-- Include pension income after basis recovery and the taxable part of
      reportable payments. Gross broker proceeds are not taxable gains. -/
  original : WageHousehold
  pensions : List PensionCheck
  otherPayments : List BackupCheck
  deriving Repr, ToJson, FromJson

structure PayeeResult where
  pensions : List PensionPosting
  backup : List BackupAmounts
  onlyNewFederalWithholdingCents : Nat
  onlyNewCaliforniaWithholdingCents : Nat
  annualChapter24AndExcessCredit : Nat × Nat
  returns : HomeownerAccount
  deriving Repr, DecidableEq, ToJson

def nonWageReturn (q : NonWageReturn) : Option PayeeResult := do
  guard q.original.taxableIncomeAndOtherClaimsReconciled
  let pensions ← q.pensions.mapM pensionCheckPosting
  let backup ← q.otherPayments.mapM backupAmounts
  let payments := (q.pensions.zipWith (fun p h =>
    SourcePayment.mk .otherChapter24 p.day p.day h.federalReceiptCents) pensions) ++
    (q.otherPayments.zipWith (fun p h => SourcePayment.mk .backup3406 p.day p.day h.actualFederalCents) backup)
  let us := (payments.map (·.creditCents)).sum
  let ca := (pensions.map (·.stateReceiptCents)).sum + (backup.map (·.actualStateCents)).sum
  let x := {q.original with
    otherFederal := q.original.otherFederal++payments,otherStateWithholdingCents := q.original.otherStateWithholdingCents+ca}
  if !(x.first.isEmpty && x.spouse.isEmpty) then
    let out ← filePayroll x
    return ⟨pensions,backup,us,ca,out.section31Dollars,out.applied⟩
  let start := California.Date.mk 2025 1 1
  guard (x.otherFederal.all (fun p => p.received.valid2025 && p.withheld.valid2025 && p.source != .wage3402))
  let journal := WithholdingLedger.mk [start] start x.otherFederal none none true
  let posted ← credit31Amounts journal
  let app := x.application
  let prior := app.payments.getD (familyPayments 0 0)
  let fed ← withholdingDeposits journal prior.federal
  let state := Payroll.dollars x.otherStateWithholdingCents
  let taxes := app.income.localTaxes?.getD noWageDeposits
  guard ((prior.california.withheld == 0 || prior.california.withheld == state) &&
    (taxes.caWithholding == 0 || taxes.caWithholding == state))
  let newIncome := {app.income with localTaxes? := some {taxes with caWithholding := state}}
  let payments := {prior with federal := fed,california := {prior.california with withheld := 0}}
  let filed ← fileHomeCredits {app with income := newIncome,payments := some payments}
  return ⟨pensions,backup,us,ca,posted,filed⟩

def payerReceiptsRule (k : String) (q : NonWageReturn) : Option (Resolution PayeeResult) := do
  guard (["US:3405","US:3406"].contains k)
  let r ← nonWageReturn q
  return .onlyWhen true r r

theorem payerReceipts_exact (k : String) (q : NonWageReturn) (r : PayeeResult) :
    resolve (payerReceiptsRule k) q = some r ↔ permits (payerReceiptsRule k) q r :=
  prescribed_effect _ _ _

def jointPensionChecks (extra : Nat) : NonWageReturn :=
  let old := annualWorker true []
  let p := {pensionIncomeCheck with
    day := ⟨2025,12,31⟩,receivedExceptEmployerStock := 1200,amountExcludable := 100,
    effectiveW4P := some ⟨{status := .married,extraCents := extra},0⟩}
  let owner := {old with application := {old.application with income := Pension.bill 0}}
  ⟨owner,[p],[underreportedInterest]⟩

def validationExample (second : Bool) : BackupCheck :=
  {underreportedInterest with
    category := .proceeds6045,amount := 1500,incorrectNotice := some ⟨2025,10,8⟩,
    secondIncorrectNoticeInThreeYears := second,furnishedOn := some ⟨2025,11,1⟩}

theorem second_b_notice_requires_validation :
    (backupAmounts (validationExample false)).map (·.usCents) = some 0 ∧
    (backupAmounts (validationExample true)).map (·.usCents) = some 36000 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem deposit_reaches_household :
    (nonWageReturn (jointPensionChecks 5000)).map (·.annualChapter24AndExcessCredit.2) = some 338 ∧
    (nonWageReturn (jointPensionChecks 0)).map (·.annualChapter24AndExcessCredit.2) = some 288 :=
  by decide +kernel

inductive PayeeQuestions where
  | pension (facts : PensionCheck)
  | backup (facts : BackupCheck)
  deriving Repr, ToJson, FromJson

def nonWageTaxPlan : PayeeQuestions → Plan TradeEffect
  | .pension x => ⟨"US:3405",pensionCheckRows x⟩
  | .backup x => ⟨"US:3406",allBackupRows x⟩

abbrev nonWageTaxRule := readPlan nonWageTaxPlan
theorem nonWageTax_cases (k : String) (x : PayeeQuestions) (v : Judgments TradeEffect) :
    resolve (nonWageTaxRule k) x = some v ↔ permits (nonWageTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
