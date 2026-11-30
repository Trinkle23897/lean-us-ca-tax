import TaxLaw.OrdinaryPaychecks

namespace TaxLaw.BusinessCreditsLaw
open Lean

structure PayPeriodTotals where
  earlier : EarlierPay
  lastPayment : Nat := 0
  required : PayrollCash := {}
  withheld : PayrollCash := {}
  federalPayments : List SourcePayment := []
  deriving Repr, ToJson

def addPayday (t : PayPeriodTotals) (q : WagePayment) : Option PayPeriodTotals := do
  guard (q.paidOn.stamp ≥ t.lastPayment)
  let y := t.earlier
  -- A cumulative request includes all ordinary pay in this calendar
  -- year. A part-year request can start a new continuous employment.
  match q.method with
  | .ordinary | .manualBracket => pure ()
  | .cumulative old =>
    guard (old.earlierPeriods == t.federalPayments.length &&
      old.earlierWithheldCents == t.withheld.federalIncome &&
      old.earlierWageCents == y.wages.federalIncome)
  | .partYear old .. =>
    guard (old.earlierPeriods ≤ t.federalPayments.length &&
      old.earlierWithheldCents ≤ t.withheld.federalIncome && old.earlierWageCents ≤ y.wages.federalIncome)
  let row ← paycheck y q
  let next := EarlierPay.mk (combineCash y.wages row.wages) (y.combinedSupplementalUS+q.supplemental.us)
    (y.regularWithheldThisOrLastYear || row.regularWithheldUS)
  let wagePaid := SourcePayment.mk .wage3402 q.paidOn q.paidOn row.employeeWithheld.federalIncome
  return ⟨next,q.paidOn.stamp,combineCash t.required row.required,combineCash t.withheld row.employeeWithheld,
    wagePaid::t.federalPayments⟩

/-- A corrected yearly W-2 can be entered directly without rebuilding
    a payroll. Dates are optional for ordinary annual attribution.
    Combining agents and predecessor/successor payers is per worker. -/
inductive WageEvidence where
  | statement (reportedWages actual : PayrollCash)
  | paydays (regularWithholdingLastYear : Bool) (earlierGroupSupplementCents : Nat) (events : List WagePayment)
  deriving Repr, ToJson, FromJson

structure WageJob where
  anonymousEmployer : Nat
  authority : PayrollAuthority
  evidence : WageEvidence
  roleAndAllCorrectedAmountsVerified : Bool
  deriving Repr, ToJson, FromJson

structure ReconciledW2 where
  wages : PayrollCash
  expectedAll : Option PayrollCash
  withheld : PayrollCash
  wages31 : List SourcePayment
  payer : CoveredPayer
  employerTaxCents : Nat
  deriving Repr, ToJson

def reportedOrComputed (job : WageJob) : Option ReconciledW2 := do
  guard (job.roleAndAllCorrectedAmountsVerified && job.authority != .rail)
  let (wages,expected,actual,receipts) ← match job.evidence with
    | .statement w a =>
      let yearEnd : California.Date := ⟨2025,12,31⟩
      pure (w,none,a,[SourcePayment.mk .wage3402 yearEnd yearEnd a.federalIncome])
    | .paydays regular group events => do
      guard (!events.isEmpty)
      let totals ← events.foldlM addPayday {earlier := ⟨{},group,regular⟩}
      pure (totals.earlier.wages,some totals.required,totals.withheld,totals.federalPayments.reverse)
  guard (wages.social ≤ wages.medicare)
  let wages := {wages with social := min 17610000 wages.social}
  let correct := payrollPercent wages.social 620
  -- Split employer errors from excessive withholding by unrelated
  -- employers. Section 6413(c) cannot reimburse a one-employer error.
  let error := if correct < 1091820 then actual.social-correct else 0
  let payer := CoveredPayer.mk job.anonymousEmployer job.authority (Payroll.dollars wages.social) actual.social error
  return ⟨wages,expected,actual,receipts,payer,regularUSTaxCents wages⟩

def salaryWorker (x : List ReconciledW2) : CoveredWorker :=
  ⟨x.map (·.payer),0,0,true,true,true⟩
def collectW2s (jobs : List WageJob) : Option (List ReconciledW2) := do
  let returns ← jobs.mapM reportedOrComputed
  guard (workerAmountsKnown (salaryWorker returns))
  return returns

def wagesReported (w : List ReconciledW2) := (w.map (·.wages)).foldl combineCash {}
def taxReported (w : List ReconciledW2) := (w.map (·.withheld)).foldl combineCash {}

def contributionWages (ws : List ReconciledW2) : Wages.W2 :=
  let w := wagesReported ws
  ⟨min 176100 (Payroll.dollars w.social),Payroll.dollars w.medicare⟩

/-- Form 8959 lines 19–22, including both spouses. For joint
    returns each employer's $200,000 collection trigger is separate. -/
def computedAdditionalCents (ws : List ReconciledW2) :=
  (taxReported ws).medicare-payrollPercent (wagesReported ws).medicare 145

def physicalW2 (tag gross federal state ssOver : Nat) : WageJob :=
  let w := checkWages gross
  let withheld := cumulativeTaxWages w
  let received := {withheld with
    federalIncome := federal*100,stateIncome := state*100,social := withheld.social+ssOver}
  ⟨tag,.privateFirm,.statement w received,true⟩

def firstTermPayday (extra : Nat) : WagePayment :=
  {wageStub 8 5800 with
    w4 := {extraCents := extra},
    method := .partYear januaryStart 181 31 184 true}

def partialYearJob (extra : Nat) : WageJob :=
  ⟨1,.privateFirm,.paydays false 0 [firstTermPayday extra],true⟩

theorem total_withheld_tracks_reports :
    (reportedOrComputed (partialYearJob 5000)).map (·.withheld.federalIncome) = some 5000 ∧
    (collectW2s [physicalW2 1 120000 17000 8500 25000,physicalW2 2 120000 17000 8500 0]).map
      (fun xs => (specialCredit (salaryWorker xs),wageRecoveryDue (salaryWorker xs))) = some (396180,25000) ∧
    (collectW2s [partialYearJob 0,partialYearJob 5000]).isSome = false := by decide +kernel

end TaxLaw.BusinessCreditsLaw
