import TaxLaw.ProjectCreditTerms
import TaxLaw.CoveredPayroll
import TaxLaw.PaymentsLedger

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive PayrollAuthority where
  | privateFirm | federal3122 | guam3125 | samoa3125 | dc3125 | state3125
  | covered218 | american3121l | rail
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Consolidate forms from the same employer or agent. Include only
    employee OASDI or its RRTA equivalent in the withholding column. -/
structure CoveredPayer where
  employerTag : Nat
  authority : PayrollAuthority
  wagesOrRailPay : Nat
  taxCents : Nat
  erroneousWithinAnnualLimit : Nat
  deriving Repr, ToJson, FromJson

structure CoveredWorker where
  payers : List CoveredPayer
  otherListedOverpaymentsCents : Nat
  cannotAdjustCents : Nat
  refundClaimWithinPeriod : Bool
  creditAllowedUnder31b : Bool
  wagesIdentityAndRecoveryRoutesVerified : Bool
  deriving Repr, ToJson, FromJson

def adjustedEmployeeTax (p : CoveredPayer) := p.taxCents-p.erroneousWithinAnnualLimit
def payerWages (p : CoveredPayer) := min 176100 p.wagesOrRailPay
def recoverWorker (q : CoveredWorker) := Payroll.recover (q.payers.map adjustedEmployeeTax)
def wageRecoveryDue (q : CoveredWorker) :=
  q.otherListedOverpaymentsCents + (recoverWorker q).recoverFromPayersCents +
    (q.payers.map CoveredPayer.erroneousWithinAnnualLimit).sum
def workerAmountsKnown (q : CoveredWorker) :=
  q.wagesIdentityAndRecoveryRoutesVerified && decide (q.payers.map CoveredPayer.employerTag).Nodup &&
   q.payers.all (fun p => p.erroneousWithinAnnualLimit ≤ p.taxCents) &&
   q.cannotAdjustCents ≤ wageRecoveryDue q &&
   ((recoverWorker q).specialCreditCents == 0 || (q.payers.map payerWages).sum > 176100)
def specialCredit (q : CoveredWorker) :=
  if workerAmountsKnown q && q.creditAllowedUnder31b then (recoverWorker q).specialCreditCents else 0

theorem one_payer_no_special_credit (q : CoveredWorker) (p : CoveredPayer) (one : q.payers = [p]) :
    specialCredit q = 0 := by
  simp [specialCredit,recoverWorker,one,(Payroll.claim_against_payer (adjustedEmployeeTax p)).1]

structure WageReturnClaim where
  worker : CoveredWorker
  credit3302 : Nat
  previouslyAllowed3302 : Nat
  deriving Repr, ToJson, FromJson

def socialProtectionRows (x : WageReturnClaim) : CreditRows :=
  let q := x.worker
  let ok := workerAmountsKnown q
  let has := fun category => q.payers.any (fun p => p.authority == category)
  let agency := fun (v : PayrollAuthority) => [countWhen (ok && has v) (q.payers.filter (·.authority == v)).length]
  [[clause ok False (.cents (wageRecoveryDue q-q.cannotAdjustCents)),
    note ok "Interest-free adjustment of §§3101, 3111, 3201, 3221 or 3402 excess.",
    requireReview (!ok) "Verify separately returning agencies, wages, OASDI and tier 1 amounts and employer errors."],
   agency .federal3122,
   [note (has .guam3125 || has .samoa3125) "Governors and authorized agents filing separate returns."],
   agency .dc3125,agency .state3125,
   [clause (ok && q.cannotAdjustCents > 0) (!q.refundClaimWithinPeriod) (.cents q.cannotAdjustCents)],
   [clause ok False (.cents (recoverWorker q).specialCreditCents),
    clause ok False (.cents (specialCredit q)),note ok "Test each spouse separately, including eligible railroad compensation."],
   agency .federal3122,
   [note (has .covered218) "Equivalent employment tax under state §218 agreement, even if unremitted."],
   [note (has .american3121l) "§3121(l) American employer agreement and equivalent tax, even if unremitted."],
   agency .guam3125,agency .samoa3125,agency .dc3125,agency .state3125,
   [money (x.previouslyAllowed3302 ≤ x.credit3302) (x.credit3302-x.previouslyAllowed3302),
    note (x.previouslyAllowed3302 < x.credit3302) "Unused allowable FUTA credit is an interest-free overpayment."]]

def twoPayers : CoveredWorker :=
  ⟨[⟨1,.privateFirm,180000,1116000,0⟩,⟨2,.state3125,30000,186000,0⟩],0,0,true,true,true⟩

theorem separate_recovery_routes :
    wageRecoveryDue twoPayers = 24180 ∧ specialCredit twoPayers = 186000 ∧
    workerAmountsKnown {twoPayers with payers := twoPayers.payers ++ twoPayers.payers} = false := by
  decide +kernel

end TaxLaw.BusinessCreditsLaw
