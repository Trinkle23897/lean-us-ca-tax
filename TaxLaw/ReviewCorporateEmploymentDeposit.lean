import TaxLaw.ReviewEvidence
import TaxLaw.PayrollRecoveryProcess

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

/-- Classification follows the source of the tax. Subtitle C includes
    withholding under chapter 24 as well as chapters 21, 22 and 23. -/
inductive DepositSource where
  | socialSecurityOrMedicare | railroad | unemployment | withholdingChapter24
  | outsideSubtitleC
  deriving Repr, ToJson, FromJson, DecidableEq

inductive ApplicantSize where
  | individual (netCents : Int)
  | estateAtDeath (netCents : Int)
  | trustAtClose (netCents : Int)
  | enterprise (netCents : Int) (employees : Nat)
  | exempt501c3OrMarketingCooperative (employees : Nat)
  deriving Repr, ToJson, FromJson

def meetsSizeLimit : ApplicantSize → Bool
  | .individual n | .estateAtDeath n | .trustAtClose n => n ≤ 200000000
  | .enterprise n e => n ≤ 700000000 && e ≤ 500
  | .exempt501c3OrMarketingCooperative e => e ≤ 500

structure DepositApplicant where
  source : DepositSource
  size : ApplicantSize
  dueCents : Nat
  timelyCents : Nat
  remainingPaidAfterDays : Nat
  firstNoticeAfterDays : Option Nat
  immediateDemandAfterDays : Option Nat
  reasonableCauseWithoutWillfulNeglect : Bool
  inadvertent : Bool
  firstQuarterRequiredToDepositAnyEmploymentTax : Bool
  firstDepositAfterRequiredChange : Bool
  returnTimely : Bool
  firstRequiredDepositSentToSecretary : Bool
  secretaryGrantedRelief : Bool
  timingAndAllocationVerified : Bool
  deriving Repr, ToJson, FromJson

def employmentDelay (x : DepositApplicant) : Payroll.Delay :=
  ⟨x.dueCents,x.timelyCents,x.remainingPaidAfterDays,x.firstNoticeAfterDays,
   x.immediateDemandAfterDays,x.reasonableCauseWithoutWillfulNeglect,x.inadvertent,
   x.source != .outsideSubtitleC &&
     (x.firstQuarterRequiredToDepositAnyEmploymentTax || x.firstDepositAfterRequiredChange),
   meetsSizeLimit x.size && x.returnTimely,x.firstRequiredDepositSentToSecretary,
   x.secretaryGrantedRelief,x.timingAndAllocationVerified⟩

def depositDecision (x : DepositApplicant) : Option Nat :=
  (Payroll.assess (employmentDelay x)).toOption.map (·.amountCents)

def depositReliefTerms (x : DepositApplicant) : List (Norm Effect) :=
  let t := employmentDelay x
  let amount := depositDecision x
  let failed := t.dueCents > t.depositedTimelyCents && t.inadvertent
  [clause True False (.finding "Employment tax imposed by subtitle C" (x.source != .outsideSubtitleC)),
   clause (failed && t.firstQuarterOrFirstDepositOnRequiredNewFrequency && t.meets7430AndReturnTimely)
     t.reasonableCauseAndNoWillfulNeglect (.right "The Secretary may waive under section 6656(c)."),
   clause (failed && t.firstDepositSentDirectToSecretary) t.reasonableCauseAndNoWillfulNeglect
     (.right "The Secretary may abate under section 6656(d)."),
   clause amount.isNone False (.missing "Reconcile payment timing, period allocation and any reported abatement."),
   clause amount.isSome False (.cents (amount.getD 0))]

def firstEmploymentDeposit : DepositApplicant :=
  let d := BusinessCreditsLaw.securedPayment.delay
  ⟨.withholdingChapter24,.enterprise 700000000 500,d.dueCents,d.depositedTimelyCents,
    d.daysUntilRemainingPaid,d.daysFromDueToFirstDelinquencyNotice,d.daysFromDueToImmediateDemand,
    false,true,true,false,true,false,false,true⟩

def employmentDeposit : Rule := rule depositReliefTerms firstEmploymentDeposit

theorem outside_subtitle_first_misdirected_deposit (x : DepositApplicant) :
    Payroll.discretionary (employmentDelay {x with source := .outsideSubtitleC}) =
      (x.inadvertent && x.firstRequiredDepositSentToSecretary) := by
  simp [Payroll.discretionary, employmentDelay]

theorem first_quarter_size_and_grant :
    let a := {firstEmploymentDeposit with secretaryGrantedRelief := true}
    depositDecision firstEmploymentDeposit = some 300000 ∧
    depositDecision a = some 0 ∧
    depositDecision {a with size := .enterprise 700000001 500} = none ∧
    depositDecision {a with size := .enterprise 700000000 501} = none ∧
    depositDecision {a with source := .outsideSubtitleC} = none ∧
    depositDecision {a with source := .outsideSubtitleC, firstRequiredDepositSentToSecretary := true} = some 0 :=
  by decide +kernel

end TaxLaw.ReviewCorporate
