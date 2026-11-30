import TaxLaw.FranchiseErroneousPayment
import TaxLaw.CaliforniaTaxDeficiency
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure MathOmission where
  disclosedCents : Nat
  correctedTaxCents : Nat
  omittedForArithmeticError : Nat
  mailedErrorNoticeToTaxpayer : Bool
  deriving Repr, ToJson, FromJson
def taxFromArithmetic (q : MathOmission) :=
  if q.mailedErrorNoticeToTaxpayer then
    min q.omittedForArithmeticError (q.correctedTaxCents-q.disclosedCents) else 0
def arithmeticRows (src : String) (q : MathOmission) : Plan Effect :=
  let amount := taxFromArithmetic q
  ⟨src,[[clause (amount > 0) False (.instruction "Assess and collect as for a deficiency. This math-error notice creates neither a deficiency assessment nor a right of protest or appeal."),
         clause (amount > 0) False (.cents amount)]]⟩
theorem mathematical_error_limited_to_excess (q : MathOmission) :
    taxFromArithmetic q ≤ q.correctedTaxCents - q.disclosedCents := by
  unfold taxFromArithmetic
  split <;> omega

inductive DepositAffidavit where
  | noticeToInstitution (incorrectNumberAndOtherAccountReported : Bool)
  | custody (taxpayerHasControl representativeHasControl : Bool)
  | reimbursement (taxpayerRepaid representativeRepaid : Bool)
  deriving Repr, ToJson, FromJson
def affidavitBasis : DepositAffidavit → Nat
  | .noticeToInstitution true => 1
  | .custody false false => 2
  | .reimbursement false false => 3
  | _ => 0
structure WrongDeposit where
  payment : ErrantPayment
  agencyError : Bool
  designatedOnFiledReturn : Bool
  enteredIncorrectAccount : Bool
  enteredIncorrectRouting : Bool
  incorrectEntryCausedNonreceipt : Bool
  receivedByTaxpayerDirectlyOrIndirectly : Bool
  ftbMadeFindings : Bool
  writtenRequestForProof : Bool
  taxpayerAffidavitsDelivered : List DepositAffidavit
  deficiencyOfPayee : Option DeficiencyAccount
  deficiencyAttributedToTransfer : Nat
  deriving Repr, ToJson, FromJson
def otherAccountDeposit (q : WrongDeposit) :=
  let p := q.payment
  p.transfer == .directDeposit && p.payeeIsThirdParty && p.made.valid && p.made.year ≥ 2009 &&
   !q.agencyError && p.cause != .agency
def claimantEntryError (q : WrongDeposit) :=
  [.taxpayer,.preparer,.electronicReturnOriginator].contains q.payment.cause &&
   (q.enteredIncorrectAccount || q.enteredIncorrectRouting) && q.incorrectEntryCausedNonreceipt
-- Test each diverted portion separately, including split direct deposits.
def foundMisdirection (q : WrongDeposit) :=
  otherAccountDeposit q && q.ftbMadeFindings && q.designatedOnFiledReturn && claimantEntryError q &&
   !q.receivedByTaxpayerDirectlyOrIndirectly && recoverablePrincipal q.payment > 0
def depositProof (q : WrongDeposit) :=
  !q.writtenRequestForProof || q.taxpayerAffidavitsDelivered.any (fun a => affidavitBasis a != 0)
def collectionDemand (q : WrongDeposit) : Option Date := do
  let p := q.payment
  guard (recoverablePrincipal p > 0 && (p.ftbDeterminedError || foundMisdirection q))
  let d ← p.demand
  guard (d.noticeAndDemandMailedToPayee && (!foundMisdirection q || d.lastKnownAddress))
  let date ← demandMadeOn p
  guard (withinRefundRecovery p date)
  return date
def restoredTaxCredit (q : WrongDeposit) : Option (Date × Nat) :=
  if foundMisdirection q && depositProof q then
    (collectionDemand q).map (fun d => (d,recoverablePrincipal q.payment)) else none
def protestableDemand (q : WrongDeposit) :=
  let amount := (q.deficiencyOfPayee.bind californiaDeficiency).getD 0
  if (collectionDemand q).isSome then
    min amount (min q.deficiencyAttributedToTransfer (recoverablePrincipal q.payment)) else 0
def depositRecoveryRows (src : String) (q : WrongDeposit) : Plan Effect :=
  let p := q.payment
  let applied := p.made.valid && recoverablePrincipal p > 0 && (p.ftbDeterminedError || foundMisdirection q)
  let sent := collectionDemand q
  let effective := restoredTaxCredit q
  let deadline := refundRecoveryDay p
  let supported := foundMisdirection q
  let candidate := otherAccountDeposit q
  let evidence (n : Nat) (why : String) :=
    directRow (supported && q.taxpayerAffidavitsDelivered.any (fun a => affidavitBasis a == n)) why
  ⟨src,[
    [clause applied False (.instruction "Demand within the later of two years after transfer and the NPA mailing period. After notice and demand assess and collect under §19051."),
     clause (applied && deadline.isSome) False (.deadline (deadline.getD p.made)),
     clause (applied && deadline.isNone && !npaOpen p.assessment) False (.review "Verify the NPA period before demanding repayment beyond two years."),
     clause sent.isSome False (.cents (recoverablePrincipal p)),
     clause (protestableDemand q > 0) False
       (.instruction "Protest and appeal attach to the deficiency-assessable amount despite any other time bar."),
     clause (protestableDemand q > 0) False (.cents (protestableDemand q)),
     clause (sent.isSome && q.deficiencyAttributedToTransfer > 0 && (q.deficiencyOfPayee.bind californiaDeficiency).isNone)
       False (.review "Verify the payee's §19043 figures before determining protest and appeal rights.")] ++ erroneousChargeRow applied p,
    [clause candidate False (.instruction "Direct deposit into another person's account is within the misdirection definition."),
     clause (p.transfer == .directDeposit && (q.agencyError || p.cause == .agency)) False
       (.instruction "An FTB error falls under subdivision (a) only.")],
    directRow supported "FTB has found all four conditions for the misdirected portion.",
    directRow (candidate && q.designatedOnFiledReturn) "Filed return designates at least one direct deposit.",
    directRow (candidate && claimantEntryError q) "The taxpayer, preparer or electronic originator entered an incorrect account or routing number, causing nonreceipt.",
    directRow (candidate && !q.receivedByTaxpayerDirectlyOrIndirectly) "Taxpayer received none of this portion, directly or indirectly.",
    directRow (candidate && recoverablePrincipal p > 0) "Recipient was not entitled to this portion.",
    [clause (supported && q.writtenRequestForProof) False (.instruction "Before credit, the taxpayer must supply at least one listed affidavit requested by FTB in writing."),
     clause (supported && !depositProof q) False (.instruction "Hold the taxpayer credit pending the requested proof.")],
    evidence 1 "Taxpayer attests to informing the institution of the number error and that the state deposited into an account the taxpayer does not own directly or indirectly.",
    evidence 2 "Taxpayer attests that neither taxpayer nor representative has direct or indirect custody or control.",
    evidence 3 "Taxpayer attests that neither taxpayer nor representative received reimbursement from any source.",
    directRow supported "FTB must mail notice and demand to the recipient at the last known address under subdivision (a).",
    [clause effective.isSome False (.instruction "Credit the taxpayer's account effective on mailing to the payee."),
     clause effective.isSome False (.deadline ((effective.map Prod.fst).getD p.made)),
     clause effective.isSome False (.cents (recoverablePrincipal p))],
    directRow (p.transfer == .directDeposit && p.made.valid && p.made.year ≥ 2009)
      "Deposit on or after January 1, 2009 meets the subdivision (b) time condition."]⟩
def redirectedToStranger : WrongDeposit :=
  let p := {issuedToThirdParty with
    paidOrCredited := 36500, portionDueToThisPayee := 0, transfer := .directDeposit,
    cause := .preparer,ftbDeterminedError := false}
  ⟨p,false,true,false,true,true,false,true,true,[.custody false false],none,0⟩
theorem recover_before_credit :
    let q := redirectedToStranger
    let pending := {q with taxpayerAffidavitsDelivered := [.custody false true]}
    restoredTaxCredit q = some (⟨2025,6,2⟩,36500) ∧ collectionDemand pending = some ⟨2025,6,2⟩ ∧
    restoredTaxCredit pending = none ∧
    restoredTaxCredit {pending with writtenRequestForProof := false} = restoredTaxCredit q ∧
    protestableDemand {q with deficiencyOfPayee := some deficiencyExample,deficiencyAttributedToTransfer := 700} = 500 ∧
    restoredTaxCredit {q with agencyError := true} = none ∧
    collectionDemand {q with payment := {q.payment with demand := some ⟨⟨2025,6,2⟩,true,true,false⟩}} = none :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
