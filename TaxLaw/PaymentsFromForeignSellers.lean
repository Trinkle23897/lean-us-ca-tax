import TaxLaw.SaleEscrow
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Withheld (Escrow Contract atClosing)

inductive CashHeld where
  | escrow (contract : Escrow)
  | agent (requiredUnderChapter3 paidAccordingToChapter : Nat)
  | failure (violatedChapter3 taxpayerLaterPaid : Bool) (unwithheldPrincipal interestAndAdditions : Nat)
  | recovery (chapter3Overpayment chapter65CreditOrRefund actuallyWithheld : Bool)
  | account (coveredIncome : Bool) (totalTaxCents actuallyWithheld : Nat)
  deriving Repr, ToJson, FromJson

inductive HoldingDuty where
  | outside
  | saleAmountsAndExposures (v : Contract)
  | liableIndemnified (grossLiability protectedPayments : Nat)
  | remainingExposure (principal interestAndAdditions : Nat)
  | refundAgent
  | actualWithholdingException
  | credit (returnMustIncludeIncomeUnder1462 : Bool) (creditedCents : Nat) (taxLessCredit : Int)
  deriving Repr, ToJson, DecidableEq

def afterClosing (tax held : Nat) : Int := (tax:Int) - (held:Int)

def holdingConsequences : String → CashHeld → Option (Resolution HoldingDuty)
  | k,.escrow q => do
    guard (["US:1445","18662","18668"].contains k)
    let v ← (atClosing q).toOption
    return .onlyWhen true .outside (.saleAmountsAndExposures v)
  | "US:1461",.agent due paid =>
    some (.onlyWhen (due>0) .outside (.liableIndemnified due (min due paid)))
  | "US:1463",.failure viol paid due additions =>
    some ⟨viol,paid,.outside,.remainingExposure due additions,.remainingExposure 0 additions⟩
  | "US:1464",.recovery overpaid under65 recovered =>
    some ⟨overpaid && under65,recovered,.outside,.refundAgent,.actualWithholdingException⟩
  | k,.account covered assessed held => do
    guard (["US:33","US:1462","19002"].contains k)
    return .onlyWhen covered .outside (.credit (k=="US:1462") held (afterClosing assessed held))
  | _,_ => none

theorem track_both_sets_of_payments (us ca u c : Nat) :
    afterClosing us u + afterClosing ca c = afterClosing (us+ca) (u+c) := by
  unfold afterClosing
  omega

theorem relief_and_interest (r n : Nat) :
    resolve (holdingConsequences "US:1463") (.failure true true r n) =
      some (.remainingExposure 0 n) := rfl

theorem cap_only_if_certified (s : Withheld.InterestSale) (amount : Nat)
    (cert : s.maxCertifiedCents = some amount) : Withheld.due1445 s ≤ amount :=
  Withheld.always_capped s amount cert

theorem home_rate_iff (home : Bool) (price : Nat) :
    Withheld.federalRate home price = 1000 ↔ home ∧ 300000 < price ∧ price ≤ 1000000 := by
  unfold Withheld.federalRate
  cases home <;> simp <;> grind

def noticeLapsed (paid : Bool) := CashHeld.escrow (Withheld.lacksNotice paid)

def sellerLied : CashHeld :=
  let q := Withheld.transferHome 300000 true true
  .escrow {q with reliedInGoodFaithOnUntrueSignedExemption:=true,
                  transferorKnowinglyFalseToAvoidWithholding:=true,transfereeOmittedPayment:=true}

theorem buyer_relied (v : Escrow) (base : Nat) (goodFaith : v.reliedInGoodFaithOnUntrueSignedExemption) :
    (Withheld.charges v base).buyerLiabilityCAIfFailureCents=0 ∧
    (Withheld.charges v base).escrowNoticeExposureCents=0 :=
  Withheld.reliance_protects_others v base goodFaith

theorem cash_credit (k : String) (x : CashHeld) (v : HoldingDuty) :
    resolve (holdingConsequences k) x=some v ↔ permits (holdingConsequences k) x v :=
  prescribed_effect (holdingConsequences k) x v
end TaxLaw.RealEstateLaw
