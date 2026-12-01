import TaxLaw.ReviewProcedureCommon
import TaxLaw.PaymentAtFinality
import TaxLaw.ExcisePaymentPlan

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

structure FinalityPlan where
  enteredInWriting : Date
  -- Amounts due on each date under the agreement for the remaining debt.
  installments : List (Date × Nat)
  otherTermsPerformed : Bool
  fraud : Bool
  deriving Repr, ToJson, FromJson

structure FinalityAccount where
  account : BalanceAtFinality
  agreement : Option FinalityPlan
  deriving Repr, ToJson, FromJson

def creditsUsable (basis : String) (x : BalanceAtFinality) :=
  let short := ["7670","60310"].contains basis && shortenedReview basis x.proceeding.originalSection
  let covered := ordinaryAssessment basis x.proceeding.originalSection || short
  let form := (finalityPayee basis).all (fun a =>
    x.payments.isEmpty || (a == x.remittancePayee && x.copyOfNoticeFiled && x.filedWithBoard))
  let receipts := x.payments.filter (fun p => p.day.stamp ≤ x.asOf.stamp)
  covered && form && x.payments.all (·.day.valid) &&
    (receipts.map (·.principalCents)).sum ≤ x.principalCents &&
    (receipts.map (·.chargesCents)).sum ≤ x.interestInDeterminationCents+x.penaltiesInDeterminationCents

def performedPlan (x : BalanceAtFinality) (p : FinalityPlan) (due : Date) (balance : Nat) :=
  let dates := p.enteredInWriting.valid && p.enteredInWriting.stamp ≤ x.asOf.stamp &&
    p.installments.all (fun (day,_) => day.valid && p.enteredInWriting.stamp ≤ day.stamp)
  let onTime := p.installments.all (fun (day,_) =>
    let required := (p.installments.filter (fun (d,_) => d.stamp ≤ day.stamp)).map Prod.snd
    let receipts := x.payments.filter (fun r =>
      due.stamp < r.day.stamp && r.day.stamp ≤ min day.stamp x.asOf.stamp)
    required.sum ≤ (receipts.map (fun r => r.principalCents + r.chargesCents)).sum)
  dates && !p.installments.isEmpty && p.otherTermsPerformed &&
    (p.installments.map Prod.snd).sum == balance && onTime

def planForgives (sectionNumber : String) (x : FinalityAccount) (due : Date) (balance : Nat) :=
  sectionNumber != "7713" && x.agreement.any (fun p =>
    let a := Procedure.agreement sectionNumber (sectionNumber == "6565")
      ⟨civilDay due, some (civilDay p.enteredInWriting),false,
        performedPlan x.account p due balance,false,none,p.fraud⟩
    a.relievePenaltyUnder.isSome)

-- Two named amounts preserve the statute's wording and CDTFA's published
-- administrative calculation. Differences are never added together.
structure FinalityResult where
  due : Date
  principalLeft : Nat
  chargesLeft : Nat
  determined : Nat
  manual : Nat
  forgiven : Bool
  deriving Repr, DecidableEq

def finalityResult (number basis : String) (x : FinalityAccount) : Option FinalityResult := do
  let q := x.account
  guard (creditsUsable basis q)
  let due ← redeterminationFinal basis q.proceeding
  let (assessed,administrative) ← penaltyAtFinality basis q
  let (principal,charges) ← unpaidAt q due
  return ⟨due,principal,charges,assessed,administrative,planForgives number x due (principal+charges)⟩

def finalityEvidence (number basis : String) (x : FinalityAccount) : Findings :=
  match finalityResult number basis x with
  | none => [showIf true (.missing "A covered determination past finality, valid credited dates and allocations, and any required payee, filing and notice copy.")]
  | some r =>
    let agree := r.determined == r.manual
    [showIf true (.date r.due),
     showIf true (.units "principal cents unpaid at finality" r.principalLeft),
     showIf true (.units "interest and penalties unpaid at finality, cents" r.chargesLeft),
     showIf true (.units "literal determination-base penalty, cents" r.determined),
     showIf true (.units "CDTFA CPPM Ch. 7 unpaid-tax-or-fee computation, cents" r.manual),
     showIf r.forgiven (.duty "Relieve the finality penalty under the applicable installment provision."),
     showIf (r.forgiven || agree) (.cents (if r.forgiven then 0 else r.manual)),
     showIf (!r.forgiven && !agree) (.conflict
       "The determined-amount and unpaid-tax readings differ. CDTFA uses the unpaid tax or fee for its bills. Verify the administering agency and any independent relief.")]

def performedExample (basis : String) : FinalityAccount :=
  ⟨debtExample basis,some ⟨⟨2025,7,16⟩,[(⟨2025,7,17⟩,6200)],true,false⟩⟩

def paidByFinality (basis : String) : FinalityAccount :=
  ⟨{debtExample basis with payments := [⟨⟨2025,7,16⟩,10000,200⟩]},none⟩

def finalityRule (number basis : String) :=
  ReviewEvidence.rule (finalityEvidence number basis)
    (if number == "7713" then paidByFinality basis else performedExample basis)

set_option maxRecDepth 12000 in
theorem determination_and_unpaid :
    finalityResult "6565" "6481" ⟨debtExample "6481",none⟩ =
      some ⟨⟨2025,7,16⟩,6000,200,1000,600,false⟩ ∧
    finalityResult "32305" "32271" (performedExample "32271") =
      some ⟨⟨2025,7,16⟩,6000,200,1020,600,true⟩ ∧
    finalityResult "7713" "7670" (paidByFinality "7670") =
      some ⟨⟨2025,7,16⟩,0,0,0,0,false⟩ := by decide +kernel

def planOn (day : Nat) (fraud : Bool) : FinalityAccount :=
  let a := {debtExample "6481" with
    asOf := ⟨2025,9,1⟩, payments := [⟨⟨2025,9,1⟩,10000,200⟩]}
  ⟨a,some ⟨⟨2025,8,day⟩,[(⟨2025,9,1⟩,10200)],true,fraud⟩⟩

set_option maxRecDepth 12000 in
theorem forty_five_days_and_fraud :
    planForgives "6565" (planOn 30 false) ⟨2025,7,16⟩ 10200 = true ∧
    planForgives "6565" (planOn 31 false) ⟨2025,7,16⟩ 10200 = false ∧
    planForgives "6565" (planOn 30 true) ⟨2025,7,16⟩ 10200 = false ∧
    planForgives "7713" (planOn 30 false) ⟨2025,7,16⟩ 10200 = false := by decide +kernel

end TaxLaw.ReviewProcedure
