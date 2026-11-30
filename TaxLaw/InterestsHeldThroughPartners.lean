import TaxLaw.AbroadPartner
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Withheld (SalePart Participation HeldBoth)

-- Non-PTP interest. Match the §864(c)(8) test before computing
-- withholding. 2025, no other exemption or overlapping §1445 duty.
structure SellerAffidavit where
  tinAndNonforeignStatusUnderPerjury : Bool
  actualKnowledgeOfFalsity : Bool
  noticeFromAgent : Bool
  requiredCopyNotSubmitted : Bool
  deriving Repr, ToJson, FromJson

def usableAffidavit (a : SellerAffidavit) :=
  a.tinAndNonforeignStatusUnderPerjury && !a.actualKnowledgeOfFalsity &&
                 !a.noticeFromAgent && !a.requiredCopyNotSubmitted

structure TransferTerms where
  anyGainEffectivelyConnectedUnder864c8 : Bool
  amountRealized : Nat
  certificate : SellerAffidavit
  reducedWithholdingCents : Option Nat
  actuallyWithheldCents : Nat
  interestOnFailureCents : Nat
  distributedCents : Nat
  deriving Repr, ToJson, FromJson

def transferInputs (q : TransferTerms) : SalePart :=
   ⟨q.anyGainEffectivelyConnectedUnder864c8,usableAffidavit q.certificate,q.amountRealized,
     q.reducedWithholdingCents,q.actuallyWithheldCents,q.interestOnFailureCents,q.distributedCents⟩

inductive PartnerPayments where
 | allocated (income : Participation)
 | exit (facts : TransferTerms)
 | paid (foreignDeemedDistributionRulesApply : Bool) (sharePaidCents : Nat) (paidAt endOfPartnershipYear : Date)
 deriving Repr, ToJson, FromJson

inductive PartnerBalances where
 | outside
 | twoWithholdings (v : HeldBoth)
 | foreignPartnerCredit (cents : Nat) (yearContaining deemedDistribution : Date)
 deriving Repr, ToJson, DecidableEq

def interestsPaid (k : String) : PartnerPayments → Option (Resolution PartnerBalances)
  | .allocated p => do
    guard (k=="US:1446" || k=="18666")
    let .ecti _ := p.taxable | none
    let y ← (Withheld.partnership p).toOption
    return .onlyWhen true .outside (.twoWithholdings y)
  | .exit q => do
    guard (k=="US:1446" || k=="18666")
    let inputs := transferInputs q
    guard (q.actuallyWithheldCents≤Withheld.transferDue inputs)
    let y := Withheld.holding .individual (.transfer inputs) false
    return .onlyWhen true .outside (.twoWithholdings y)
  | .paid covered n day last => do
    guard ((k=="US:33" || k=="US:1446") && day.valid && last.valid)
    return .onlyWhen covered .outside
           (.foreignPartnerCredit n last (if day.stamp < last.stamp then day else last))

theorem only_reliable (a : SellerAffidavit) :
   usableAffidavit a ↔
     a.tinAndNonforeignStatusUnderPerjury ∧ a.actualKnowledgeOfFalsity=false ∧
     a.noticeFromAgent=false ∧ a.requiredCopyNotSubmitted=false := by
  simp [usableAffidavit,and_assoc]

theorem omitted_transfer_rule (p : Withheld.Partner) (q : TransferTerms) (b : Bool) :
   let y := Withheld.holding p (.transfer (transferInputs q)) b
   y.californiaRequiredCents = 0 ∧ y.withheldOnNextDistributionCents ≤ q.distributedCents :=
  Withheld.california_excludes_transfer p (transferInputs q) b

theorem charge_distributions_once (p : Withheld.Partner) (s : SalePart)
    (missed : s.transfereePreviouslyWithheldCents < Withheld.transferDue s) (b : Bool) :
    let y := Withheld.holding p (.transfer s) b
    y.withheldOnNextDistributionCents + y.balanceAfterDistributionCents + s.transfereePreviouslyWithheldCents =
       Withheld.transferDue s + s.interestUntilNowCents := by
  have due : 0 < Withheld.transferDue s-s.transfereePreviouslyWithheldCents := by omega
  simp only [Withheld.holding,due,↓reduceIte]
  omega

def foreignExit (warned : Bool) : PartnerPayments :=
  .exit ⟨true,150000,⟨true,false,warned,false⟩,none,0,if warned then 3800 else 0,250000⟩

theorem notice_changes_successor :
   resolve (interestsPaid "18666") (foreignExit true) =
    some (.twoWithholdings ⟨1500000,0,250000,1253800,1500000⟩) ∧
   resolve (interestsPaid "18666") (foreignExit false) =
    some (.twoWithholdings ⟨0,0,0,0,0⟩) := by decide +kernel

theorem partnership_duty (k : String) (x : PartnerPayments) (v : PartnerBalances) :
    resolve (interestsPaid k) x=some v ↔ permits (interestsPaid k) x v :=
  prescribed_effect (interestsPaid k) x v
end TaxLaw.RealEstateLaw
