import TaxLaw.CreditOrCashRefund
import TaxLaw.GivingRules
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
inductive Verdict where
  | juryAcceptedAndRecorded | courtOnWaiver | pleaOfGuilty | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive ContributionKind where
  | postsecondary170 | keyFoundation170 | edgeNetworkBusiness162 | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq

structure SchoolPayment where
  begins : Nat
  expense : ContributionKind
  chargedComplaintInMassachusetts : Option String
  title18ArisingFromThatCharge : Bool
  disposition : Verdict
  allAppealsExhausted : Bool
  unlawfulDeductionFoundInFinalJudgment : Bool
  unlawfulDeductionFoundByFTB : Bool
  deriving Repr, ToJson, FromJson

def schoolBar (q : SchoolPayment) :=
 q.chargedComplaintInMassachusetts.any fun id =>
    barred ⟨q.begins,q.expense != .unrelated,id,
      q.title18ArisingFromThatCharge && q.allAppealsExhausted && q.disposition != .other,
      q.unlawfulDeductionFoundInFinalJudgment || q.unlawfulDeductionFoundByFTB⟩

def Disqualified (q : SchoolPayment) :=
  q.begins≥20140101 ∧ q.expense≠.unrelated ∧
   (∃ id, q.chargedComplaintInMassachusetts=some id ∧ id∈complaints) ∧
   q.title18ArisingFromThatCharge ∧ q.disposition≠.other ∧ q.allAppealsExhausted ∧
    (q.unlawfulDeductionFoundInFinalJudgment ∨ q.unlawfulDeductionFoundByFTB)

theorem guilt_is_one_condition (q : SchoolPayment) (v : Bool) :
    some (schoolBar q)=some v ↔ (v=true ↔ Disqualified q) := by
  cases h : q.chargedComplaintInMassachusetts <;> cases v <;>
    simp [schoolBar,Disqualified,barred,h] <;> grind

def AidAcknowledged (p : Proofs) :=
   (∃ d, p.received=some d ∧ d.valid ∧ d.stamp≤min p.filed.stamp p.dueIncludingExtension.stamp) ∧
    p.cashOrPropertyDescription ∧ p.goodsAndServicesDisclosure ∧ p.estimateOrReligiousStatementIfRequired

theorem first_deadline (p : Proofs) : generalReceipt p ↔ AidAcknowledged p := by
  cases h:p.received <;> simp [generalReceipt,timely,AidAcknowledged,h]; grind

def substantiation (ca : Bool) (p : Gift) :=
  substantiated ca (isMoney p.item) p.donorFund (sponsor p.recipient p.nonIntegratedIII)
     (fair p.item) p.federal p.california

def Written (ca : Bool) (p : Gift) :=
  (isMoney p.item → p.federal.moneyBankOrDoneeRecord ∨ (ca ∧ p.california.moneyBankOrDoneeRecord)) ∧
  (250≤fair p.item → AidAcknowledged p.federal ∨ (ca ∧ AidAcknowledged p.california)) ∧
  (p.donorFund ∧ ¬ca → sponsor p.recipient p.nonIntegratedIII ∧ timely p.federal ∧ p.federal.donorFundControlStatement)

theorem proof_required_in_each_place (ca : Bool) (p : Gift) (v : Bool) :
    some (substantiation ca p) = some v ↔ (v=true ↔ Written ca p) := by
  cases ca <;> cases v <;>
   simp [substantiation,substantiated,Written,ordinaryProof,advisedProof,←first_deadline] <;> grind

theorem three_thresholds (x : Appraisal) (v : Bool) :
    some (requiredAppraisal x)=some v ↔
     (v=false ↔ ¬x.reasonableCauseNoWillfulNeglect ∧
        ((500<x.similarItemsClaimAllDonees ∧ ¬x.cNotCloselyHeldOrPersonalService ∧ ¬x.describedOnReturn) ∨
         (5000<x.similarItemsClaimAllDonees ∧ ¬x.exemptFromAppraisal ∧ ¬x.obtainedAndReportedQualifiedAppraisal) ∨
         (500000<x.similarItemsClaimAllDonees ∧ ¬x.exemptFromAppraisal ∧ ¬x.attached))) := by
   cases v <;> simp [requiredAppraisal] <;> grind

def specifiedSchool (appealed : Bool) : SchoolPayment :=
   ⟨20250101,.keyFoundation170,some "19-CR-10081-IT",true,.pleaOfGuilty,!appealed,false,true⟩
def groupedArtwork (value : Nat) : Appraisal := ⟨value,false,false,true,false,true,false⟩
end TaxLaw.AnnualTaxLaw
