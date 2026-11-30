import TaxLaw.ReadingEveryParagraph
import TaxLaw.DeficiencyOnTheReturn
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- A deduction for donated readily quoted securities is outside the
-- special appraisal bar. The other valuation rules still apply.
inductive DonationValuation where
 | ordinary | substantial | gross
 deriving Repr,DecidableEq,ToJson,FromJson

structure AppraisalProof where
  deduction170 : Bool
  readilyQuotedSecurityAtDonation : Bool
  level : DonationValuation
  appraisal170f11E : Bool
  appraiser170f11E : Bool
  goodFaithInvestigation : Bool
  deriving Repr,ToJson,FromJson

def charitableProperty6664 (x : AppraisalProof) :=
  x.deduction170 && !x.readilyQuotedSecurityAtDonation

def valuationBar (x : AppraisalProof) :=
  charitableProperty6664 x && (x.level == .gross ||
    (x.level == .substantial && !(x.appraisal170f11E && x.appraiser170f11E && x.goodFaithInvestigation)))

structure AdviceOpinion where
  materialOrganizerOrRelated : Bool
  paidByMaterialAdviser : Bool
  contingentBenefitFee : Bool
  disqualifyingFinancialInterest : Bool
  unreasonableFactualOrLegalAssumption : Bool
  unreasonableReliance : Bool
  relevantFactsOmitted : Bool
  failsOtherPrescribedRequirements : Bool
  deriving Repr,ToJson,FromJson

def barredAdviser (o : AdviceOpinion) :=
  o.materialOrganizerOrRelated || o.paidByMaterialAdviser || o.contingentBenefitFee || o.disqualifyingFinancialInterest
def barredOpinion (o : AdviceOpinion) :=
  o.unreasonableFactualOrLegalAssumption || o.unreasonableReliance || o.relevantFactsOmitted ||
   o.failsOtherPrescribedRequirements

structure CauseEvidence where
  reasonableCause : Bool
  goodFaith : Bool
  noneconomic6662b6 : Bool
  easement6662b10 : Bool
  donation : AppraisalProof
  disclosed6011 : Bool
  failurePenaltyRescinded6707Ad : Bool
  substantialAuthority : Bool
  moreLikelyThanNotBasedOnFilingFactsAndLaw : Bool
  meritsAlone : Bool
  independentBasisForBelief : Bool
  opinionsSupportingBelief : List AdviceOpinion
  deriving Repr,ToJson,FromJson

def ordinaryCause (e : CauseEvidence) :=
  e.reasonableCause && e.goodFaith && !e.noneconomic6662b6 && !e.easement6662b10 && !valuationBar e.donation
def adequate6664 (e : CauseEvidence) := e.disclosed6011 || e.failurePenaltyRescinded6707Ad
def soundBelief (e : CauseEvidence) :=
  e.moreLikelyThanNotBasedOnFilingFactsAndLaw && e.meritsAlone &&
    (e.independentBasisForBelief || e.opinionsSupportingBelief.any fun o => !barredAdviser o && !barredOpinion o)
def reportableDefense (e : CauseEvidence) :=
   e.reasonableCause && e.goodFaith && !e.noneconomic6662b6 && adequate6664 e &&
     e.substantialAuthority && soundBelief e

theorem noneconomic_blocks_both (e : CauseEvidence) (h : e.noneconomic6662b6) :
    ordinaryCause e=false ∧ reportableDefense e=false := by simp [ordinaryCause,reportableDefense,h]

structure Underpayment where
  taxpayerFiledOtherThan6020b : Bool
  imposed : ImposedAndRefundable
  shown : ImposedAndRefundable
  previouslyAssessedOrCollectedNotShown : Nat
  repayments : Repayments
  deriving Repr,ToJson,FromJson

-- Excess claimed withholding or prepayments can reduce the amount
-- shown under Treasury Reg. 1.6664-2(c)(1), unlike section 6211(b)(1).
def shown6664 (u : Underpayment) :=
   signedTaxBeforePayments u.shown - Int.ofNat (u.shown.estimated31and33orTerminationPayments -
     u.imposed.estimated31and33orTerminationPayments)
def underpaid (u : Underpayment) :=
   deficiencyDelta (signedTaxBeforePayments u.imposed) (shown6664 u)
      u.previouslyAssessedOrCollectedNotShown (rebates6211 u.repayments)

inductive PenaltyDefense where
 | reasonableDefense (u : Underpayment) (e : CauseEvidence)
 deriving Repr,ToJson,FromJson

-- Report whether any proffered opinion has each defect. A defect in
-- one opinion does not vitiate a different, independently usable basis.
def defensePlan : PenaltyDefense → Plan ComputationEffect
 | .reasonableDefense u e =>
    let app := e.donation
    let anyOp := e.opinionsSupportingBelief.any
    ⟨"US:6664",[
    [clause True False (.cents (underpaid u))],
    [clause True False (.cents (shown6664 u + Int.ofNat u.previouslyAssessedOrCollectedNotShown))],
    [clause True False (.cents (shown6664 u))],
    [clause True False (.cents u.previouslyAssessedOrCollectedNotShown)],
    [clause True False (.cents (rebates6211 u.repayments))],
    [clause True False (.cents (signedTaxBeforePayments u.imposed)),
     clause True False (.refer "Count liability-based rebates and use negative refundable credits.")],
    [clause (¬u.taxpayerFiledOtherThan6020b) False .noPenalty],
    [clause (e.reasonableCause ∧ e.goodFaith) (¬ordinaryCause e) (.duty "Except this portion from 6662 and 6663 subject to special bars including 6662(e)(3)(D).")],
    [clause True False (.found (e.noneconomic6662b6 || e.easement6662b10))],
    [clause True False (.found (valuationBar app))],
    [clause True False (.found (app.appraisal170f11E && app.appraiser170f11E))],
    [clause True False (.found (app.goodFaithInvestigation))],
    [clause True False (.refer "Determine charitable property and appraisal status for this exception.")],
    [clause True False (.found (charitableProperty6664 app))],
    [clause True False (.found (app.appraisal170f11E))],
    [clause True False (.found (app.appraiser170f11E))],
    [clause (e.reasonableCause ∧ e.goodFaith) (¬reportableDefense e) (.duty "Except this portion from 6662A.")],
    [clause True False (.found (e.noneconomic6662b6))],
    [clause True False (.found (adequate6664 e && e.substantialAuthority && soundBelief e))],
    [clause True False (.found (adequate6664 e))],
    [clause True False (.found (e.substantialAuthority))],
    [clause True False (.found (soundBelief e))],
    [clause (¬e.disclosed6011 ∧ e.failurePenaltyRescinded6707Ad) False (.duty "Treat the disclosure condition as satisfied.")],
    [clause True False (.found (soundBelief e))],
    [clause True False (.found (e.moreLikelyThanNotBasedOnFilingFactsAndLaw && e.meritsAlone))],
    [clause True False (.found (e.moreLikelyThanNotBasedOnFilingFactsAndLaw))],
    [clause True False (.found (e.meritsAlone))],
    [clause (anyOp (fun o => barredAdviser o || barredOpinion o)) False (.duty "Disregard each disqualified opinion when determining reasonable belief.")],
    [clause True False (.found (anyOp barredAdviser))],
    [clause True False (.found (anyOp barredOpinion))],
    [clause True False (.found (anyOp barredAdviser))],
    [clause True False (.found (anyOp AdviceOpinion.materialOrganizerOrRelated))],
    [clause True False (.found (anyOp AdviceOpinion.paidByMaterialAdviser))],
    [clause True False (.found (anyOp AdviceOpinion.contingentBenefitFee))],
    [clause True False (.found (anyOp AdviceOpinion.disqualifyingFinancialInterest))],
    [clause True False (.found (anyOp barredOpinion))],
    [clause True False (.found (anyOp AdviceOpinion.unreasonableFactualOrLegalAssumption))],
    [clause True False (.found (anyOp AdviceOpinion.unreasonableReliance))],
    [clause True False (.found (anyOp AdviceOpinion.relevantFactsOmitted))],
    [clause True False (.found (anyOp AdviceOpinion.failsOtherPrescribedRequirements))]]⟩

def weakCause : CauseEvidence :=
  ⟨false,true,false,false,⟨false,false,.ordinary,false,false,false⟩,false,false,false,false,false,false,[]⟩
def advisedBelief (contingent : Bool) :=
  { weakCause with
     reasonableCause:=true,disclosed6011:=true,substantialAuthority:=true,
     moreLikelyThanNotBasedOnFilingFactsAndLaw:=true,meritsAlone:=true,
     opinionsSupportingBelief:=[⟨false,false,contingent,false,false,false,false,false⟩] }
def understatedBy (cents : Nat) : Underpayment :=
  ⟨true,⟨2000000+cents,[],1000000⟩,⟨2000000,[],1000000⟩,0,[]⟩

theorem contingency_disqualifies_opinion :
  reportableDefense (advisedBelief false) ∧ ¬reportableDefense (advisedBelief true) ∧
    reportableDefense {advisedBelief true with independentBasisForBelief:=true} := by decide +kernel


abbrev PenaltyDefenseOutcome := Judgments ComputationEffect
abbrev causeAndGoodFaithRule := readPlan defensePlan

theorem causeAndGoodFaith_cases (k : String) (x : PenaltyDefense) (v : PenaltyDefenseOutcome) :
    resolve (causeAndGoodFaithRule k) x=some v ↔ permits (causeAndGoodFaithRule k) x v :=
  prescribed_effect (causeAndGoodFaithRule k) x v
end TaxLaw.HouseholdCreditsLaw
