import TaxLaw.ReadingEveryParagraph
import TaxLaw.DeficiencyOnTheReturn
import TaxLaw.ShareholderConsistency
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
structure TrustAmounts where
  splitInterest4947a2 : Bool
  solelyCharitable4947a1 : Bool
  claims642c : Bool
  distributeAllCurrentNet : Bool
  distributeAllCurrentTaxable : Bool
  deductedCents : Nat
  paidOutCents : Nat
  permanentlySetAsideCents : Nat
  paidPriorDeductionsCents : Nat
  outstandingAtStartCents : Nat
  paidFromPrincipalCumulativeCents : Nat
  incomeCents : Nat
  expensesCents : Nat
  beginAssetsCents : Nat
  beginLiabilitiesCents : Nat
  deriving Repr,ToJson,FromJson

def usIncomeDetails (q : TrustAmounts) :=
  q.claims642c && !q.splitInterest4947a2 && !q.solelyCharitable4947a1 && !q.distributeAllCurrentNet
def caIncomeDetails (q : TrustAmounts) :=
  q.claims642c && !q.distributeAllCurrentTaxable

-- Use independent findings for filing and consistency in each jurisdiction.
-- The estate or trust occupies the entity side of the K-1 comparison.
structure BeneficiaryEvidence where
  entityMustFile : Bool
  receivedDistribution : Bool
  allocatedItem : Bool
  heldByNominee : Bool
  reportedItem : Bool
  consistency : K1Evidence
  assessmentNeededCents : Nat
  deriving Repr,ToJson,FromJson

def beneficiaryStatement (b : BeneficiaryEvidence) :=
  b.entityMustFile && (b.receivedDistribution || b.allocatedItem)
def beneficiaryItem (b : BeneficiaryEvidence) := beneficiaryStatement b && b.reportedItem
def beneficiaryError (b : BeneficiaryEvidence) :=
  beneficiaryItem b && b.consistency.corporateReturnFiled &&
     b.consistency.treatmentPossiblyDiffers && !disclosed b.consistency

inductive TrustInformation where
 | federalTrustDetail (t : TrustAmounts)
 | stateTrustDetail (t : TrustAmounts)
 | federalOwnerDetail (b : BeneficiaryEvidence)
 | stateOwnerDetail (b : BeneficiaryEvidence)
 deriving Repr,ToJson,FromJson

def beneficiaryPlan : TrustInformation → Plan ComputationEffect
 | .federalTrustDetail t =>
   let needed := usIncomeDetails t
   ⟨"US:6034",[
    [clause t.splitInterest4947a2 False (.duty "Furnish required split-interest trust information.")],
    [clause t.claims642c (¬needed) (.duty "Furnish annual detail including the following accounts.")],
    [clause needed False (.cents t.deductedCents)],
    [clause needed False (.cents t.paidPriorDeductionsCents)],
    [clause needed False (.cents t.outstandingAtStartCents)],
    [clause needed False (.cents t.paidFromPrincipalCumulativeCents)],
    [clause needed False (.cents t.incomeCents),
     clause needed False (.cents t.expensesCents)],
    [clause needed False (.cents t.beginAssetsCents),
     clause needed False (.cents t.beginLiabilitiesCents),
     clause needed False (.cents (Int.ofNat t.beginAssetsCents-Int.ofNat t.beginLiabilitiesCents))],
    [clause True False (.found (t.distributeAllCurrentNet || t.solelyCharitable4947a1))],
    [clause True False (.found (t.distributeAllCurrentNet))],
    [clause True False (.found (t.solelyCharitable4947a1))]]⟩
 | .stateTrustDetail t =>
   let needed := caIncomeDetails t
   ⟨"18635",[
    [clause t.claims642c t.distributeAllCurrentTaxable (.duty "Furnish trust accounts as prescribed by the FTB.")],
    [clause needed False (.cents t.deductedCents),
     clause needed False (.cents t.paidOutCents),
     clause needed False (.cents t.permanentlySetAsideCents)],
    [clause needed False (.cents t.paidPriorDeductionsCents)],
    [clause needed False (.cents t.outstandingAtStartCents)],
    [clause needed False (.cents t.paidFromPrincipalCumulativeCents)],
    [clause needed False (.cents t.incomeCents),
     clause needed False (.cents t.expensesCents)],
    [clause needed False (.cents t.beginAssetsCents),
     clause needed False (.cents t.beginLiabilitiesCents),
     clause needed False (.cents (Int.ofNat t.beginAssetsCents-Int.ofNat t.beginLiabilitiesCents))],
    [clause True False (.found (t.distributeAllCurrentTaxable))]]⟩
 | .federalOwnerDetail b =>
   let needed := beneficiaryStatement b
   let s := b.consistency
   let item := beneficiaryItem b
   ⟨"US:6034A",[
    [clause needed False (.duty "Section 6012(a) fiduciary delivers prescribed return information to beneficiary or nominee by entity return deadline.")],
    [clause True False (.found (b.receivedDistribution))],
    [clause True False (.found (b.allocatedItem))],
    [clause needed False (.duty "Furnish prescribed information from the return.")],
    [clause True False (.found (b.heldByNominee))],
    [clause b.heldByNominee False (.duty "Give entity name and address of actual beneficiary and prescribed information.")],
    [clause b.heldByNominee False (.duty "Forward furnished information.")],
    [clause item (mayDiffer s) (.duty "Treat the item consistently with the estate or trust.")],
    [clause True False (.found (appearsDifferent s))],
    [clause True False (.found (s.corporateReturnFiled && s.treatmentPossiblyDiffers))],
    [clause True False (.found (!s.corporateReturnFiled))],
    [clause True False (.found (s.statementIdentifyingDifference))],
    [clause (item ∧ mayDiffer s) False (.duty "Consistency requirement lifted for this item.")],
    [clause True False (.found (scheduleReliance s))],
    [clause True False (.found (s.agencySatisfiedConsistentWithOwnerSchedule))],
    [clause True False (.found (s.electedScheduleReliance))],
    [clause True False (.found (beneficiaryError b))],
    [clause True False (.found (s.corporateReturnFiled && s.treatmentPossiblyDiffers))],
    [clause True False (.found (!disclosed s))],
    [clause (beneficiaryError b) False (.duty "Math error assessment under 6213(b)(1) without paragraph (2)."),
     clause (beneficiaryError b) False (.cents b.assessmentNeededCents)],
    [clause True False (.duty "Apply reported-item and applicable-entity definitions.")],
    [clause True False (.found (beneficiaryItem b))],
    [clause needed False (.duty "Compare to the beneficiary’s estate or trust.")],
    [clause (item ∧ s.negligenceOrDisregard) False (.duty "Refer to chapter 68 subchapter A part II additions to tax.")]]⟩
 | .stateOwnerDetail b =>
   let needed := beneficiaryStatement b
   let item := beneficiaryItem b
   ⟨"18635.5",[
    [clause True False (.duty "Apply section 6034A subject to modifications."),
     clause b.heldByNominee False (.duty "Nominee reports the beneficiary and forwards the entity information."),
     clause item (mayDiffer b.consistency) (.duty "Follow the estate or trust return.")],
    [clause needed False (.duty "Section 18505 fiduciary furnishes prescribed information by return deadline.")],
    [clause (beneficiaryError b) False (.duty "Apply mathematical error procedure under 19051."),
     clause (beneficiaryError b) False (.cents b.assessmentNeededCents)],
    [clause (item ∧ b.consistency.negligenceOrDisregard) False (.duty "Apply this part, chapter 4, article 7.")]]⟩

def charitableExample : TrustAmounts :=
  ⟨false,true,true,false,false,500000,300000,200000,100000,200000,145000,3000000,250000,50000000,700000⟩

def exampleBeneficiary (election : Bool) : BeneficiaryEvidence :=
  ⟨true,false,true,true,true,(sExample election).k1,60000⟩

theorem different_charitable_reports :
  !usIncomeDetails charitableExample && caIncomeDetails charitableExample := by decide +kernel

theorem item_without_cash :
  beneficiaryStatement (exampleBeneficiary true) ∧ ¬beneficiaryError (exampleBeneficiary true) ∧
    beneficiaryError (exampleBeneficiary false) := by decide +kernel


abbrev TrustInformationOutcome := Judgments ComputationEffect
abbrev beneficiariesAndTrustRule := readPlan beneficiaryPlan

theorem beneficiariesAndTrust_cases (k : String) (x : TrustInformation) (v : TrustInformationOutcome) :
    resolve (beneficiariesAndTrustRule k) x=some v ↔ permits (beneficiariesAndTrustRule k) x v :=
  prescribed_effect (beneficiariesAndTrustRule k) x v
end TaxLaw.HouseholdCreditsLaw
