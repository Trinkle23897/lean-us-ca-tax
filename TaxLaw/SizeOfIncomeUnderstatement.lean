import TaxLaw.ReadingEveryParagraph
import TaxLaw.AmountOfTransactionUnderstatement
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive ReturnEntity where
 | individual | sCorp | personalHolding542 | otherCorporation
 deriving Repr,ToJson,FromJson,DecidableEq

def corporateThreshold (ca : Bool) (t : ReturnEntity) :=
  t == .otherCorporation || (ca && t == .personalHolding542)

inductive EnergyRatio where
 | notDisallowed | disallowed45X | disallowed45Y | disallowed48E
 deriving Repr,ToJson,FromJson,DecidableEq

structure RequiredTax where
  starts : Date
  filer : ReturnEntity
  requiredCents : Nat
  deduction199A : Bool
  ratioOverstatement : EnergyRatio
  deriving Repr,ToJson,FromJson

-- Pub. L. 119-21 §70512(l)(1): years BEGINNING after July 4, 2025.
-- An EnergyRatio variant other than notDisallowed requires disallowance
-- for overstating the §7701(a)(52) material assistance cost ratio.
def enhancedReview (q : RequiredTax) :=
  q.starts.valid && q.starts.stamp>20250704 && q.ratioOverstatement  !=  .notDisallowed

def reviewPercent (ca : Bool) (q : RequiredTax) :=
  if !ca && enhancedReview q then 1
  else if !ca && !corporateThreshold false q.filer && q.deduction199A then 5
  else 10

-- 1/10,000 cent units throughout; compare BEFORE rounding.
def percentThreshold (ca : Bool) (q : RequiredTax) := 100 * reviewPercent ca q * q.requiredCents
def corporateFloorDollars (ca : Bool) := if ca then 2500 else 10000
def corporateMaxDollars (ca : Bool) := if ca then 5000000 else 10000000
def firstLimit (ca : Bool) (q : RequiredTax) :=
  max (percentThreshold ca q) ((if corporateThreshold ca q.filer then corporateFloorDollars ca else 5000)*1000000)
def substantialLimit (ca : Bool) (q : RequiredTax) :=
  if corporateThreshold ca q.filer then min (firstLimit ca q) (1000000*corporateMaxDollars ca)
  else firstLimit ca q

inductive ShelterForm where
 | entity | investmentPlan | otherArrangement
 deriving Repr,ToJson,FromJson,DecidableEq

structure Position where
  understatementCents : Nat
  substantialAuthority : Bool
  adequatelyDisclosed : Bool
  reasonableBasis : Bool
  multiPartyFinancingNotClearlyReflectingCorporateIncome : Bool
  shelterForm : Option ShelterForm
  significantTaxAvoidancePurpose : Bool
  deriving Repr,ToJson,FromJson

def sheltered (p : Position) := p.shelterForm.isSome && p.significantTaxAvoidancePurpose
def basisAccepted (company : Bool) (p : Position) :=
  p.reasonableBasis && !(company && p.multiPartyFinancingNotClearlyReflectingCorporateIncome)
def acceptedPosition (company : Bool) (p : Position) :=
  !sheltered p && (p.substantialAuthority || (p.adequatelyDisclosed && basisAccepted company p))

-- The starting amounts exclude 6662A items and, in California, 19774
-- items. Protected ordinary positions are disjoint and do not overlap
-- the separately identified 2000 teacher retention credit.
structure IncomeComparison where
  threshold : RequiredTax
  requiredWithoutSpecialItems : Int
  shownWithoutSpecialItems : Int
  rebates : Repayments
  positions : List Position
  teacher17052_2Cents : Nat
  disputes : List DisputedPortion
  deriving Repr,ToJson,FromJson

def teacher2000 (q : IncomeComparison) :=
 if q.threshold.starts.valid && q.threshold.starts.year==2000 then q.teacher17052_2Cents else 0
def protectedPositions (q : IncomeComparison) :=
  ((q.positions.filter (acceptedPosition (q.threshold.filer  !=  .individual))).map (·.understatementCents)).sum
def originalGap (q : IncomeComparison) :=
  deficiencyDelta q.requiredWithoutSpecialItems q.shownWithoutSpecialItems 0 (rebates6211 q.rebates)
def ordinaryGap (ca : Bool) (q : IncomeComparison) :=
  originalGap q - protectedPositions q - (if ca then teacher2000 q else 0)
def specialGap (ca : Bool) (q : IncomeComparison) :=
  (q.disputes.map (reportableAmount ca)).sum + (if ca then (q.disputes.map noneconomicAmount).sum else 0)
def combinedGap (ca : Bool) (q : IncomeComparison) :=
  10000*ordinaryGap ca q + specialGap ca q
def isSubstantial (ca : Bool) (q : IncomeComparison) :=
   q.threshold.starts.valid && combinedGap ca q > substantialLimit ca q.threshold
def ordinaryChargeBase (ca : Bool) (q : IncomeComparison) :=
  if isSubstantial ca q then ordinaryGap ca q else 0

theorem counted_once (ca : Bool) (q : IncomeComparison) (h : isSubstantial ca q) :
   10000*ordinaryChargeBase ca q = combinedGap ca q - specialGap ca q := by
  simp [ordinaryChargeBase,h,combinedGap]

theorem size_exactly_at_limit (ca : Bool) (q : IncomeComparison)
    (equal : combinedGap ca q = substantialLimit ca q.threshold) :
    isSubstantial ca q=false := by simp [isSubstantial,equal]

def corpShortfall (gap : Nat) : IncomeComparison :=
  ⟨⟨⟨2025,1,1⟩,.otherCorporation,2000000,false,.notDisallowed⟩,
    2000000,2000000-Int.ofNat gap,[],[],0,[]⟩

theorem company_floors :
  !isSubstantial true (corpShortfall 250000) &&
   isSubstantial true (corpShortfall 250001) &&
   !isSubstantial false (corpShortfall 250001) := by decide +kernel

def newYearEnergy (day : Nat) : RequiredTax :=
  ⟨⟨2025,7,day⟩,.individual,100000000,true,.disallowed45Y⟩

theorem apply_by_first_day :
    reviewPercent false (newYearEnergy 4)=5 ∧ reviewPercent false (newYearEnergy 5)=1 ∧
    reviewPercent true (newYearEnergy 5)=10 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
