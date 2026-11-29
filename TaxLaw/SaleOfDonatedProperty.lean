import TaxLaw.QuidProQuoStatements
import TaxLaw.GiftDisposition
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity Sections
deriving instance Repr,ToJson,FromJson for DoneeRecords,Disposed

theorem when_donee_must_report (x : DoneeRecords) (v : Bool × Bool × Bool × Bool) :
    some (report6050L x)=some v ↔
       (v.1=true ↔ x.deductionClaimed ∧ ¬x.publiclyTraded ∧ 5000<x.totalSimilarItems ∧ x.disposedWithinThreeYears) ∧
       (v.2.1=true ↔ v.1 ∧ x.relatedUseOfApplicablePropertyCertified) ∧
       v.2.2.1=x.qualifiedIPDoneeYearIntersectsTenYears ∧
       (v.2.2.2=true ↔ v.1 ∨ v.2.2.1) := by
  rcases v with ⟨a,b,c,d⟩
  simp [report6050L];grind

def restored (ca : Bool) (x : Disposed × Signed) : Option Nat :=
  if x.1.first≤x.1.sale && x.1.first≤x.1.endYear && x.1.endYear<x.1.lastOfPeriod then
    some (restoredIncome ca x.1 x.2)
  else none

def saleCertification (ca : Bool) (s : Signed) : Prop :=
  s.officerWritingUnderPerjury ∧
    ((s.certifiesRelated ∧ (ca ∨ s.certifiesSubstantial) ∧ s.describesUseAndHowFurthered) ∨
      (s.statesOriginalIntent ∧ s.certifiesNowImpossibleOrInfeasible))

theorem included_in_sale_year (ca : Bool) (x : Disposed × Signed) (v : Nat) :
    restored ca x=some v ↔
      let d := x.1
      d.first≤d.sale ∧ d.first≤d.endYear ∧ d.endYear<d.lastOfPeriod ∧
      Rules.Clauses (subject6050L d.required6050L ∧ d.tangible ∧ d.doneeIdentifiedRelatedUse ∧
         d.donorBasis<d.claimedDeductionAllowed ∧ d.endYear<d.sale ∧ d.sale<d.lastOfPeriod)
         (saleCertification ca x.2) 0 (d.claimedDeductionAllowed-d.donorBasis) 0 v := by
  have h : preserves ca x.2 ↔ saleCertification ca x.2 := by
    simp [preserves,saleCertification,certification,description,frustrated,and_assoc]
  simp only [←h]
  simp [restored,restoredIncome,recapture,Rules.Clauses,applicableProperty,reportedProperty];grind

structure BasisOfGift where
  value : Nat
  allocatedBasis : Nat
  preparedOrPaidPreparation : Bool
  reproducesOrPreservesAnimal : Bool
  preparedToRecreateCharacteristics : Bool
  containsPartOfDeadAnimal : Bool
  taxidermyCostOnly : Nat
  deriving Repr,ToJson,FromJson

def deductedProperty (x : BasisOfGift) :=
  let special := x.preparedOrPaidPreparation && x.reproducesOrPreservesAnimal &&
       x.preparedToRecreateCharacteristics && x.containsPartOfDeadAnimal
  stateCorporationProperty x.value (if special then x.taxidermyCostOnly else x.allocatedBasis)

theorem value_less_hypothetical_gain (x : BasisOfGift) (v : Nat) :
    some (deductedProperty x)=some v ↔
       let limited := x.preparedOrPaidPreparation ∧ x.reproducesOrPreservesAnimal ∧
           x.preparedToRecreateCharacteristics ∧ x.containsPartOfDeadAnimal
       (limited → v=x.value-(x.value-x.taxidermyCostOnly)) ∧
       (¬limited → v=x.value-(x.value-x.allocatedBasis)) := by
  simp only [deductedProperty,stateCorporationProperty,Bool.and_eq_true,Option.some.injEq];grind

def saleStatement (substantial : Bool) : Disposed × Signed :=
  (⟨20240805,20250306,20241231,20270804,⟨true,false,18000,true,true,false⟩,true,true,false,18000,13000⟩,
    ⟨true,true,substantial,true,false,false⟩)
end TaxLaw.AnnualTaxLaw
