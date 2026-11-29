import TaxLaw.TaxableMenu
namespace TaxLaw.ExclusionLaw
open Lean
structure PlanYear where
 employerMaintainsUnderSection : Nat
 someOfYearExclusionApplies : Bool
 filingSuspendedForThisPlanAndYear : Bool
 additionalReturnPrescribedForRepresentativeGroupIncludingEmployer : Bool
 multiemployerPlanSecretaryDeterminesPlanHoldsInformationUnderAgreement : Bool
 deriving Repr,ToJson,FromJson
structure BenefitReports where
 keepNecessaryRecords : Bool
 statutoryAnnual : Bool
 annualAfterSuspension : Bool
 additionalAsPrescribed : Bool
 multiemployerPlanSuppliesRequiredPlanHeldInfo : Bool
 deriving Repr, ToJson, DecidableEq

-- Notice 2002-24. Check any later guidance effective for the
-- particular plan year before setting the suspension input.
-- An additional request must itself be effective under (c).
def applicableReports (x : PlanYear) : BenefitReports :=
 let records:=[79,105,106,125,127,129,137].contains x.employerMaintainsUnderSection
 let file:=records && x.someOfYearExclusionApplies
 let due:=file && !x.filingSuspendedForThisPlanAndYear
 ⟨records,file,due,due && x.additionalReturnPrescribedForRepresentativeGroupIncludingEmployer,
  records && x.multiemployerPlanSecretaryDeterminesPlanHoldsInformationUnderAgreement⟩
def Records (x : PlanYear) (v : BenefitReports) : Prop :=
 (v.keepNecessaryRecords ↔ x.employerMaintainsUnderSection∈[79,105,106,125,127,129,137]) ∧
 (v.statutoryAnnual ↔ x.someOfYearExclusionApplies ∧ v.keepNecessaryRecords) ∧
 (v.annualAfterSuspension ↔ v.statutoryAnnual ∧ ¬x.filingSuspendedForThisPlanAndYear) ∧
 (v.additionalAsPrescribed ↔ v.annualAfterSuspension ∧
       x.additionalReturnPrescribedForRepresentativeGroupIncludingEmployer) ∧
 (v.multiemployerPlanSuppliesRequiredPlanHeldInfo ↔ v.keepNecessaryRecords ∧
       x.multiemployerPlanSecretaryDeterminesPlanHoldsInformationUnderAgreement)
theorem annual_and_records (x : PlanYear) (v : BenefitReports) :
 some (applicableReports x)=some v ↔ Records x v := by
 rcases v with ⟨a,b,c,d,e⟩
 simp only [Option.some.injEq,applicableReports,Records,BenefitReports.mk.injEq,
    sameAnswer a,sameAnswer b,sameAnswer c,sameAnswer d,sameAnswer e,Bool.and_eq_true,Bool.not_eq_true',
    List.contains_iff_mem]
 grind

-- No employer or employee identifiers are collected.
structure ReportContents where
 filedAtTimeAndInMannerPrescribed : Bool
 numberEmployedEligibleAndParticipating : Bool
 highlyCompensatedCountAmongEachOfThoseThree : Bool
 costForTheYear : Bool
 employerNameAddressIdentificationAndBusinessType : Bool
 deriving Repr,ToJson,FromJson
def filedFringes (x : ReportContents) :=
 x.filedAtTimeAndInMannerPrescribed && x.numberEmployedEligibleAndParticipating &&
 x.highlyCompensatedCountAmongEachOfThoseThree && x.costForTheYear &&
 x.employerNameAddressIdentificationAndBusinessType
theorem all_fields (x : ReportContents) (v : Bool) :
 some (filedFringes x)=some v ↔ (v=true ↔ x.filedAtTimeAndInMannerPrescribed ∧
 x.numberEmployedEligibleAndParticipating ∧ x.costForTheYear ∧
 x.employerNameAddressIdentificationAndBusinessType ∧ x.highlyCompensatedCountAmongEachOfThoseThree) := by
 simp [filedFringes,sameAnswer v];grind

def rule125 (regulationsNecessaryToCarryOutThisSection : Bool) : Option Mandate :=
 if regulationsNecessaryToCarryOutThisSection then some .prescribe else none
theorem necessary_rules (n : Bool) (v : Mandate) :
 rule125 n=some v ↔ n ∧ v=.prescribe := by simp [rule125,eq_comm]
end TaxLaw.ExclusionLaw
