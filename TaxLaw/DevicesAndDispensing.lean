import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
def medicalTerms : Medical → Terms
 | .treatment item route => claim "6369" (medicinal item) (!given item route)
 | .freeDrugPackagingOrIngredients ok => claim "6369" ok
 | .hemodialysis item onOrder => claim "6369.1" onOrder (!medicinal item)
 | .mobility device personal => claim "6369.2" device (!personal)
 | .oxygen system personal => claim "6369.5" system (!personal)
 | .medicinalCannabis product patient certificate governmentID =>
     claim "6369.6" (product && patient) (!certificate || !governmentID)
 | .tag organization article => claim "6371" organization (!article)

theorem health_relief (x : Medical) :
 on (medicalSection x) (medicalRelief x)=(medicalTerms x).classify := by
 cases x <;> simp [medicalSection,medicalRelief,given,on,medicalTerms,Terms.classify,claim] <;> grind

def medicalUse (k : String) (x : Medical) := byNumber k (on (medicalSection x) (medicalRelief x))

theorem purchased_for_health (k : String) (x : Medical) (v : Effect) :
 medicalUse k x=some v ↔ entitlement (medicalTerms x) k v := by
 rw [medicalUse,health_relief,authorized_effect]

structure FootOrthosis where
 prescribedIndividually : Bool
 customFabricatedOnPositivePlasterOfPatientFoot : Bool
 neutralOrNearNeutralSubtalarJoint : Bool
 pronatedMidtarsalPosition : Bool
 castSupportsForefootPositionRelativeToRearfoot : Bool
 modelsAngularOsseousRelationships : Bool
 integralToLegBraceOrArtificialLeg : Bool
 writtenOrderFromPhysicianOrPodiatrist : Bool
 deriving Repr,ToJson,FromJson

def customMade (x : FootOrthosis) :=
 x.prescribedIndividually && x.customFabricatedOnPositivePlasterOfPatientFoot &&
 x.neutralOrNearNeutralSubtalarJoint && x.pronatedMidtarsalPosition &&
 x.castSupportsForefootPositionRelativeToRearfoot && x.modelsAngularOsseousRelationships

def writtenShoe (x : FootOrthosis) := x.writtenOrderFromPhysicianOrPodiatrist &&
 given (.footSupport (customMade x) x.integralToLegBraceOrArtificialLeg) .writtenPhysicianOrPodiatrist

theorem foot_order (x : FootOrthosis) (b : Bool) :
 some (writtenShoe x)=some b ↔
 (b ↔ x.writtenOrderFromPhysicianOrPodiatrist ∧ (customMade x ∨ x.integralToLegBraceOrArtificialLeg)) := by
 rw [Option.some.injEq,Bool.eq_iff_iff]
 simp only [writtenShoe,Bool.and_eq_true,foot_rx,iff_comm]

theorem qualifying_samples (medicine : Device) (provider onlyRx receiver : Bool)
 (regular : medicine ≠ .mammaryOrOstomy) :
 given medicine (.freeDrugs provider onlyRx receiver) ↔ medicinal medicine ∧ provider ∧ onlyRx ∧ receiver := by
 simp [given,regular,and_assoc]

theorem order_is_deemed (r : Furnished) :
 given .mammaryOrOstomy r ∧ given .insulinOrSyringe .pharmacistOnDiabetesDirection := by
 simp [given,medicinal]

def shoeExample (castMade : Bool) : FootOrthosis := ⟨true,castMade,true,true,true,true,false,true⟩
end TaxLaw.SaleExemptionsLaw
