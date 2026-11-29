import TaxLaw.DaysOfInsuranceExcise
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (Daily Chronic)
deriving instance Repr,ToJson,FromJson for Chronic
inductive Practitioner where
 | physician1861r1 | registeredProfessionalNurse | licensedSocialWorker | prescribed | other
 deriving Repr,DecidableEq,ToJson,FromJson
inductive CareKind where
 | diagnosticPreventiveTherapeuticCuringTreatingMitigatingOrRehabilitation
 | maintenanceOrPersonal (primaryNeededAssistanceForDisabilityOrCognition : Bool)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def serviceType : CareKind → Bool
 | .other => false
 | .maintenanceOrPersonal p => p
 | _ => true
structure Need where
 illness : Chronic
 certifier : Practitioner
 prescriber : Practitioner
 care : CareKind
 necessaryAndRequired : Bool
 furnishedUnderPrescription : Bool
 deriving Repr,ToJson,FromJson
def course (n : Need) :=
 let qualifies := Conform.ill n.illness && n.certifier != .other
 let necessary := serviceType n.care && n.necessaryAndRequired && n.certifier != .other
 (qualifies,Conform.service n.illness necessary (n.prescriber != .other && n.furnishedUnderPrescription))
def Certified (n : Need) :=
  n.illness.licensedCertificationLast12Months ∧ n.certifier≠.other ∧
    ((n.illness.substantialAssistanceNeeded.eraseDups.length≥2 ∧
        n.illness.inabilityFromFunctionalLossDays≥90) ∨ n.illness.equivalentDisability ∨
        n.illness.severeCognitionSubstantialSupervision)
theorem certified_and_prescribed (n : Need) (v : Bool × Bool) :
 some (course n)=some v ↔ (v.1=true ↔ Certified n) ∧
  (v.2=true ↔ v.1 ∧ n.prescriber≠.other ∧ n.furnishedUnderPrescription ∧
       n.necessaryAndRequired ∧ n.care≠.other ∧ n.care≠.maintenanceOrPersonal false) := by
 have k : serviceType n.care=true ↔ n.care≠.other ∧ n.care≠.maintenanceOrPersonal false := by
    cases n.care <;>simp [serviceType]
 have legal : Conform.ill n.illness=true ∧ n.certifier≠.other ↔ Certified n := by
    simp [Certified,Conform.ill];grind
 cases v;unfold course Conform.service;grind
def needsTwo (second : Daily) : Need :=
 ⟨⟨true,[.eating,second],90,false,false⟩,.registeredProfessionalNurse,.physician1861r1,
    .maintenanceOrPersonal true,true,true⟩
end TaxLaw.DefinitionLaw
