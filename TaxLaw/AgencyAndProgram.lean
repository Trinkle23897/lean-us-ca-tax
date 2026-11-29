import TaxLaw.RescueAndRetirement
namespace TaxLaw.ProtectedLaw
open Lean
open Redress
deriving instance Repr,ToJson,FromJson for Redress.Coverage,Benefit,Welfare,Alaska,FederalExemption
deriving instance Repr,ToJson,DecidableEq for Transfer
def onlyMedical (x : Benefit) :=
 if healthCovered x then some (incremental x) else none
theorem residual_benefit (x : Benefit) (v : Nat) :
 onlyMedical x=some v ↔ x.providerAndCareQualified ∧
 (x.memberSpouseOrDependent ∨ x.code=.supplementFederal ∨ x.code=.IHSprogram) ∧
 v+x.alreadyExcludedOrDeductible=x.value := by
 simp [onlyMedical,healthCovered,incremental];grind
inductive Sponsor
 | tribalGovernment | agencyOrInstrumentality | ancsaRegional | ancsaVillage | other
 deriving DecidableEq,Repr,ToJson,FromJson
def generalWelfare (x : Sponsor × Welfare) :=
 if x.1 != .other && eligibleWelfare x.2 then some x.2.amount else none
theorem participation_and_services (x : Sponsor × Welfare) (v : Nat) :
 generalWelfare x=some v ↔
 (x.1=.tribalGovernment ∨ x.1=.agencyOrInstrumentality ∨ x.1=.ancsaRegional ∨ x.1=.ancsaVillage) ∧
 x.2.tribalGovernmentProgramIncludingEstablishedCustom ∧ x.2.memberSpouseOrDependent ∧
 x.2.guidelinesFavorNoGoverningMember ∧ x.2.generallyAvailableUnderGuidelines ∧
 x.2.promotesWelfareNotLavish ∧
 (x.2.compensation → x.2.culturalItemReimbursementOrHonorariumForTransmittingCulture) ∧ v=x.2.amount := by
 cases h : x.1 <;> simp [generalWelfare,eligibleWelfare,h] <;> grind
-- Which parts of §152 apply when testing dependent status?
-- Inputs match one subparagraph (or its descendants).
def keep152 (x : String × Nat × String) :=
 !(x.1=="b" && (x.2.1==1 || x.2.1==2)) && !(x.1=="d" && x.2.1==1 && x.2.2=="B")
theorem three_omissions (x : String × Nat × String) (v : Bool) :
 some (keep152 x)=some v ↔
 (v=false ↔ (x.1="b" ∧ x.2.1∈[1,2]) ∨ x=("d",1,"B")) := by
 rcases x with ⟨a,n,b⟩;cases v <;> simp [keep152] <;> grind
inductive NativeDefinition
 | tribe | organization | medicalCare | accidentHealthPlanOrInsurance | lavishGuidelines
 deriving Repr,ToJson,FromJson,DecidableEq
def consult (medical : Bool) (x : NativeDefinition) : Option String :=
 match medical,x with
 | true,.tribe => some "45A(c)(6)"
 | true,.organization => some "Indian Self-Determination and Education Assistance Act 4(l)"
 | true,.medicalCare => some "213"
 | true,.accidentHealthPlanOrInsurance => some "105"
 | false,.lavishGuidelines => some "Secretary must establish with consultation of Tribal Advisory Committee"
 | _,_ => none
theorem external_meaning (medical : Bool) (x : NativeDefinition) (v : String) :
 consult medical x=some v ↔
 ((medical=true ∧ [(NativeDefinition.tribe,"45A(c)(6)"),(.organization,
    "Indian Self-Determination and Education Assistance Act 4(l)"),(.medicalCare,"213"),
    (.accidentHealthPlanOrInsurance,"105")].contains (x,v)) ∨
  (¬medical ∧ x=.lavishGuidelines ∧ v="Secretary must establish with consultation of Tribal Advisory Committee")) := by
 cases x <;> cases medical <;> simp [consult,eq_comm]
def honor (culture : Bool) : Sponsor × Welfare :=
 (.agencyOrInstrumentality,⟨true,true,true,true,true,true,culture,750⟩)
end TaxLaw.ProtectedLaw
