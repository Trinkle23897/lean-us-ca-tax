import TaxLaw.FireClaims
namespace TaxLaw.ExclusionLaw
open Lean
inductive FireOffice where
  | analystKincade | analystZogg | jointPowers | emergencyServices
  deriving DecidableEq, Repr, ToJson, FromJson

structure PublicMeasure where
  officeAndProgram : FireOffice
  deliveryDate : California.Date
  deliveredLegislatureWrittenAnd9795 : Bool
  beneficiaryDataAvailableOrEstimateFeasible : Bool
  relevantBeneficiariesReported : Bool
  fundsAvailable : Bool
  aggregateReported : Bool
  deriving Repr, ToJson, FromJson

-- Analyst reports cover estimated claimants under the individual
-- and corporate provisions, and an aggregate estimate of settlements.
-- JPA counts individuals, OES individuals AND entities, who took
-- funds and may be eligible, and reports funds distributed.
def published (offices : List FireOffice) (x : PublicMeasure) : Option Bool :=
 if !offices.contains x.officeAndProgram || !x.deliveryDate.valid then none else
 let (day,alwaysAggregate) := match x.officeAndProgram with
 | .jointPowers => (decide (x.deliveryDate.stamp≤20291201),false)
 | .emergencyServices => (decide (x.deliveryDate.stamp≤20311201),false)
 | _ => (x.deliveryDate.stamp==20281201,true)
 some (day && x.deliveredLegislatureWrittenAnd9795 &&
   (!x.beneficiaryDataAvailableOrEstimateFeasible || x.relevantBeneficiariesReported) &&
   (!(x.fundsAvailable || alwaysAggregate) || x.aggregateReported))
def TimelyMeasure (x : PublicMeasure) : Prop :=
 x.deliveredLegislatureWrittenAnd9795 ∧
 (x.beneficiaryDataAvailableOrEstimateFeasible → x.relevantBeneficiariesReported) ∧
 (x.fundsAvailable → x.aggregateReported) ∧
 match x.officeAndProgram with
 | .jointPowers => x.deliveryDate.stamp≤20291201
 | .emergencyServices => x.deliveryDate.stamp≤20311201
 | _ => x.deliveryDate.stamp=20281201 ∧ x.aggregateReported
theorem each_report (offices : List FireOffice) (x : PublicMeasure) (v : Bool) :
 published offices x=some v ↔ x.officeAndProgram∈offices ∧ x.deliveryDate.valid ∧
 (v=true ↔ TimelyMeasure x) := by
 have h (u : Bool) : u=v ↔ (v=true ↔ u=true) := by cases u <;> cases v <;> simp
 cases s : x.officeAndProgram <;> simp [published,TimelyMeasure,h,s] <;> grind

def reportDate (o : FireOffice) (day : Nat) : PublicMeasure :=
 ⟨o,⟨2028,12,day⟩,true,false,false,true,true⟩

structure SharedFireData where
  requestedByJointPowersAuthority : Bool
  availableExcludedAmountDataWithin17138_8c : Bool
  taxpayerDataActuallyReceivedUnderThisSection : Bool
  deriving Repr, ToJson, FromJson
def shareWithAuthority (p : SharedFireData) :=
 (p.requestedByJointPowersAuthority && p.availableExcludedAmountDataWithin17138_8c,
  p.taxpayerDataActuallyReceivedUnderThisSection)
theorem preserves19542 (p : SharedFireData) (v : Bool × Bool) :
 some (shareWithAuthority p)=some v ↔
 (v.1=true ↔ p.requestedByJointPowersAuthority ∧ p.availableExcludedAmountDataWithin17138_8c) ∧
 (v.2=true ↔ p.taxpayerDataActuallyReceivedUnderThisSection) := by
 cases v; simp [shareWithAuthority]; grind

inductive FireProgram where | mitigation8654_2 | publicResources91510 | other
 deriving Repr, ToJson, FromJson, DecidableEq
inductive HardeningWork where
  | wildfireLossMitigation | homeHardening | structureHardening | vegetationManagement
  | defensibleSpace | fuelModification | communityResilience | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq
structure Hardening where
  activity : HardeningWork
  taxYear : Nat
  authority : FireProgram
  ownsTarget : Bool
  reducesRiskToResidentialStructureOrContents : Bool
  eligibleActivityFinancialAssistanceReceived : Nat
  deriving Repr, ToJson, FromJson

def hardenStructure (p : Hardening) : Nat :=
 let x : Disaster.Mitigation := ⟨p.taxYear,p.ownsTarget && p.activity != .unrelated &&
   (p.activity != .wildfireLossMitigation || p.reducesRiskToResidentialStructureOrContents),
    p.authority != .other,p.eligibleActivityFinancialAssistanceReceived⟩
 if Disaster.supported x then x.financialAssistance else 0
theorem owner_in_program (p : Hardening) (v : Nat) :
 some (hardenStructure p) = some v ↔
 (if p.ownsTarget ∧ p.activity ≠ .unrelated ∧
   (p.activity=.wildfireLossMitigation → p.reducesRiskToResidentialStructureOrContents) ∧
   (p.authority=.mitigation8654_2 ∨ p.authority=.publicResources91510) ∧
   2024≤p.taxYear ∧ p.taxYear≤2030
 then v=p.eligibleActivityFinancialAssistanceReceived else v=0) := by
 cases a : p.authority <;> simp [hardenStructure,Disaster.supported,a] <;> grind
end TaxLaw.ExclusionLaw
