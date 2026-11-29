import TaxLaw.MortgageReconciliation
namespace TaxLaw.ExclusionLaw
open Lean
open Disposition (DischargeKind Candidate)
deriving instance Repr, ToJson, FromJson for DischargeKind,Disposition.Route,Disposition.Discharge,Candidate

structure AssetClaim where
 caseFile : Disposition.Discharge
 property : Candidate
 basis : Nat
 approvedAllocationInRegulatoryOrder : Nat
 deriving Repr,ToJson,FromJson

-- In Candidate, usedOrHeldForFarming refers to farming LAND.
-- The ownership-interest Boolean covers the eligible portion alone.
-- Real under (b)(3)(F) refers to the underlying qualifying asset.
def PropertyTest (x : AssetClaim) (r : Nat) : Prop :=
 let d:=x.caseFile
 let p:=x.property
 let ordinary:=d.route=.attributes
 let special:=d.route=.section108c1
 let eligible:=((p.depreciableAndFollowingDeductionWillDrop ∨
   p.eligibleShareWithCorrespondingPartnershipReductionOrConsolidatedSubConsent) ∧
    (special → p.real)) ∨ (¬special ∧ p.inventoryLandEffectiveElection)
 (p.heldAtStartOfNextYear ∨ special ∧ p.special108c2BAndDisposedBeforeNextTaxYear) ∧
 (d.kind=.bankruptcy → ¬p.exempt522) ∧
 (if ordinary ∧ d.kind=.farm then p.qualified108g3C ∧
    r=(if eligible then 1 else if p.usedOrHeldForFarming then 2 else 3)
  else (ordinary ∨ eligible) ∧ r=1)
def assetPosition (p : AssetClaim) := Disposition.rank p.caseFile p.property
theorem asset_rank (p : AssetClaim) (r : Nat) :
 assetPosition p=some r ↔ PropertyTest p r := by
 cases s : p.caseFile.route <;>
 simp [assetPosition, Disposition.rank,PropertyTest,s] <;> grind

structure DebtBasis where
 closingBasis : Nat
 recaptureClass : Nat
 allowedDepreciation : Nat
 disposition : Bool
 changesStraightLine1250b : Bool
 immediatelyBeforeEarlierDisposition : Bool
 deriving Repr, ToJson, DecidableEq
def recognizedBasis (x : AssetClaim) : Option DebtBasis :=
 let k:=x.approvedAllocationInRegulatoryOrder
 if (assetPosition x).isNone || k=0 || x.basis<k || Disposition.debtLimit x.caseFile<k
 then none else some ⟨x.basis-k,if x.property.real1250 then 1250 else 1245,k,false,false,
   x.caseFile.route==.section108c1 && x.property.special108c2BAndDisposedBeforeNextTaxYear⟩

def WithinLimit (k : Nat) (d : Disposition.Discharge) : Prop :=
 k≤d.allocatedFrom108 ∧ k≤d.specifiedByRegulation ∧
 ((d.kind=.bankruptcy ∨ d.kind=.insolvency) → d.route≠.elective108b5 →
   k≤d.aggregateAfter-d.liabilitiesAfter)
theorem cap_after (k : Nat) (d : Disposition.Discharge) :
 k≤Disposition.debtLimit d ↔ WithinLimit k d := by
 simp [Disposition.debtLimit,WithinLimit];grind
def BasisReduced (x : AssetClaim) (v : DebtBasis) : Prop :=
 (∃ n, PropertyTest x n) ∧ 0<v.allowedDepreciation ∧ WithinLimit v.allowedDepreciation x.caseFile ∧
 v.allowedDepreciation=x.approvedAllocationInRegulatoryOrder ∧
 v.closingBasis+v.allowedDepreciation=x.basis ∧ ¬v.disposition ∧ ¬v.changesStraightLine1250b ∧
 v.recaptureClass=(if x.property.real1250 then 1250 else 1245) ∧
 (v.immediatelyBeforeEarlierDisposition ↔ x.caseFile.route=.section108c1 ∧
      x.property.special108c2BAndDisposedBeforeNextTaxYear)
theorem basis_following (x : AssetClaim) (v : DebtBasis) :
 recognizedBasis x=some v ↔ BasisReduced x v := by
 rcases v with ⟨n,c,a,t,w,b⟩
 cases i : assetPosition x <;>
  simp [BasisReduced,← cap_after,recognizedBasis,← asset_rank,i,sameAnswer b] <;> grind

-- Ownership of subsidiary stock assumed. Verify the type of
-- common return separately in each jurisdiction for the year.
inductive Ownership
 | partnership (correspondingReductionForThisPartner proportionateDepreciable : Nat)
 | groupStock (affiliatedConsolidated1501 unitaryCombined25101 : Bool) (subsidiaryConsentedAmount : Nat)
 deriving Repr,ToJson,FromJson
def depreciableInterest (ca : Bool) : Ownership → Nat
 | .partnership b h => min b h
 | .groupStock a u n => if (if ca then u else a) then n else 0
theorem share_class (ca : Bool) (x : Ownership) (v : Nat) :
 some (depreciableInterest ca x)=some v ↔ match x with
 | .partnership b h => v≤h ∧ v≤b ∧ (v=b ∨ v=h)
 | .groupStock a u n => if ca ∧ u ∨ ¬ca ∧ a then v=n else v=0 := by
 cases x <;> cases ca <;> simp [depreciableInterest] <;> grind
def discharge1996 (p : CompanyPeriod) := (amendments p).map Prod.fst
theorem unitary1996 (p : CompanyPeriod) (v : Bool) :
 discharge1996 p=some v ↔ withinYear p ∧ (v=true ↔ p.fromDate.stamp≥19960101 ∧
 p.discharge.stamp≥19960101) := by
 simp [discharge1996,amendments,withinYear,sameAnswer v]; grind

def protectedBasis (exempt : Bool) : AssetClaim :=
 ⟨⟨.bankruptcy,.attributes,18000,23000,12000,20000⟩,
  ⟨exempt,false,true,true,false,false,false,false,true,true⟩,22000,11000⟩
end TaxLaw.ExclusionLaw
