import TaxLaw.SaleUnderCertificate
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Allocation)
deriving instance ToJson,FromJson,Repr for Allocation
structure Transfer1060 where
 stateOverrideChecked : Bool
 traderOrBusinessTransferred : Bool
 basisFromPriceExcept1031Portion : Bool
 partnershipPropertyDistributionOrInterestTransfer : Bool
 applies755 : Bool
 agreedBothInWritingAllocationOrValues : Bool
 inappropriatePerAuthority : Bool
 priorValueWith318OrComparableAttributionPPM : Nat
 equityTransfer : Bool
 contractWithTransfereeByOwner : Bool
 contractWithTransfereeBy267bOr707b1Relative : Bool
 deriving ToJson,FromJson,Repr
def terms1060 (p : Transfer1060) : Allocation :=
 ⟨p.traderOrBusinessTransferred && p.basisFromPriceExcept1031Portion,
 p.partnershipPropertyDistributionOrInterestTransfer,p.applies755,
 p.agreedBothInWritingAllocationOrValues,p.inappropriatePerAuthority,
 p.priorValueWith318OrComparableAttributionPPM,p.equityTransfer &&
   (p.contractWithTransfereeByOwner || p.contractWithTransfereeBy267bOr707b1Relative)⟩
structure TransferDuties where
 allocateForBasisAndGain338 : Bool
 allocateOnlyFor197Under755 : Bool
 agreementBindsBoth : Bool
 bothReport197ChangesAndRequestedData : Bool
 relatedAgreementBothReport : Bool
 federalPenaltyReference : Option Nat
 deriving Repr,DecidableEq,ToJson
def assetDuties (ca : Bool) (p : Transfer1060) :=
 if p.priorValueWith318OrComparableAttributionPPM≤1000000 && (!ca || p.stateOverrideChecked) then
   let (a,b,c,d,e):=Disposition.allocationRules (terms1060 p)
   some (TransferDuties.mk (a && !b) b c d e (if ca then none else some 6721))
 else none
theorem both_owners (ca : Bool) (p : Transfer1060) (v : TransferDuties) :
 assetDuties ca p=some v ↔ p.priorValueWith318OrComparableAttributionPPM≤1000000 ∧ (ca → p.stateOverrideChecked) ∧
 (v.allocateForBasisAndGain338=true ↔ ¬p.partnershipPropertyDistributionOrInterestTransfer ∧
    p.traderOrBusinessTransferred ∧ p.basisFromPriceExcept1031Portion) ∧
 v.allocateOnlyFor197Under755=p.partnershipPropertyDistributionOrInterestTransfer ∧
 (v.agreementBindsBoth=true ↔ (v.allocateForBasisAndGain338 ∨ v.allocateOnlyFor197Under755) ∧
    p.agreedBothInWritingAllocationOrValues ∧ ¬p.inappropriatePerAuthority) ∧
 (v.bothReport197ChangesAndRequestedData=true ↔ v.allocateForBasisAndGain338 ∨
    (p.applies755 ∧ v.allocateOnlyFor197Under755)) ∧
 (v.relatedAgreementBothReport=true ↔ p.priorValueWith318OrComparableAttributionPPM≥100000 ∧
    p.equityTransfer ∧ (p.contractWithTransfereeByOwner ∨ p.contractWithTransfereeBy267bOr707b1Relative)) ∧
 v.federalPenaltyReference=(if ca then none else some 6721) := by
 have h (a b : Bool) : a=b ↔ (a=true ↔ b=true) := by cases a <;>cases b <;>simp
 rcases v with ⟨a,b,c,d,e,f⟩
 simp [assetDuties,terms1060,Disposition.allocationRules]
 rw [h _ a,h _ c,h _ d,h _ e]
 clear h
 by_cases q:p.partnershipPropertyDistributionOrInterestTransfer <;>simp [q] <;>grind
def tenOwner (ppm : Nat) : Transfer1060 := ⟨true,false,false,true,true,true,false,ppm,true,false,true⟩
def buyTrade : Transfer1060 := ⟨true,true,true,false,false,false,false,0,false,false,false⟩
end TaxLaw.ReplacementLaw
