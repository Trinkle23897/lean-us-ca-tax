import TaxLaw.ChangedFacility
namespace TaxLaw.BondLaw
open Lean
structure EducationIssuer where
 nonprofitCorporation : Bool
 establishedAndOperatedSolelyForHEA1965Notes : Bool
 organizedAtStateOrSubdivisionRequest : Bool
 exerciseRequestedBySubdivision : Bool
 netToAdditionalStudentNotesOrUSByCharterAndBylaws : Bool
 netToAdditionalStudentNotesOrUSByLaw : Bool
 deriving Repr,FromJson,ToJson
def educational (s : EducationIssuer) :=
 s.nonprofitCorporation && s.establishedAndOperatedSolelyForHEA1965Notes &&
 (s.organizedAtStateOrSubdivisionRequest || s.exerciseRequestedBySubdivision) &&
 (s.netToAdditionalStudentNotesOrUSByCharterAndBylaws || s.netToAdditionalStudentNotesOrUSByLaw)
theorem deemed_municipal (s : EducationIssuer) (v : Bool) :
 some (educational s)=some v ↔
 (v ↔ s.nonprofitCorporation ∧ s.establishedAndOperatedSolelyForHEA1965Notes ∧
  (¬s.exerciseRequestedBySubdivision → s.organizedAtStateOrSubdivisionRequest) ∧
  (¬s.netToAdditionalStudentNotesOrUSByLaw → s.netToAdditionalStudentNotesOrUSByCharterAndBylaws)) := by
 simp [educational,ExclusionLaw.sameAnswer v];grind
structure Senior where
 fullProRataButPriorOnLiquidation : Bool
 fixedContractualRightToStatutoryAmountAtLiquidationAndRedemption : Bool
 redeemableAtHoldersDemandWithinTenYearsOfElection : Bool
 noSuperiorRightsThroughout : Bool
 fmvAtSettlement : Nat
 valueOfExchangeAssets : Nat
 assumedLiabilities : Nat
 deriving Repr,FromJson,ToJson
def senior (s : Senior) :=
 (s.fullProRataButPriorOnLiquidation && s.fixedContractualRightToStatutoryAmountAtLiquidationAndRedemption &&
 s.redeemableAtHoldersDemandWithinTenYearsOfElection && s.noSuperiorRightsThroughout,
 max s.fmvAtSettlement (s.valueOfExchangeAssets-s.assumedLiabilities))
theorem required_on_redemption (s : Senior) (v : Bool × Nat) :
 some (senior s)=some v ↔
 (v.1 ↔ s.noSuperiorRightsThroughout ∧ s.redeemableAtHoldersDemandWithinTenYearsOfElection ∧
 s.fixedContractualRightToStatutoryAmountAtLiquidationAndRedemption ∧ s.fullProRataButPriorOnLiquidation) ∧
 (if s.valueOfExchangeAssets ≤ s.fmvAtSettlement+s.assumedLiabilities then v.2=s.fmvAtSettlement
  else v.2+s.assumedLiabilities=s.valueOfExchangeAssets) := by
 rcases v with ⟨a,b⟩;simp [senior,ExclusionLaw.sameAnswer a];grind
structure Conversion where
 scholarshipOrStudentBondOutstandingAtElectionOrRefundingChain : Bool
 electionMade : Bool
 revokedWithConsent : Bool
 timelyTransferAllNotesAndPledgedAssets : Bool
 timelyProvisionForAllFundingBondDebt : Bool
 succeedsToEducationAgreementsAsPermitted : Bool
 electingIssuersImmediatelyHoldAllSenior : Bool
 transfereeNotTaxExempt : Bool
 issuerTimelyExemptCharityNoLongerDescribed : Bool
 boardTimelyCount : Nat
 compensatedDirectlyOrIndirectlyForTransfereeIncludingEquivalentOfficerExcludingOwnBoard : Nat
 deriving Repr,FromJson,ToJson
def transferred (x : Conversion) :=
 x.timelyTransferAllNotesAndPledgedAssets && x.timelyProvisionForAllFundingBondDebt &&
 x.succeedsToEducationAgreementsAsPermitted && x.electingIssuersImmediatelyHoldAllSenior && x.transfereeNotTaxExempt
def protectedDebt (x : Conversion) :=
 let c:=x.compensatedDirectlyOrIndirectlyForTransfereeIncludingEquivalentOfficerExcludingOwnBoard
 if c>x.boardTimelyCount || x.boardTimelyCount==0 then none else
 some (x.electionMade && !x.revokedWithConsent && transferred x &&
 x.issuerTimelyExemptCharityNoLongerDescribed && x.scholarshipOrStudentBondOutstandingAtElectionOrRefundingChain &&
 5*c≤x.boardTimelyCount)
theorem independent_directors (x : Conversion) (v : Bool) :
 protectedDebt x=some v ↔
 let t:=x.boardTimelyCount
 let n:=x.compensatedDirectlyOrIndirectlyForTransfereeIncludingEquivalentOfficerExcludingOwnBoard
 n≤t ∧ t>0 ∧
 (v ↔ 100*(t-n)≥80*t ∧ x.electionMade ∧ ¬x.revokedWithConsent ∧ transferred x ∧
 x.issuerTimelyExemptCharityNoLongerDescribed ∧ x.scholarshipOrStudentBondOutstandingAtElectionOrRefundingChain) := by
 simp [protectedDebt];grind
structure TransfereeYear where
 endStamp : Nat
 gross : Nat
 grossHEA : Nat
 assetsByValue : Nat
 assetsHEA : Nat
 deriving Repr,FromJson,ToJson
structure RelatedPeriod where
 qualifyingElection : Nat
 issuerYearEndContainingTenthAnniversary : Nat
 completeYears : List TransfereeYear
 tested : Nat
 deriving Repr,FromJson,ToJson
def relatedBusiness (s : RelatedPeriod) :=
 s.qualifyingElection≤s.tested && s.tested≤s.issuerYearEndContainingTenthAnniversary &&
 s.completeYears.any (fun y=>y.endStamp≥s.tested && (2*y.assetsHEA>y.assetsByValue || 2*y.grossHEA>y.gross))
theorem earlier_cutoff (s : RelatedPeriod) (v : Bool) :
 some (relatedBusiness s)=some v ↔ (v ↔ s.tested≥s.qualifyingElection ∧
 ∃ y∈s.completeYears, (2*y.assetsHEA>y.assetsByValue ∨ 2*y.grossHEA>y.gross) ∧
    s.tested≤min s.issuerYearEndContainingTenthAnniversary y.endStamp) := by
 simp [relatedBusiness,ExclusionLaw.sameAnswer v];grind
def directors (paid : Nat) : Conversion :=
 ⟨true,true,false,true,true,true,true,true,true,15,paid⟩
end TaxLaw.BondLaw
