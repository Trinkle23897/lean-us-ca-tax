import TaxLaw.HousingSubsidy
namespace TaxLaw.FinancingLaw
open Lean
open Issue
-- Amount financed and highest permissible income at financing,
-- with family size at disposition; omit §143(f)(3)(A).
-- q.2 gives the number of COMPLETED years since financing.
def indexed143 (q : Nat × Nat) : Option (Nat × Nat) :=
 if q.2≤9 then some (q.1*21^q.2,20^q.2) else none
theorem fully_elapsed (q : Nat × Nat) (v : Nat × Nat) :
 indexed143 q=some v ↔ q.2≤9 ∧ v.1=q.1*21^q.2 ∧ v.2=20^q.2 := by
 simp [indexed143];grind
structure Magnitudes where
 finalAGI : Int
 exempt103 : Nat
 taxableGainFromThisSale : Nat
 adjustedQualifying : Nat
 deriving Repr,ToJson,FromJson
def income143 (x : Magnitudes) :=
 let m:=x.finalAGI+x.exempt103-x.taxableGainFromThisSale
 (m,incomePct m.toNat x.adjustedQualifying)
theorem rounded_percent (x : Magnitudes) (v : Int × Nat) :
 some (income143 x)=some v ↔
 v.1+x.taxableGainFromThisSale=x.finalAGI+x.exempt103 ∧
 let gap:=(v.1-x.adjustedQualifying).toNat
 if gap≥4975 then v.2=100 else 50*v.2≤gap+25 ∧ gap+25<50*(v.2+1) := by
 rcases v with ⟨m,k⟩;simp [income143,incomePct];split <;> omega
structure Notice where
 writtenAtSettlementPotentialRecapture : Bool
 ordinalDebtProvided : Nat
 deliveredWrittenOrdinal : Nat
 listsSubsidyAndAllFamilySizesNineYears : Bool
 deriving Repr,ToJson,FromJson
def notification (x : Notice) := x.writtenAtSettlementPotentialRecapture &&
 x.listsSubsidyAndAllFamilySizesNineYears && x.deliveredWrittenOrdinal≤x.ordinalDebtProvided+90
theorem both_writings (x : Notice) (v : Bool) :
 some (notification x)=some v ↔ (v ↔ x.writtenAtSettlementPotentialRecapture ∧
  x.deliveredWrittenOrdinal≤x.ordinalDebtProvided+90 ∧ x.listsSubsidyAndAllFamilySizesNineYears) := by
 simp [notification,ExclusionLaw.sameAnswer v];grind

structure Conveyance where
 nonrecognition1041 : Bool
 jointInterestsAndJointlyLiable : Bool
 regulatoryJointException : Bool
 fireStormOrOtherCasualtyConversion : Bool
 boughtOnSiteTimelyPrincipalReplacement1033 : Bool
 saleOrExchangeOrInvoluntaryConversion : Bool
 amountRealizedOnInterest : Nat
 fmvOfInterest : Nat
 specialBasisIgnoring1033bAndPre1997Section1034e : Nat
 deriving Repr,ToJson,FromJson
inductive SpecialGain
 | carryPositionToTransferee
 | noRecaptureOrConversionGainLossBasisAdjustment
 | subjectToOtherTestsUnchangedBasis (gainRegardlessOfRecognition : Nat) (mustSeparate : Bool)
 deriving DecidableEq,Repr,ToJson
def exceptionalSale (x : Conveyance) : SpecialGain :=
 if x.nonrecognition1041 then .carryPositionToTransferee
 else if x.fireStormOrOtherCasualtyConversion && x.boughtOnSiteTimelyPrincipalReplacement1033 then
    .noRecaptureOrConversionGainLossBasisAdjustment
 else
    let value:=if x.saleOrExchangeOrInvoluntaryConversion then x.amountRealizedOnInterest else x.fmvOfInterest
    .subjectToOtherTestsUnchangedBasis (value-x.specialBasisIgnoring1033bAndPre1997Section1034e)
         (x.jointInterestsAndJointlyLiable && !x.regulatoryJointException)
theorem position_or_gain (x : Conveyance) (v : SpecialGain) :
 some (exceptionalSale x)=some v ↔ match v with
 | .carryPositionToTransferee => x.nonrecognition1041=true
 | .noRecaptureOrConversionGainLossBasisAdjustment =>
      ¬x.nonrecognition1041 ∧ x.fireStormOrOtherCasualtyConversion ∧ x.boughtOnSiteTimelyPrincipalReplacement1033
 | .subjectToOtherTestsUnchangedBasis n s =>
      ¬x.nonrecognition1041 ∧ ¬(x.fireStormOrOtherCasualtyConversion ∧ x.boughtOnSiteTimelyPrincipalReplacement1033) ∧
      (s ↔ x.jointInterestsAndJointlyLiable ∧ ¬x.regulatoryJointException) ∧
      n=(if x.saleOrExchangeOrInvoluntaryConversion then x.amountRealizedOnInterest else x.fmvOfInterest)-
            x.specialBasisIgnoring1033bAndPre1997Section1034e := by
 cases v <;> simp [exceptionalSale] <;> grind
end TaxLaw.FinancingLaw
