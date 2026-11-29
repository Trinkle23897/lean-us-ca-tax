import TaxLaw.KatzHarris
namespace TaxLaw.TraderRights
open Lean SourceReading Merchants
inductive Advisor where
  | officialIRS | FTBChiefCounsel | FTBStaff
  deriving ToJson, FromJson, Repr, DecidableEq
structure Ruling where
  author : Advisor
  taxpayerSpecificWrittenRequest : Bool
  responseInWriting : Bool
  reasonablyReliedAfterReceipt : Bool
  federalError : Bool
  federalChargeResultsFromInsufficientOrInaccurateFacts : Bool
  stateActivityFullyAndAccuratelyDescribed : Bool
  stateResponseAddressesTaxability : Bool
  stateRemittanceFailureAndUntimely : Bool
  stateWrittenRetractionBeforeTransactionOrRelevantSubsequentChange : Bool
  filesBothCopiesSwornFactsAndRequestedInfo : Bool
  boardItselfFindsConditions : Bool
  staffFindsConditions : Bool
  taxAttributableCents : Nat
  penaltiesAndAdditionsAttributableCents : Nat
  interestAttributableCents : Nat
  deriving ToJson, FromJson, Repr
structure Reductions where
  mandatoryCents : Nat
  discretionaryTaxMaxCents : Nat
  discretionaryAdditionsAndInterestMaxCents : Nat
  deriving ToJson, Repr, DecidableEq
def relies (q : Ruling) :=
  q.taxpayerSpecificWrittenRequest && q.responseInWriting && q.reasonablyReliedAfterReceipt
def specific (q : Ruling) :=
  relies q && q.stateActivityFullyAndAccuratelyDescribed && q.stateResponseAddressesTaxability &&
    q.stateRemittanceFailureAndUntimely && !q.stateWrittenRetractionBeforeTransactionOrRelevantSubsequentChange &&
    q.filesBothCopiesSwornFactsAndRequestedInfo
def reductions (x : Ruling) : Reductions :=
  match x.author with
  | .officialIRS =>
      let must := relies x && x.federalError && !x.federalChargeResultsFromInsufficientOrInaccurateFacts
      ⟨if must then x.penaltiesAndAdditionsAttributableCents else 0,0,0⟩
  | .FTBChiefCounsel =>
      if specific x && x.boardItselfFindsConditions then
        ⟨0,x.taxAttributableCents,x.penaltiesAndAdditionsAttributableCents+x.interestAttributableCents⟩
      else ⟨0,0,0⟩
  | .FTBStaff =>
      ⟨0,0,if specific x && x.staffFindsConditions then
               x.penaltiesAndAdditionsAttributableCents+x.interestAttributableCents else 0⟩
def writtenFederal : Article "US:6404" := ⟨direct (fun q => q.author == .officialIRS) reductions⟩
def relied : Article "CA:21012" := ⟨direct (fun q => q.author != .officialIRS) reductions⟩
def compareAdvice (q : Ruling) : Except String Reductions := .ok (reductions q)
def statement (byWhom : Advisor) : Ruling :=
   ⟨byWhom,true,true,true,true,false,true,true,true,false,true,true,true,4200000,380000,210000⟩
theorem chief_only (q : Ruling) (tax : (reductions q).discretionaryTaxMaxCents > 0) :
    q.author = .FTBChiefCounsel ∧ q.boardItselfFindsConditions ∧ specific q := by
  unfold reductions at tax; cases a : q.author <;> simp [a] at tax <;> grind
end TaxLaw.TraderRights
