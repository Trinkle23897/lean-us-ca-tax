import TaxLaw.StatuteFormats
import TaxLaw.CountyAdvance
import TaxLaw.TaxCertificates
import TaxLaw.TrustReceipts

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSaleProceedsInput where
  | readCA_4501 («inScope» : Bool)
  | readCA_4526 («inScope» : Bool)
  | readCA_4653_4 («securedYear» : Nat) («rateYear» : Nat) («tax» : Nat) («rates» : List Nat)
  | readCA_4653_6 («input» : Nat)
  | readCA_4655_2 («unsecuredYear» : Nat) («rateYear» : Nat) («tax» : Nat) («rates» : List Nat)
  | readCA_4656_2 («distributed» : Nat) («basis» : Nat) («withCharges» : Nat) («rates» : List Nat)
  | readCA_4656_3 («withCharges» : Nat) («dueNow» : List Nat)
  | readCA_4658_2 («distributed» : Nat) («basis» : Nat) («tax» : Nat) («rates» : List Nat)
  | readCA_4673 («input» : Nat)
  | readCA_4707 («proRataAmount» : Nat) («applicableWeights» : List Nat)
  | readCA_4713 («elected» : Bool) («approvedAnalyzed» : Bool) («taxLevy» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactSaleProceedsValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_4653_4 (value : SourceReading.Decision (Except String (List Nat)))
  | outCA_4653_6 (value : SourceReading.Decision (String × Nat))
  | outCA_4713 (value : SourceReading.Decision (Option (Except String (List Nat))))
  deriving Repr, ToJson, DecidableEq

def enactSaleProceedsPlan : EnactSaleProceedsInput → Plan EnactSaleProceedsValue
  | .readCA_4501 x =>
    ⟨"4501",[SingleDecisionsLaw.singleArticle SaleProceeds.certDefinition.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4526 x =>
    ⟨"4526",[SingleDecisionsLaw.singleArticle SaleProceeds.noSitus.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4653_4 x1 x2 x3 x4 =>
    ⟨"4653.4",[SingleDecisionsLaw.singleArticle SaleProceeds.currentFunds.rule .outCA_4653_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_4653_6 x =>
    ⟨"4653.6",[SingleDecisionsLaw.singleArticle SaleProceeds.currentPenalties.rule .outCA_4653_6
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4655_2 x1 x2 x3 x4 =>
    ⟨"4655.2",[SingleDecisionsLaw.singleArticle SaleProceeds.movableFunds.rule .outCA_4653_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_4656_2 x1 x2 x3 x4 =>
    ⟨"4656.2",[SingleDecisionsLaw.singleArticle SaleProceeds.priorFunds.rule .outCA_4653_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_4656_3 x1 x2 =>
    ⟨"4656.3",[SingleDecisionsLaw.singleArticle SaleProceeds.specialFunds.rule .outCA_4653_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_4658_2 x1 x2 x3 x4 =>
    ⟨"4658.2",[SingleDecisionsLaw.singleArticle SaleProceeds.arrearsMovable.rule .outCA_4653_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_4673 x =>
    ⟨"4673",[SingleDecisionsLaw.singleArticle SaleProceeds.advertising.rule .outCA_4653_6
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4707 x1 x2 =>
    ⟨"4707",[SingleDecisionsLaw.singleArticle SaleProceeds.correctionShares.rule .outCA_4653_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_4713 x1 x2 x3 =>
    ⟨"4713",[SingleDecisionsLaw.singleArticle SaleProceeds.advanceDelinquent.rule .outCA_4713
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩

def enactSaleProceedsRule := readPlan enactSaleProceedsPlan
theorem enactSaleProceeds_cases (k : String) (x : EnactSaleProceedsInput) (v : Judgments EnactSaleProceedsValue) :
    resolve (enactSaleProceedsRule k) x = some v ↔ permits (enactSaleProceedsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
