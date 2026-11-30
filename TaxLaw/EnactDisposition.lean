import TaxLaw.StatuteFormats
import TaxLaw.BasisChanges
import TaxLaw.ConversionRules
import TaxLaw.CorporateDividends
import TaxLaw.DispositionBasis
import TaxLaw.EmployeeOwnership
import TaxLaw.OtherExchanges
import TaxLaw.Straddles

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDispositionInput where
  | readCA_18036_5 («input» : Nat × Int)
  | readCA_24902 («input» : TaxLaw.Disposition.Sale)
  | readCA_24912 («input» : TaxLaw.Disposition.Price)
  | readCA_24913 («input» : Bool × Nat)
  | readCA_24916_2 («input» : Nat)
  | readCA_24917 («input» : List Int × Int)
  | readCA_24919 («input» : Nat × Nat)
  | readCA_24946 («input» : TaxLaw.Disposition.ConversionInquiry)
  | readCA_24954 («input» : TaxLaw.Disposition.PlanQuestion)
  | readCA_24963 («input» : Nat × Nat × Nat)
  | readCA_24964 («input» : Nat × Bool × Nat)
  | readCA_24965 («input» : Bool × Nat × Nat)
  | readCA_24990_2 («input» : TaxLaw.Assets.Provisions)
  | readCA_24990_8 («input» : Nat × Nat)
  | readCA_24990_9 («input» : TaxLaw.Assets.Provisions)
  | readCA_24991 («input» : Bool)
  | readCA_24995 («input» : TaxLaw.Assets.Provisions)
  | readCA_24998 («input» : TaxLaw.Disposition.WashOrStraddle)
  | readUS_1013 («input» : Bool × Nat)
  | readUS_1019 («input» : Bool × Nat)
  | readUS_1021 («input» : Int)
  | readUS_1053 («input» : Nat × Nat × Nat)
  | readUS_1054 («input» : Bool × Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactDispositionValue where
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | outCA_24902 (value : SourceReading.Decision (Option Int))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_24946 (value : SourceReading.Decision (TaxLaw.Disposition.ConversionAnswer))
  | outCA_24954 (value : SourceReading.Decision (TaxLaw.Disposition.PlanAnswer))
  | test (value : SourceReading.Decision (Bool))
  | outCA_24998 (value : SourceReading.Decision (TaxLaw.Disposition.CompanyTrade))
  deriving Repr, ToJson, DecidableEq

def enactDispositionPlan : EnactDispositionInput → Plan EnactDispositionValue
  | .readCA_18036_5 x =>
    ⟨"18036.5",[SingleDecisionsLaw.singleArticle Disposition.former18038.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24902 x =>
    ⟨"24902",[SingleDecisionsLaw.singleArticle Disposition.stateRecognition.rule .outCA_24902
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24912 x =>
    ⟨"24912",[SingleDecisionsLaw.singleArticle Disposition.caCost.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24913 x =>
    ⟨"24913",[SingleDecisionsLaw.singleArticle Disposition.caLastValue.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24916_2 x =>
    ⟨"24916.2",[SingleDecisionsLaw.singleArticle Disposition.restrictedFee.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24917 x =>
    ⟨"24917",[SingleDecisionsLaw.singleArticle Disposition.successive.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24919 x =>
    ⟨"24919",[SingleDecisionsLaw.singleArticle Disposition.caImprovement.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24946 x =>
    ⟨"24946",[SingleDecisionsLaw.singleArticle Disposition.earlierDeficiency.rule .outCA_24946
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24954 x =>
    ⟨"24954",[SingleDecisionsLaw.singleArticle Disposition.planCompany.rule .outCA_24954
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24963 x =>
    ⟨"24963",[SingleDecisionsLaw.singleArticle Disposition.valuation1913.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24964 x =>
    ⟨"24964",[SingleDecisionsLaw.singleArticle Disposition.controlled.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24965 x =>
    ⟨"24965",[SingleDecisionsLaw.singleArticle Disposition.share303c.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24990_2 x =>
    ⟨"24990.2",[SingleDecisionsLaw.singleArticle Disposition.noPreferred.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24990_8 x =>
    ⟨"24990.8",[SingleDecisionsLaw.singleArticle Disposition.renumbered.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24990_9 x =>
    ⟨"24990.9",[SingleDecisionsLaw.singleArticle Disposition.patent.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24991 x =>
    ⟨"24991",[SingleDecisionsLaw.singleArticle Disposition.companyObligation.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24995 x =>
    ⟨"24995",[SingleDecisionsLaw.singleArticle Disposition.passiveCompany.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24998 x =>
    ⟨"24998",[SingleDecisionsLaw.singleArticle Disposition.recognizeBoth.rule .outCA_24998
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_1013 x =>
    ⟨"US:1013",[SingleDecisionsLaw.singleArticle Disposition.lastValue.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_1019 x =>
    ⟨"US:1019",[SingleDecisionsLaw.singleArticle Disposition.improvement.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_1021 x =>
    ⟨"US:1021",[SingleDecisionsLaw.singleArticle Disposition.annuityBasis.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_1053 x =>
    ⟨"US:1053",[SingleDecisionsLaw.singleArticle Disposition.marchValue.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_1054 x =>
    ⟨"US:1054",[SingleDecisionsLaw.singleArticle Disposition.fannie.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactDispositionRule := readPlan enactDispositionPlan
theorem enactDisposition_cases (k : String) (x : EnactDispositionInput) (v : Judgments EnactDispositionValue) :
    resolve (enactDispositionRule k) x = some v ↔ permits (enactDispositionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
