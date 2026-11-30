import TaxLaw.StatuteFormats
import TaxLaw.BusinessProperty
import TaxLaw.DescriptionOrder
import TaxLaw.EscapeDates
import TaxLaw.EscapeValue
import TaxLaw.MapEvidence

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactEscapeRollInput where
  | readCA_1251 («inScope» : Bool)
  | readCA_1256 («inScope» : Bool)
  | readCA_1363 («inScope» : Bool)
  | readCA_1364 («inScope» : Bool)
  | readCA_321 («inScope» : Bool)
  | readCA_410 («inScope» : Bool)
  | readCA_413 («inScope» : Bool)
  | readCA_448 («inScope» : Bool)
  | readCA_456 («alreadyLocatable» : Bool) («ownerOrAgentFound» : Bool)
  | readCA_459_5 («inScope» : Bool)
  | readCA_464 («inScope» : Bool)
  | readCA_501 («writtenRequest» : Bool) («unmet441or470» : Bool)
  | readCA_503 («input» : Nat × Bool)
  | readCA_505 («inScope» : Bool)
  | readCA_531_3 («input» : Bool × Bool)
  | readCA_531_4 («input» : Bool × Bool)
  | readCA_531_5 («knowing» : Bool) («current» : Bool)
  | readCA_535 («inScope» : Bool)
  | readCA_504 («input» : Nat × Bool)
  | readCA_506 («input» : List TaxLaw.EscapeRoll.Portion)
  | readCA_531_1 («input» : TaxLaw.EscapeRoll.Correction)
  deriving Repr, ToJson, FromJson

inductive EnactEscapeRollValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_456 (value : SourceReading.Decision (TaxLaw.EscapeRoll.Recipient))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_531_3 (value : SourceReading.Decision (TaxLaw.EscapeRoll.Adjustment))
  | outCA_531_1 (value : SourceReading.Decision (Except String TaxLaw.EscapeRoll.Bill))
  deriving Repr, ToJson, DecidableEq

def enactEscapeRollPlan : EnactEscapeRollInput → Plan EnactEscapeRollValue
  | .readCA_1251 x =>
    ⟨"1251",[SingleDecisionsLaw.singleArticle EscapeRoll.equipment.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_1256 x =>
    ⟨"1256",[SingleDecisionsLaw.singleArticle EscapeRoll.countyRequest.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_1363 x =>
    ⟨"1363",[SingleDecisionsLaw.singleArticle EscapeRoll.suit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_1364 x =>
    ⟨"1364",[SingleDecisionsLaw.singleArticle EscapeRoll.judgment.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_321 x =>
    ⟨"321",[SingleDecisionsLaw.singleArticle EscapeRoll.landDuty.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_410 x =>
    ⟨"410",[SingleDecisionsLaw.singleArticle EscapeRoll.uniform.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_413 x =>
    ⟨"413",[SingleDecisionsLaw.singleArticle EscapeRoll.valuationGuide.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_448 x =>
    ⟨"448",[SingleDecisionsLaw.singleArticle EscapeRoll.snapshot.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_456 x1 x2 =>
    ⟨"456",[SingleDecisionsLaw.singleArticle EscapeRoll.requestLand.rule .outCA_456
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_459_5 x =>
    ⟨"459.5",[SingleDecisionsLaw.singleArticle EscapeRoll.additionalAgency.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_464 x =>
    ⟨"464",[SingleDecisionsLaw.singleArticle EscapeRoll.treasury.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_501 x1 x2 =>
    ⟨"501",[SingleDecisionsLaw.singleArticle EscapeRoll.estimated.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_503 x =>
    ⟨"503",[SingleDecisionsLaw.singleArticle EscapeRoll.fraud.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_505 x =>
    ⟨"505",[SingleDecisionsLaw.singleArticle EscapeRoll.enter.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_531_3 x =>
    ⟨"531.3",[SingleDecisionsLaw.singleArticle EscapeRoll.omittedCost.rule .outCA_531_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_531_4 x =>
    ⟨"531.4",[SingleDecisionsLaw.singleArticle EscapeRoll.businessProperty.rule .outCA_531_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_531_5 x1 x2 =>
    ⟨"531.5",[SingleDecisionsLaw.singleArticle EscapeRoll.stock.rule .outCA_531_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_535 x =>
    ⟨"535",[SingleDecisionsLaw.singleArticle EscapeRoll.intangibles.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_504 x =>
    ⟨"504",[SingleDecisionsLaw.singleArticle EscapeRoll.substantial.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_506 x =>
    ⟨"506",[SingleDecisionsLaw.singleArticle EscapeRoll.interest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_531_1 x =>
    ⟨"531.1",[SingleDecisionsLaw.singleArticle EscapeRoll.lostEntitlement.rule .outCA_531_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactEscapeRollRule := readPlan enactEscapeRollPlan
theorem enactEscapeRoll_cases (k : String) (x : EnactEscapeRollInput) (v : Judgments EnactEscapeRollValue) :
    resolve (enactEscapeRollRule k) x = some v ↔ permits (enactEscapeRollRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
