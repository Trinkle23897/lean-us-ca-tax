import TaxLaw.StatuteFormats
import TaxLaw.IndividualRules
import TaxLaw.LegacyAssess
import TaxLaw.LegacyDebt
import TaxLaw.LegacyFiling
import TaxLaw.LegacyLien
import TaxLaw.PropertyAtDeath
import TaxLaw.StateBequests
import TaxLaw.StateCompromise

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLegacyInput where
  | readCA_13401 («input» : Bool × Bool)
  | readCA_13403 («a» : Bool) («b» : Bool) («c» : Bool)
  | readCA_13404 («input» : TaxLaw.Legacy.Passage)
  | readCA_13405 («input» : TaxLaw.Legacy.Passage)
  | readCA_13406 («input» : TaxLaw.Legacy.Passage)
  | readCA_13407 («input» : TaxLaw.Legacy.Passage)
  | readCA_13408 («input» : TaxLaw.Legacy.Passage)
  | readCA_13409 («input» : List Nat × List TaxLaw.Succession.Easement)
  | readCA_13410 («input» : Nat × List Nat)
  | readCA_13503 («unusedField1» : Bool) («t» : TaxLaw.Legacy.NewTax)
  | readCA_13504 («unusedField1» : Bool) («t» : TaxLaw.Legacy.NewTax)
  | readCA_13510 («v» : TaxLaw.Legacy.Return) («m» : Nat) («c» : Bool) («f» : Bool)
  | readCA_13518 («input» : TaxLaw.Legacy.Correction)
  | readCA_13519 («input» : TaxLaw.Legacy.Inquiry × Nat × Nat)
  | readCA_13520 («input» : TaxLaw.Legacy.Correction)
  | readCA_13532 («death» : TaxLaw.Date) («unusedField2» : Nat)
  | readCA_13551 («input» : Nat × Nat × Nat × Nat)
  | readCA_13555 («tax» : Nat) («unusedField2» : Bool) («unusedField3» : Bool)
  | readCA_13557 («input» : Bool × Bool × Option Nat)
  | readCA_13617 («unusedField1» : Bool) («fees» : Nat) («commissions» : Nat) («expenses» : Nat)
  | readCA_13621 («unusedField1» : Bool) («ofLiableParty» : Bool) («subjectToLien» : Bool)
  | readCA_13681 («unusedField1» : Bool) («n» : Nat)
  | readCA_13682 («input» : Bool × Bool)
  | readCA_13684 («unusedField1» : Bool) («otherAvailableRemedies» : List Nat)
  | readCA_13801 («unusedField1» : Bool) («principal» : Nat) («interest» : Nat) («penalty» : Nat)
  | readCA_13810_1 («input» : TaxLaw.Legacy.Place)
  | readCA_13810_4 («input» : TaxLaw.Legacy.Domicile × TaxLaw.Date)
  | readCA_13820_10 («input» : TaxLaw.Legacy.Place)
  deriving Repr, ToJson, FromJson

inductive EnactLegacyValue where
  | outCA_13401 (value : SourceReading.Decision (Nat × Nat))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_13503 (value : SourceReading.Decision (TaxLaw.Date × Bool × Nat))
  | outCA_13504 (value : SourceReading.Decision (TaxLaw.Date × Nat))
  | outCA_13518 (value : SourceReading.Decision (String × Nat))
  | outCA_13519 (value : SourceReading.Decision (String × String × Nat × Nat))
  | instruction (value : SourceReading.Decision (String))
  | outCA_13532 (value : SourceReading.Decision (TaxLaw.Date))
  | outCA_13551 (value : SourceReading.Decision (TaxLaw.Legacy.Posted))
  | outCA_13555 (value : SourceReading.Decision (Nat × Nat × String))
  | outCA_13684 (value : SourceReading.Decision (List Nat))
  deriving Repr, ToJson, DecidableEq

def enactLegacyPlan : EnactLegacyInput → Plan EnactLegacyValue
  | .readCA_13401 x =>
    ⟨"13401",[SingleDecisionsLaw.singleArticle Legacy.scope.rule .outCA_13401
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13403 x1 x2 x3 =>
    ⟨"13403",[SingleDecisionsLaw.singleArticle Legacy.whoRepresents.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_13404 x =>
    ⟨"13404",[SingleDecisionsLaw.singleArticle Legacy.deemedMovement.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13405 x =>
    ⟨"13405",[SingleDecisionsLaw.singleArticle Legacy.whoDied.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13406 x =>
    ⟨"13406",[SingleDecisionsLaw.singleArticle Legacy.whoTakes.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13407 x =>
    ⟨"13407",[SingleDecisionsLaw.singleArticle Legacy.resident.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13408 x =>
    ⟨"13408",[SingleDecisionsLaw.singleArticle Legacy.nonresident.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13409 x =>
    ⟨"13409",[SingleDecisionsLaw.singleArticle Legacy.federalGross.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13410 x =>
    ⟨"13410",[SingleDecisionsLaw.singleArticle Legacy.federalTaxable.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13503 x1 x2 =>
    ⟨"13503",[SingleDecisionsLaw.singleArticle Legacy.immediateCopy.rule .outCA_13503
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13504 x1 x2 =>
    ⟨"13504",[SingleDecisionsLaw.singleArticle Legacy.writtenNotice.rule .outCA_13504
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13510 x1 x2 x3 x4 =>
    ⟨"13510",[SingleDecisionsLaw.singleArticle Legacy.latePenalty.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_13518 x =>
    ⟨"13518",[SingleDecisionsLaw.singleArticle Legacy.assessmentFix.rule .outCA_13518
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13519 x =>
    ⟨"13519",[SingleDecisionsLaw.singleArticle Legacy.sendToEstate.rule .outCA_13519
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13520 x =>
    ⟨"13520",[SingleDecisionsLaw.singleArticle Legacy.estateAction.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13532 x1 x2 =>
    ⟨"13532",[SingleDecisionsLaw.singleArticle Legacy.startsAfterNine.rule .outCA_13532
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13551 x =>
    ⟨"13551",[SingleDecisionsLaw.singleArticle Legacy.threeAmounts.rule .outCA_13551
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13555 x1 x2 x3 =>
    ⟨"13555",[SingleDecisionsLaw.singleArticle Legacy.doubleSecurity.rule .outCA_13555
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_13557 x =>
    ⟨"13557",[SingleDecisionsLaw.singleArticle Legacy.revocation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13617 x1 x2 x3 x4 =>
    ⟨"13617",[SingleDecisionsLaw.singleArticle Legacy.charges.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_13621 x1 x2 x3 =>
    ⟨"13621",[SingleDecisionsLaw.singleArticle Legacy.assetsReached.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_13681 x1 x2 =>
    ⟨"13681",[SingleDecisionsLaw.singleArticle Legacy.initialProof.rule .outCA_13518
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13682 x =>
    ⟨"13682",[SingleDecisionsLaw.singleArticle Legacy.injunction.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13684 x1 x2 =>
    ⟨"13684",[SingleDecisionsLaw.singleArticle Legacy.cumulative.rule .outCA_13684
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_13801 x1 x2 x3 x4 =>
    ⟨"13801",[SingleDecisionsLaw.singleArticle Legacy.otherDomicile.rule .outCA_13518
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_13810_1 x =>
    ⟨"13810.1",[SingleDecisionsLaw.singleArticle Legacy.includedPlaces.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13810_4 x =>
    ⟨"13810.4",[SingleDecisionsLaw.singleArticle Legacy.noCutoff.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_13820_10 x =>
    ⟨"13820.10",[SingleDecisionsLaw.singleArticle Legacy.locations.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLegacyRule := readPlan enactLegacyPlan
theorem enactLegacy_cases (k : String) (x : EnactLegacyInput) (v : Judgments EnactLegacyValue) :
    resolve (enactLegacyRule k) x = some v ↔ permits (enactLegacyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
