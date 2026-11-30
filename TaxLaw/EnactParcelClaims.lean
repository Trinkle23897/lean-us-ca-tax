import TaxLaw.StatuteFormats
import TaxLaw.EntityTimeliness
import TaxLaw.ExemptionAudits
import TaxLaw.ExemptionEvidence
import TaxLaw.HouseClaimTime
import TaxLaw.IndividualRules
import TaxLaw.VeteranTimeliness

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactParcelClaimsInput where
  | readCA_252_1 («inScope» : Bool)
  | readCA_254_2 («federalOwner» : Bool) («qualifyingMigratoryWaterfowlUse» : Bool)
  | readCA_254 («typeOfForm» : TaxLaw.ParcelClaims.Affidavit) («overridingException» : Bool)
  | readCA_259_11 («input» : Bool × List TaxLaw.ParcelClaims.Field)
  | readCA_259_5 («input» : Bool × List TaxLaw.ParcelClaims.Field)
  | readCA_259_7 («input» : Bool × List TaxLaw.ParcelClaims.Field)
  | readCA_259_8 («input» : Bool × List TaxLaw.ParcelClaims.Field)
  | readCA_259_9 («input» : Bool × List TaxLaw.ParcelClaims.Field)
  | readCA_259 («input» : Bool × List TaxLaw.ParcelClaims.Field)
  | readCA_275_5 («input» : TaxLaw.Date × Bool × Nat)
  | readCA_276_5 («input» : TaxLaw.Date × Bool × Nat)
  | readCA_280 («input» : TaxLaw.ParcelClaims.AuditFacts)
  | readCA_281 («input» : TaxLaw.ParcelClaims.AuditFacts)
  | readCA_282_5 («input» : TaxLaw.ParcelClaims.AuditFacts)
  | readCA_283 («input» : TaxLaw.ParcelClaims.AuditFacts)
  | readCA_284 («input» : TaxLaw.ParcelClaims.AuditFacts × Bool)
  | readCA_286 («inScope» : Bool)
  | readCA_255_3 («eligibleDwelling» : Bool) («titleAcquiredAndRecordedStrictlyBetweenLiens» : Bool)
  | readCA_255_6 («inScope» : Bool)
  | readCA_255_7 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactParcelClaimsValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_259_11 (value : SourceReading.Decision (List TaxLaw.ParcelClaims.Field))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_282_5 (value : SourceReading.Decision (String × Bool))
  | outCA_283 (value : SourceReading.Decision (Bool × Bool × Option California.Date))
  deriving Repr, ToJson, DecidableEq

def enactParcelClaimsPlan : EnactParcelClaimsInput → Plan EnactParcelClaimsValue
  | .readCA_252_1 x =>
    ⟨"252.1",[SingleDecisionsLaw.singleArticle ParcelClaims.nonlocal.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_254_2 x1 x2 =>
    ⟨"254.2",[SingleDecisionsLaw.singleArticle ParcelClaims.waterfowl.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_254 x1 x2 =>
    ⟨"254",[SingleDecisionsLaw.singleArticle ParcelClaims.annualForms.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_259_11 x =>
    ⟨"259.11",[SingleDecisionsLaw.singleArticle ParcelClaims.aircraftDeclaration.rule .outCA_259_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_259_5 x =>
    ⟨"259.5",[SingleDecisionsLaw.singleArticle ParcelClaims.welfareDeclaration.rule .outCA_259_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_259_7 x =>
    ⟨"259.7",[SingleDecisionsLaw.singleArticle ParcelClaims.veteransOrganizationDeclaration.rule .outCA_259_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_259_8 x =>
    ⟨"259.8",[SingleDecisionsLaw.singleArticle ParcelClaims.libraryDeclaration.rule .outCA_259_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_259_9 x =>
    ⟨"259.9",[SingleDecisionsLaw.singleArticle ParcelClaims.museumDeclaration.rule .outCA_259_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_259 x =>
    ⟨"259",[SingleDecisionsLaw.singleArticle ParcelClaims.exhibitionDeclaration.rule .outCA_259_11
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_275_5 x =>
    ⟨"275.5",[SingleDecisionsLaw.singleArticle ParcelClaims.lateVessel.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_276_5 x =>
    ⟨"276.5",[SingleDecisionsLaw.singleArticle ParcelClaims.lateAircraft.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_280 x =>
    ⟨"280",[SingleDecisionsLaw.singleArticle ParcelClaims.commencement.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_281 x =>
    ⟨"281",[SingleDecisionsLaw.singleArticle ParcelClaims.extent.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_282_5 x =>
    ⟨"282.5",[SingleDecisionsLaw.singleArticle ParcelClaims.disallow.rule .outCA_282_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_283 x =>
    ⟨"283",[SingleDecisionsLaw.singleArticle ParcelClaims.redetermination.rule .outCA_283
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_284 x =>
    ⟨"284",[SingleDecisionsLaw.singleArticle ParcelClaims.mistakenGrant.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_286 x =>
    ⟨"286",[SingleDecisionsLaw.singleArticle ParcelClaims.officer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_255_3 x1 x2 =>
    ⟨"255.3",[SingleDecisionsLaw.singleArticle ParcelClaims.mail.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_255_6 x =>
    ⟨"255.6",[SingleDecisionsLaw.singleArticle ParcelClaims.verifyAgain.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_255_7 x =>
    ⟨"255.7",[SingleDecisionsLaw.singleArticle ParcelClaims.documentChange.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactParcelClaimsRule := readPlan enactParcelClaimsPlan
theorem enactParcelClaims_cases (k : String) (x : EnactParcelClaimsInput) (v : Judgments EnactParcelClaimsValue) :
    resolve (enactParcelClaimsRule k) x = some v ↔ permits (enactParcelClaimsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
