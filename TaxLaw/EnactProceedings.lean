import TaxLaw.StatuteFormats
import TaxLaw.CourtProceeding
import TaxLaw.DistrictAction
import TaxLaw.FailureToPay
import TaxLaw.FederalTaxJudges
import TaxLaw.FiledStatements
import TaxLaw.InRem
import TaxLaw.IndividualRules
import TaxLaw.ReturnConfidentiality
import TaxLaw.RevenueOffenses

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactProceedingsInput where
  | readCA_19542 («input» : TaxLaw.Proceedings.Unlawful)
  | readCA_19708 («input» : TaxLaw.Proceedings.Withholder)
  | readCA_19709 («input» : TaxLaw.Proceedings.Withholder)
  | readCA_19710 («demand» : TaxLaw.Date) («asOf» : TaxLaw.Date) («noReturnInWindow» : Bool)
  | readCA_19711 («input» : Bool × Bool × Bool)
  | readCA_19714 («primarilyDelay» : Bool) («groundlessOrFrivolous» : Bool) («unreasonableFailureToPursue» : Bool)
  | readUS_7202 («input» : TaxLaw.Proceedings.Withholder)
  | readUS_7207 («deliveredToSecretaryWillfully» : Bool) («knowsMaterialFalsityOrFraud» : Bool) («corporate» : Bool)
  | readUS_7209 («coveredStampTransaction» : Bool) («authorized» : Bool)
  | readUS_7210 («dulySummoned» : Bool) («neglectOrNoncompliance» : Bool)
  | readUS_7231 («knowingUndertakingSubject7001» : Bool) («licensed» : Bool) («compliance» : Bool)
  | readUS_7232 («registrationDefault4101» : Bool) («coveredFalseRepresentation» : Bool) («willfulFalseStatement» : Bool)
  | readUS_7270 («4374Failure» : Bool) («intent» : Bool) («tax» : Nat)
  | readUS_7273 («input» : Nat × Bool × Bool)
  | readUS_7302 («intendedUseForRevenueViolation» : Bool) («actualSuchUse» : Bool)
  | readUS_7401 («input» : TaxLaw.Proceedings.GovernmentSuit)
  | readUS_7424 («alreadyParty» : Bool) («claimsLienOnSubject» : Bool)
  | readUS_7441 («input» : Unit)
  | readUS_7446 («input» : Unit)
  | readUS_7452 («input» : Unit)
  | readUS_7455 («certified» : Bool) («registered» : Bool)
  | readUS_7464 («title11Trustee» : Bool) («debtorParty» : Bool)
  | readUS_7473 («input» : TaxLaw.Proceedings.CourtFee)
  deriving Repr, ToJson, FromJson

inductive EnactProceedingsValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_19708 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed × String))
  | outCA_19709 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed))
  | outCA_19714 (value : SourceReading.Decision (String × Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  | outUS_7441 (value : SourceReading.Decision (String × String × String))
  deriving Repr, ToJson, DecidableEq

def enactProceedingsPlan : EnactProceedingsInput → Plan EnactProceedingsValue
  | .readCA_19542 x =>
    ⟨"19542",[SingleDecisionsLaw.singleArticle Proceedings.agencyDisclosure.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19708 x =>
    ⟨"19708",[SingleDecisionsLaw.singleArticle Proceedings.responsibleCA.rule .outCA_19708
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19709 x =>
    ⟨"19709",[SingleDecisionsLaw.singleArticle Proceedings.withheldCA.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19710 x1 x2 x3 =>
    ⟨"19710",[SingleDecisionsLaw.singleArticle Proceedings.mandate.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_19711 x =>
    ⟨"19711",[SingleDecisionsLaw.singleArticle Proceedings.stateStatement.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_19714 x1 x2 x3 =>
    ⟨"19714",[SingleDecisionsLaw.singleArticle Proceedings.unreasonable.rule .outCA_19714
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_7202 x =>
    ⟨"US:7202",[SingleDecisionsLaw.singleArticle Proceedings.responsiblePayor.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7207 x1 x2 x3 =>
    ⟨"US:7207",[SingleDecisionsLaw.singleArticle Proceedings.materialDelivery.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_7209 x1 x2 =>
    ⟨"US:7209",[SingleDecisionsLaw.singleArticle Proceedings.unauthorizedStamp.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_7210 x1 x2 =>
    ⟨"US:7210",[SingleDecisionsLaw.singleArticle Proceedings.defiant.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_7231 x1 x2 x3 =>
    ⟨"US:7231",[SingleDecisionsLaw.singleArticle Proceedings.internationalCollections.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_7232 x1 x2 x3 =>
    ⟨"US:7232",[SingleDecisionsLaw.singleArticle Proceedings.registrationFalse.rule .outCA_19709
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_7270 x1 x2 x3 =>
    ⟨"US:7270",[SingleDecisionsLaw.singleArticle Proceedings.insurance.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_7273 x =>
    ⟨"US:7273",[SingleDecisionsLaw.singleArticle Proceedings.displayStamp.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7302 x1 x2 =>
    ⟨"US:7302",[SingleDecisionsLaw.singleArticle Proceedings.noPropertyRights.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_7401 x =>
    ⟨"US:7401",[SingleDecisionsLaw.singleArticle Proceedings.consentToCollection.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7424 x1 x2 =>
    ⟨"US:7424",[SingleDecisionsLaw.singleArticle Proceedings.intervene.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_7441 x =>
    ⟨"US:7441",[SingleDecisionsLaw.singleArticle Proceedings.constitutionalCourt.rule .outUS_7441
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7446 x =>
    ⟨"US:7446",[SingleDecisionsLaw.singleArticle Proceedings.session.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7452 x =>
    ⟨"US:7452",[SingleDecisionsLaw.singleArticle Proceedings.courtRep.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_7455 x1 x2 =>
    ⟨"US:7455",[SingleDecisionsLaw.singleArticle Proceedings.service.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_7464 x1 x2 =>
    ⟨"US:7464",[SingleDecisionsLaw.singleArticle Proceedings.trustee.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_7473 x =>
    ⟨"US:7473",[SingleDecisionsLaw.singleArticle Proceedings.feeDestination.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactProceedingsRule := readPlan enactProceedingsPlan
theorem enactProceedings_cases (k : String) (x : EnactProceedingsInput) (v : Judgments EnactProceedingsValue) :
    resolve (enactProceedingsRule k) x = some v ↔ permits (enactProceedingsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
