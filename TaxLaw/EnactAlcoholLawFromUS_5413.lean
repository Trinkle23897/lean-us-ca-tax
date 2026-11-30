import TaxLaw.StatuteFormats
import TaxLaw.BreweryTransfer
import TaxLaw.ExciseSanctions
import TaxLaw.ExciseWaivers
import TaxLaw.FailureToPay
import TaxLaw.OperationControls

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAlcoholLawFromUS_5413Input where
  | readUS_5413 («inScope» : Bool)
  | readUS_5416 («originalConsumerContainer» : Bool) («filled» : Bool)
  | readUS_5417 («input» : Bool × Bool × Bool)
  | readUS_5501 («input» : TaxLaw.AlcoholLaw.Vinegar)
  | readUS_5503 («inScope» : Bool)
  | readUS_5552 («inScope» : Bool)
  | readUS_5554 («input» : TaxLaw.AlcoholLaw.Duty × Bool)
  | readUS_5556 («inScope» : Bool)
  | readUS_5559 («inScope» : Bool)
  | readUS_5560 («input» : Bool × Bool)
  | readUS_5561 («input» : TaxLaw.AlcoholLaw.Duty × Bool)
  | readUS_5562 («input» : TaxLaw.AlcoholLaw.Duty × Bool)
  | readUS_5602 («distiller» : Bool) («fraudAttemptOrIntent» : Bool) («attorneyGeneralWrittenPermission» : Bool)
  | readUS_5605 («input» : Bool × Bool)
  | readUS_5606 («inScope» : Bool)
  | readUS_5610 («input» : Bool)
  | readUS_5611 («eligibleSeizure» : Bool) («courtAppraisers» : Nat) («value» : Nat) («security» : Nat) («corporateSuretyApprovedInOpenCourt» : Bool)
  | readUS_5614 («seizedOutsideQualifiedPlaceOrTransit» : Bool) («insideButSpecifiedNoncompliance» : Bool)
  | readUS_5662 («materialAlterationOnRequiredLabel» : Bool) («authorized» : Bool)
  | readUS_5671 («evadedOrAttempted5051Tax» : Bool) («fraudulentRecordFailure» : Bool)
  | readUS_5672 («specifiedBrewerBreach» : Bool) («intentToDefraud» : Bool)
  | readUS_5673 («input» : Bool × Bool × Bool)
  | readUS_5682 («inScope» : Bool)
  | readUS_5683 («input» : Bool)
  | readUS_5687 («violation» : Bool) («specificCriminalPenalty» : Bool)
  | readUS_5216 («input» : Bool)
  | readUS_5512 («originallyFree5511» : Bool) («affectedProductOrSourceBps» : Nat) («unlawfulSaleTransportOrUse» : Bool)
  | readUS_5558 («input» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactAlcoholLawFromUS_5413Value where
  | instruction (value : SourceReading.Decision (String))
  | outUS_5416 (value : SourceReading.Decision (Bool × Bool))
  | test (value : SourceReading.Decision (Bool))
  | outUS_5602 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed × String × Bool))
  | outUS_5605 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed))
  | outUS_5671 (value : SourceReading.Decision (Option TaxLaw.Proceedings.Printed × String))
  | outUS_5672 (value : SourceReading.Decision (Option TaxLaw.Proceedings.Printed))
  | outUS_5683 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed × String))
  deriving Repr, ToJson, DecidableEq

def enactAlcoholLawFromUS_5413Plan : EnactAlcoholLawFromUS_5413Input → Plan EnactAlcoholLawFromUS_5413Value
  | .readUS_5413 x =>
    ⟨"US:5413",[SingleDecisionsLaw.singleArticle AlcoholLaw.anotherBrewer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5416 x1 x2 =>
    ⟨"US:5416",[SingleDecisionsLaw.singleArticle AlcoholLaw.packaging.rule .outUS_5416
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5417 x =>
    ⟨"US:5417",[SingleDecisionsLaw.singleArticle AlcoholLaw.pilot.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5501 x =>
    ⟨"US:5501",[SingleDecisionsLaw.singleArticle AlcoholLaw.establish.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5503 x =>
    ⟨"US:5503",[SingleDecisionsLaw.singleArticle AlcoholLaw.regulated.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5552 x =>
    ⟨"US:5552",[SingleDecisionsLaw.singleArticle AlcoholLaw.protection.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5554 x =>
    ⟨"US:5554",[SingleDecisionsLaw.singleArticle AlcoholLaw.pilotRelief.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5556 x =>
    ⟨"US:5556",[SingleDecisionsLaw.singleArticle AlcoholLaw.differing.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5559 x =>
    ⟨"US:5559",[SingleDecisionsLaw.singleArticle AlcoholLaw.quantities.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5560 x =>
    ⟨"US:5560",[SingleDecisionsLaw.singleArticle AlcoholLaw.cumulative.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5561 x =>
    ⟨"US:5561",[SingleDecisionsLaw.singleArticle AlcoholLaw.defense.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5562 x =>
    ⟨"US:5562",[SingleDecisionsLaw.singleArticle AlcoholLaw.catastrophe.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5602 x1 x2 x3 =>
    ⟨"US:5602",[SingleDecisionsLaw.singleArticle AlcoholLaw.distillerFraud.rule .outUS_5602
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_5605 x =>
    ⟨"US:5605",[SingleDecisionsLaw.singleArticle AlcoholLaw.reportingWillful.rule .outUS_5605
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5606 x =>
    ⟨"US:5606",[SingleDecisionsLaw.singleArticle AlcoholLaw.containersAndPermits.rule .outUS_5605
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5610 x =>
    ⟨"US:5610",[SingleDecisionsLaw.singleArticle AlcoholLaw.condemnation.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5611 x1 x2 x3 x4 x5 =>
    ⟨"US:5611",[SingleDecisionsLaw.singleArticle AlcoholLaw.receiver.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5))]⟩
  | .readUS_5614 x1 x2 =>
    ⟨"US:5614",[SingleDecisionsLaw.singleArticle AlcoholLaw.burden.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5662 x1 x2 =>
    ⟨"US:5662",[SingleDecisionsLaw.singleArticle AlcoholLaw.alteredMeaning.rule .outUS_5605
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5671 x1 x2 =>
    ⟨"US:5671",[SingleDecisionsLaw.singleArticle AlcoholLaw.beerFraud.rule .outUS_5671
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5672 x1 x2 =>
    ⟨"US:5672",[SingleDecisionsLaw.singleArticle AlcoholLaw.brewerFailure.rule .outUS_5672
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5673 x =>
    ⟨"US:5673",[SingleDecisionsLaw.singleArticle AlcoholLaw.premisesInterest.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5682 x =>
    ⟨"US:5682",[SingleDecisionsLaw.singleArticle AlcoholLaw.unauthorizedEntryOrDamage.rule .outUS_5605
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5683 x =>
    ⟨"US:5683",[SingleDecisionsLaw.singleArticle AlcoholLaw.brandOffense.rule .outUS_5683
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5687 x1 x2 =>
    ⟨"US:5687",[SingleDecisionsLaw.singleArticle AlcoholLaw.residual.rule .outUS_5605
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5216 x =>
    ⟨"US:5216",[SingleDecisionsLaw.singleArticle AlcoholLaw.operations.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5512 x1 x2 x3 =>
    ⟨"US:5512",[SingleDecisionsLaw.singleArticle AlcoholLaw.subjectAfter.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_5558 x =>
    ⟨"US:5558",[SingleDecisionsLaw.singleArticle AlcoholLaw.officers.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAlcoholLawFromUS_5413Rule := readPlan enactAlcoholLawFromUS_5413Plan
theorem enactAlcoholLawFromUS_5413_cases (k : String) (x : EnactAlcoholLawFromUS_5413Input) (v : Judgments EnactAlcoholLawFromUS_5413Value) :
    resolve (enactAlcoholLawFromUS_5413Rule k) x = some v ↔ permits (enactAlcoholLawFromUS_5413Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
