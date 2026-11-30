import TaxLaw.StatuteResult
import TaxLaw.OperatingAsPartners
import TaxLaw.PartnerPayout
import TaxLaw.PartnerTreatment

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactFirmPartnerInput where
  | readCA_17858 («input» : TaxLaw.FirmPartner.Assignment × Nat)
  | readUS_701 («input» : List TaxLaw.FirmPartner.Assignment × List (TaxLaw.FirmPartner.Kind × Int))
  | readUS_754 («input» : Bool × Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactFirmPartnerValue where
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | outUS_701 (value : SourceReading.Decision (Nat × List (List (TaxLaw.FirmPartner.Kind × Int))))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactFirmPartnerPlan : EnactFirmPartnerInput → Plan EnactFirmPartnerValue
  | .readCA_17858 x =>
    ⟨"17858",[SingleDecisionsLaw.singleArticle FirmPartner.depreciation.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_701 x =>
    ⟨"US:701",[SingleDecisionsLaw.singleArticle FirmPartner.assessed.rule .outUS_701
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_754 x =>
    ⟨"US:754",[SingleDecisionsLaw.singleArticle FirmPartner.bothEvents.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactFirmPartnerRule := readPlan enactFirmPartnerPlan
theorem enactFirmPartner_cases (k : String) (x : EnactFirmPartnerInput) (v : Judgments EnactFirmPartnerValue) :
    resolve (enactFirmPartnerRule k) x = some v ↔ permits (enactFirmPartnerRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
