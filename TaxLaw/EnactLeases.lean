import TaxLaw.StatuteFormats
import TaxLaw.IsolatedTransfers
import TaxLaw.Leases
import TaxLaw.Transport

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLeasesInput where
  | readCA_6006_1 («input» : TaxLaw.Leases.Period)
  | readCA_6010_1 («input» : TaxLaw.Leases.Period)
  | readCA_6367 («input» : TaxLaw.Transport.Asset × TaxLaw.Leases.Occasional)
  | readCA_6390 («input» : Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactLeasesValue where
  | outCA_6006_1 (value : SourceReading.Decision (TaxLaw.Leases.Character))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactLeasesPlan : EnactLeasesInput → Plan EnactLeasesValue
  | .readCA_6006_1 x =>
    ⟨"6006.1",[SingleDecisionsLaw.singleArticle Leases.lessor.rule .outCA_6006_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6010_1 x =>
    ⟨"6010.1",[SingleDecisionsLaw.singleArticle Leases.lessee.rule .outCA_6006_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6367 x =>
    ⟨"6367",[SingleDecisionsLaw.singleArticle Leases.generalExemption.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6390 x =>
    ⟨"6390",[SingleDecisionsLaw.singleArticle Leases.noSecondTax.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLeasesRule := readPlan enactLeasesPlan
theorem enactLeases_cases (k : String) (x : EnactLeasesInput) (v : Judgments EnactLeasesValue) :
    resolve (enactLeasesRule k) x = some v ↔ permits (enactLeasesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
