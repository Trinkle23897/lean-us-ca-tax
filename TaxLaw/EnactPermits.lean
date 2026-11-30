import TaxLaw.StatuteResult
import TaxLaw.ConditionalSupportServices
import TaxLaw.Permits
import TaxLaw.Premises
import TaxLaw.SeparateSellerPermits
import TaxLaw.SupportServices

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPermitsInput where
  | readCA_6073_1 («input» : Bool × Bool × Bool)
  | readCA_6158 («input» : TaxLaw.Permits.Organizer × TaxLaw.Permits.Application)
  | readCA_6168 («input» : Int × Int × Int)
  deriving Repr, ToJson, FromJson

inductive EnactPermitsValue where
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_6168 (value : SourceReading.Decision (Int × String))
  deriving Repr, ToJson, DecidableEq

def enactPermitsPlan : EnactPermitsInput → Plan EnactPermitsValue
  | .readCA_6073_1 x =>
    ⟨"6073.1",[SingleDecisionsLaw.singleArticle Permits.noExtraForms.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6158 x =>
    ⟨"6158",[SingleDecisionsLaw.singleArticle Permits.department.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6168 x =>
    ⟨"6168",[SingleDecisionsLaw.singleArticle Permits.assuranceFund.rule .outCA_6168
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPermitsRule := readPlan enactPermitsPlan
theorem enactPermits_cases (k : String) (x : EnactPermitsInput) (v : Judgments EnactPermitsValue) :
    resolve (enactPermitsRule k) x = some v ↔ permits (enactPermitsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
