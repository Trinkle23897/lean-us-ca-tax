import TaxLaw.StatuteResult
import TaxLaw.CollegeAssets
import TaxLaw.DutyProperty
import TaxLaw.ProtectedUses

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCivicPropertyInput where
  | readCA_203_5 («inScope» : Bool)
  | readCA_208 («inScope» : Bool)
  | readCA_235 («leasedTangiblePersonal» : Bool) («ownedByBankOrFinancialCorporation» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactCivicPropertyValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactCivicPropertyPlan : EnactCivicPropertyInput → Plan EnactCivicPropertyValue
  | .readCA_203_5 x =>
    ⟨"203.5",[SingleDecisionsLaw.singleArticle CivicProperty.specialCollege.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_208 x =>
    ⟨"208",[SingleDecisionsLaw.singleArticle CivicProperty.exemptBonds.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_235 x1 x2 =>
    ⟨"235",[SingleDecisionsLaw.singleArticle CivicProperty.lesseeOwns.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactCivicPropertyRule := readPlan enactCivicPropertyPlan
theorem enactCivicProperty_cases (k : String) (x : EnactCivicPropertyInput) (v : Judgments EnactCivicPropertyValue) :
    resolve (enactCivicPropertyRule k) x = some v ↔ permits (enactCivicPropertyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
