import TaxLaw.StatuteResult
import TaxLaw.ApportionFactors
import TaxLaw.ApportionIncome
import TaxLaw.ApportionMethod
import TaxLaw.CombinedReporting
import TaxLaw.GrossBeforeApportionment
import TaxLaw.PropertyAndPayInState
import TaxLaw.StateSourcesOfGroups

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMultistateInput where
  | readCA_25101_15 («input» : Nat × Bool × Bool)
  | readCA_25101_1 («input» : Nat)
  | readCA_25121 («input» : Bool × Bool)
  | readCA_25122 («input» : TaxLaw.Multistate.OtherTax × Bool)
  | readCA_25123 («input» : Bool × TaxLaw.Multistate.Nonbusiness)
  | readCA_25128_7 («input» : Nat × TaxLaw.Multistate.Revenue × Int × California.Enterprise.Factor)
  | readCA_25132 («input» : List TaxLaw.Multistate.Pay)
  | readCA_25134 («input» : List TaxLaw.Multistate.Sale)
  deriving Repr, ToJson, FromJson

inductive EnactMultistateValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_25128_7 (value : SourceReading.Decision (Option Int))
  | outCA_25132 (value : SourceReading.Decision (California.Enterprise.Factor))
  deriving Repr, ToJson, DecidableEq

def enactMultistatePlan : EnactMultistateInput → Plan EnactMultistateValue
  | .readCA_25101_15 x =>
    ⟨"25101.15",[SingleDecisionsLaw.singleArticle Multistate.domesticOnly.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25101_1 x =>
    ⟨"25101.1",[SingleDecisionsLaw.singleArticle Multistate.offshoreAmendment.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25121 x =>
    ⟨"25121",[SingleDecisionsLaw.singleArticle Multistate.mustAllocate.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25122 x =>
    ⟨"25122",[SingleDecisionsLaw.singleArticle Multistate.anotherState.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25123 x =>
    ⟨"25123",[SingleDecisionsLaw.singleArticle Multistate.allocateKind.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25128_7 x =>
    ⟨"25128.7",[SingleDecisionsLaw.singleArticle Multistate.mandatorySales.rule .outCA_25128_7
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25132 x =>
    ⟨"25132",[SingleDecisionsLaw.singleArticle Multistate.payroll.rule .outCA_25132
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_25134 x =>
    ⟨"25134",[SingleDecisionsLaw.singleArticle Multistate.salesFactor.rule .outCA_25132
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactMultistateRule := readPlan enactMultistatePlan
theorem enactMultistate_cases (k : String) (x : EnactMultistateInput) (v : Judgments EnactMultistateValue) :
    resolve (enactMultistateRule k) x = some v ↔ permits (enactMultistateRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
