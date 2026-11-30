import TaxLaw.StatuteResult
import TaxLaw.DeathCollections
import TaxLaw.ForeignEstateAssets

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSuccessionInput where
  | readUS_2103 («input» : List TaxLaw.Succession.Located)
  | readUS_2205 («unusedField1» : Bool) («paidOnPropertyByOther» : Nat) («undistributed» : Bool) («equitablePayors» : Bool)
  | readUS_2206 («unusedField1» : Bool) («s» : TaxLaw.Succession.Reimbursement)
  | readUS_2207 («unusedField1» : Bool) («s» : TaxLaw.Succession.Reimbursement)
  deriving Repr, ToJson, FromJson

inductive EnactSuccessionValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outUS_2205 (value : SourceReading.Decision (Nat × Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def enactSuccessionPlan : EnactSuccessionInput → Plan EnactSuccessionValue
  | .readUS_2103 x =>
    ⟨"US:2103",[SingleDecisionsLaw.singleArticle Succession.foreignScope.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_2205 x1 x2 x3 x4 =>
    ⟨"US:2205",[SingleDecisionsLaw.singleArticle Succession.equitable.rule .outUS_2205
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readUS_2206 x1 x2 =>
    ⟨"US:2206",[SingleDecisionsLaw.singleArticle Succession.fromProceeds.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_2207 x1 x2 =>
    ⟨"US:2207",[SingleDecisionsLaw.singleArticle Succession.fromPowers.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactSuccessionRule := readPlan enactSuccessionPlan
theorem enactSuccession_cases (k : String) (x : EnactSuccessionInput) (v : Judgments EnactSuccessionValue) :
    resolve (enactSuccessionRule k) x = some v ↔ permits (enactSuccessionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
