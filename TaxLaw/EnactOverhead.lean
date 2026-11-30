import TaxLaw.StatuteFormats
import TaxLaw.CapitalExpenses
import TaxLaw.Entertainment

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactOverheadInput where
  | readCA_24426 («input» : Bool × Bool × Nat)
  | readCA_24430 («input» : Bool × TaxLaw.Overhead.Invoice)
  | readUS_266 («input» : Bool × Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactOverheadValue where
  | outCA_24426 (value : SourceReading.Decision (Nat × Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactOverheadPlan : EnactOverheadInput → Plan EnactOverheadValue
  | .readCA_24426 x =>
    ⟨"24426",[SingleDecisionsLaw.singleArticle Overhead.addCA.rule .outCA_24426
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24430 x =>
    ⟨"24430",[SingleDecisionsLaw.singleArticle Overhead.expenseCA.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_266 x =>
    ⟨"US:266",[SingleDecisionsLaw.singleArticle Overhead.addToBasis.rule .outCA_24426
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactOverheadRule := readPlan enactOverheadPlan
theorem enactOverhead_cases (k : String) (x : EnactOverheadInput) (v : Judgments EnactOverheadValue) :
    resolve (enactOverheadRule k) x = some v ↔ permits (enactOverheadRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
