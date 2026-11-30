import TaxLaw.SingleArticleOutcomes
import TaxLaw.InterstateFuels
import TaxLaw.MarkedFuel
import TaxLaw.RackLiability
import TaxLaw.TransportAccounts
import TaxLaw.UseFuels

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificFuelTest where
  | byCA_60062 («facts» : TaxLaw.FuelSale.Terminal)
  | byCA_60103 («facts» : TaxLaw.FuelSale.NoticeFacts)
  | byCA_60112 («facts» : TaxLaw.FuelSale.Rig)
  | byCA_60113 («facts» : TaxLaw.FuelSale.Rig)
  | byCA_60653 («facts» : TaxLaw.Date)
  | byCA_8620 («facts» : TaxLaw.FuelSale.Rig)
  | byCA_8621 («facts» : TaxLaw.FuelSale.Rig)
  | byCA_9304 («facts» : TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive SpecificFuelResult where
  | test (value : SourceReading.Decision (Bool))
  | resultCA_60653 (value : SourceReading.Decision (TaxLaw.Date))
  deriving Repr, ToJson, DecidableEq

def specificFuelPlan : SpecificFuelTest → Plan SpecificFuelResult
  | .byCA_60062 x =>
    ⟨"60062",[singleArticle FuelSale.mark_60062.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_60103 x =>
    ⟨"60103",[singleArticle FuelSale.documentaryNotice_60103.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_60112 x =>
    ⟨"60112",[singleArticle FuelSale.rig_60112.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_60113 x =>
    ⟨"60113",[singleArticle FuelSale.pleasure_60113.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_60653 x =>
    ⟨"60653",[singleArticle FuelSale.synchronized_60653.rule .resultCA_60653
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_8620 x =>
    ⟨"8620",[singleArticle FuelSale.interstateRig_8620.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_8621 x =>
    ⟨"8621",[singleArticle FuelSale.pleasureRig_8621.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_9304 x =>
    ⟨"9304",[singleArticle FuelSale.synchronized_9304.rule .resultCA_60653
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificFuelRule := readPlan specificFuelPlan
theorem specificFuel_cases (k : String) (x : SpecificFuelTest) (v : Judgments SpecificFuelResult) :
    resolve (specificFuelRule k) x = some v ↔ permits (specificFuelRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
