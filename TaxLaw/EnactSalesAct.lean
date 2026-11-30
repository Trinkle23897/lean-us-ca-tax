import TaxLaw.StatuteResult
import TaxLaw.IndividualRules
import TaxLaw.Resale
import TaxLaw.ResaleEquipmentAndAuctions
import TaxLaw.SalesDuties
import TaxLaw.SalesRates

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSalesActInput where
  | readCA_6051_3 («input» : TaxLaw.Date × Bool)
  | readCA_6092_1 («input» : Bool × Bool × Bool)
  | readCA_6095 («input» : Bool × TaxLaw.SalesAct.Inventory × Bool × Nat)
  | readCA_6201_3 («input» : TaxLaw.Date × Bool)
  | readCA_6202_5 («input» : Bool × Bool × Bool)
  | readCA_6245 («input» : Bool × TaxLaw.SalesAct.Inventory × Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactSalesActValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | instruction (value : SourceReading.Decision (String))
  | outCA_6095 (value : SourceReading.Decision (Option (TaxLaw.SalesAct.Inventory × TaxLaw.SalesAct.Inventory)))
  deriving Repr, ToJson, DecidableEq

def enactSalesActPlan : EnactSalesActInput → Plan EnactSalesActValue
  | .readCA_6051_3 x =>
    ⟨"6051.3",[SingleDecisionsLaw.singleArticle SalesAct.quarterSale.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6092_1 x =>
    ⟨"6092.1",[SingleDecisionsLaw.singleArticle SalesAct.leaseSale.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6095 x =>
    ⟨"6095",[SingleDecisionsLaw.singleArticle SalesAct.fungibleSale.rule .outCA_6095
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6201_3 x =>
    ⟨"6201.3",[SingleDecisionsLaw.singleArticle SalesAct.quarterUse.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6202_5 x =>
    ⟨"6202.5",[SingleDecisionsLaw.singleArticle SalesAct.zoo.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6245 x =>
    ⟨"6245",[SingleDecisionsLaw.singleArticle SalesAct.fungibleUse.rule .outCA_6095
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSalesActRule := readPlan enactSalesActPlan
theorem enactSalesAct_cases (k : String) (x : EnactSalesActInput) (v : Judgments EnactSalesActValue) :
    resolve (enactSalesActRule k) x = some v ↔ permits (enactSalesActRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
