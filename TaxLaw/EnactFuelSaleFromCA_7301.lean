import TaxLaw.StatuteFormats
import TaxLaw.ExemptSupply
import TaxLaw.FlightAndStorage
import TaxLaw.FuelNetwork
import TaxLaw.FuelPermit
import TaxLaw.FuelRecords
import TaxLaw.IndividualRules
import TaxLaw.RackLiability
import TaxLaw.RegionalFuel
import TaxLaw.TransitBonds
import TaxLaw.UseFuels
import TaxLaw.UsePermit

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactFuelSaleFromCA_7301Input where
  | readCA_7301 («inScope» : Bool)
  | readCA_7309 («input» : TaxLaw.FuelSale.Station)
  | readCA_7310 («input» : TaxLaw.FuelSale.Station)
  | readCA_7311 («input» : TaxLaw.FuelSale.Importer String)
  | readCA_7321 («withinExteriorLimits» : Bool) («usTerritory» : Bool)
  | readCA_7324 («x» : TaxLaw.FuelSale.Roles) («supplierLicense» : Bool)
  | readCA_7330 («bulkPipe» : Bool) («start» : TaxLaw.FuelSale.Station) («dest» : TaxLaw.FuelSale.Station) («distinctSites» : Bool)
  | readCA_7341 («owns» : Bool) («site» : TaxLaw.FuelSale.Station) («position» : Bool)
  | readCA_7365 («n» : Nat) («kind» : TaxLaw.FuelSale.Movement)
  | readCA_7366 («n» : Nat) («kind» : TaxLaw.FuelSale.Movement)
  | readCA_7367 («operatorFueler» : Bool) («b» : TaxLaw.FuelSale.Backup)
  | readCA_7368 («n» : Nat) («kind» : TaxLaw.FuelSale.Movement)
  | readCA_7369 («n» : Nat) («kind» : TaxLaw.FuelSale.Movement)
  | readCA_7392 («u» : TaxLaw.FuelSale.JetUser) («dealerSaleOrOwnUse» : Bool) («gallons» : Nat)
  | readCA_7393 («input» : TaxLaw.Date × Option TaxLaw.Date × Nat × Nat)
  | readCA_7394 («u» : TaxLaw.FuelSale.JetUser) («writtenExemption» : Bool) («gallons» : Nat) («day» : TaxLaw.Date)
  | readCA_7397 («consistentWithChapter» : Bool)
  | readCA_7404 («input» : Bool × Bool × Nat × Nat × Nat)
  | readCA_7451 («x» : TaxLaw.FuelSale.Roles) («acts» : Bool) («hasPriorLicense» : Bool)
  | readCA_7452 («inScope» : Bool)
  | readCA_7492 («input» : TaxLaw.FuelSale.Refusal)
  | readCA_8254 («neededOtherStateCollaboration» : Bool) («outsideCA» : Bool)
  | readCA_8507 («inScope» : Bool)
  | readCA_8521 («perResolution» : Bool) («belowPar» : Bool) («private» : Bool)
  | readCA_8601 («inScope» : Bool)
  | readCA_8702 («inScope» : Bool)
  | readCA_8712 («input» : Bool)
  | readCA_8733 («c» : TaxLaw.FuelSale.Collection) («tax» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactFuelSaleFromCA_7301Value where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_7393 (value : SourceReading.Decision (TaxLaw.Date × Nat))
  | outCA_7451 (value : SourceReading.Decision (Bool × Bool))
  deriving Repr, ToJson, DecidableEq

def enactFuelSaleFromCA_7301Plan : EnactFuelSaleFromCA_7301Input → Plan EnactFuelSaleFromCA_7301Value
  | .readCA_7301 x =>
    ⟨"7301",[SingleDecisionsLaw.singleArticle FuelSale.shortTitle_7301.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7309 x =>
    ⟨"7309",[SingleDecisionsLaw.singleArticle FuelSale.bulkMove_7309.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7310 x =>
    ⟨"7310",[SingleDecisionsLaw.singleArticle FuelSale.bulkSystem_7310.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7311 x =>
    ⟨"7311",[SingleDecisionsLaw.singleArticle FuelSale.enterer_7311.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7321 x1 x2 =>
    ⟨"7321",[SingleDecisionsLaw.singleArticle FuelSale.stateBoundary_7321.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7324 x1 x2 =>
    ⟨"7324",[SingleDecisionsLaw.singleArticle FuelSale.licensee_7324.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7330 x1 x2 x3 x4 =>
    ⟨"7330",[SingleDecisionsLaw.singleArticle FuelSale.pipeline_7330.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_7341 x1 x2 x3 =>
    ⟨"7341",[SingleDecisionsLaw.singleArticle FuelSale.throughput_7341.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_7365 x1 x2 =>
    ⟨"7365",[SingleDecisionsLaw.singleArticle FuelSale.whom_7365.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7366 x1 x2 =>
    ⟨"7366",[SingleDecisionsLaw.singleArticle FuelSale.whom_7366.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7367 x1 x2 =>
    ⟨"7367",[SingleDecisionsLaw.singleArticle FuelSale.fueler_7367.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7368 x1 x2 =>
    ⟨"7368",[SingleDecisionsLaw.singleArticle FuelSale.whom_7368.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7369 x1 x2 =>
    ⟨"7369",[SingleDecisionsLaw.singleArticle FuelSale.whom_7369.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_7392 x1 x2 x3 =>
    ⟨"7392",[SingleDecisionsLaw.singleArticle FuelSale.dealerTax_7392.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_7393 x =>
    ⟨"7393",[SingleDecisionsLaw.singleArticle FuelSale.reportAviation_7393.rule .outCA_7393
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7394 x1 x2 x3 x4 =>
    ⟨"7394",[SingleDecisionsLaw.singleArticle FuelSale.changed_7394.rule .outCA_7393
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_7397 x =>
    ⟨"7397",[SingleDecisionsLaw.singleArticle FuelSale.extendAdministration_7397.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7404 x =>
    ⟨"7404",[SingleDecisionsLaw.singleArticle FuelSale.divert_7404.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7451 x1 x2 x3 =>
    ⟨"7451",[SingleDecisionsLaw.singleArticle FuelSale.supplierPermit_7451.rule .outCA_7451
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_7452 x =>
    ⟨"7452",[SingleDecisionsLaw.singleArticle FuelSale.form_7452.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7492 x =>
    ⟨"7492",[SingleDecisionsLaw.singleArticle FuelSale.beforeRefusal_7492.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8254 x1 x2 =>
    ⟨"8254",[SingleDecisionsLaw.singleArticle FuelSale.conference_8254.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_8507 x =>
    ⟨"8507",[SingleDecisionsLaw.singleArticle FuelSale.rules_8507.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8521 x1 x2 x3 =>
    ⟨"8521",[SingleDecisionsLaw.singleArticle FuelSale.sale_8521.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_8601 x =>
    ⟨"8601",[SingleDecisionsLaw.singleArticle FuelSale.name_8601.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8702 x =>
    ⟨"8702",[SingleDecisionsLaw.singleArticle FuelSale.form_8702.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8712 x =>
    ⟨"8712",[SingleDecisionsLaw.singleArticle FuelSale.form_8712.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_8733 x1 x2 =>
    ⟨"8733",[SingleDecisionsLaw.singleArticle FuelSale.stateDebt_8733.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactFuelSaleFromCA_7301Rule := readPlan enactFuelSaleFromCA_7301Plan
theorem enactFuelSaleFromCA_7301_cases (k : String) (x : EnactFuelSaleFromCA_7301Input) (v : Judgments EnactFuelSaleFromCA_7301Value) :
    resolve (enactFuelSaleFromCA_7301Rule k) x = some v ↔ permits (enactFuelSaleFromCA_7301Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
