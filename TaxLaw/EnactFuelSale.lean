import TaxLaw.StatuteFormats
import TaxLaw.ExemptSupply
import TaxLaw.FlightAndStorage
import TaxLaw.FuelClassification
import TaxLaw.FuelEnforcement
import TaxLaw.FuelNetwork
import TaxLaw.FuelPermit
import TaxLaw.FuelRecords
import TaxLaw.InterstateFuels
import TaxLaw.RackLiability

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactFuelSaleInput where
  | readCA_60001 («inScope» : Bool)
  | readCA_60013 («input» : TaxLaw.FuelSale.Importer String)
  | readCA_60014 («inScope» : Bool)
  | readCA_60015 («input» : TaxLaw.FuelSale.Roles × Bool)
  | readCA_60017 («input» : Bool × Bool)
  | readCA_60024 («revealsOnlyUponSpecialTest» : Bool)
  | readCA_60029 («input» : TaxLaw.FuelSale.Station)
  | readCA_60030 («input» : TaxLaw.FuelSale.Station)
  | readCA_60035 («input» : Bool × TaxLaw.FuelSale.Station × Bool)
  | readCA_60038 («licensed60151» : Bool)
  | readCA_60040 («charter» : Bool) («x» : TaxLaw.FuelSale.BusUse) («ownsOperatesControls» : Bool)
  | readCA_60047 («input» : Bool × TaxLaw.FuelSale.Station × TaxLaw.FuelSale.Station × Bool)
  | readCA_60053 («input» : Nat × TaxLaw.FuelSale.Movement)
  | readCA_60054 («input» : Nat × TaxLaw.FuelSale.Movement)
  | readCA_60055 («input» : Nat × TaxLaw.FuelSale.Movement)
  | readCA_60056 («qualified» : Bool) («b» : TaxLaw.FuelSale.Backup)
  | readCA_60057 («operatorFueler» : Bool) («b» : TaxLaw.FuelSale.Backup)
  | readCA_60061 («input» : Nat × TaxLaw.FuelSale.Movement)
  | readCA_60106_2 («input» : Bool × Bool × Nat × Nat × Nat)
  | readCA_60111 («usesHere» : Bool) («operatesBeyond» : Bool) («r» : TaxLaw.FuelSale.Rig)
  | readCA_60128 («input» : Bool)
  | readCA_60131 («input» : TaxLaw.FuelSale.Roles × Bool × Bool)
  | readCA_60141 («ownerOperatorOrController» : Bool) («charter» : Bool) («uses» : TaxLaw.FuelSale.BusUse) («operating» : Bool) («licensed» : Bool)
  | readCA_60142 («input» : Bool)
  | readCA_60172 («input» : TaxLaw.FuelSale.Refusal)
  | readCA_60607 («input» : Bool × Bool)
  | readCA_60609 («protectedAccessByOfficial» : Bool) («x» : TaxLaw.FuelSale.Access)
  | readCA_60707 («willfulOrAttempt» : Bool) («rolling» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactFuelSaleValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_60131 (value : SourceReading.Decision (Bool × Bool))
  | outCA_60707 (value : SourceReading.Decision (Option (Nat × Nat × List Nat)))
  deriving Repr, ToJson, DecidableEq

def enactFuelSalePlan : EnactFuelSaleInput → Plan EnactFuelSaleValue
  | .readCA_60001 x =>
    ⟨"60001",[SingleDecisionsLaw.singleArticle FuelSale.shortTitle_60001.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60013 x =>
    ⟨"60013",[SingleDecisionsLaw.singleArticle FuelSale.enterer_60013.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60014 x =>
    ⟨"60014",[SingleDecisionsLaw.singleArticle FuelSale.agency_60014.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60015 x =>
    ⟨"60015",[SingleDecisionsLaw.singleArticle FuelSale.licensee_60015.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60017 x =>
    ⟨"60017",[SingleDecisionsLaw.singleArticle FuelSale.stateBoundary_60017.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60024 x =>
    ⟨"60024",[SingleDecisionsLaw.singleArticle FuelSale.colorless_60024.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60029 x =>
    ⟨"60029",[SingleDecisionsLaw.singleArticle FuelSale.bulkMove_60029.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60030 x =>
    ⟨"60030",[SingleDecisionsLaw.singleArticle FuelSale.bulkSystem_60030.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60035 x =>
    ⟨"60035",[SingleDecisionsLaw.singleArticle FuelSale.throughput_60035.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60038 x =>
    ⟨"60038",[SingleDecisionsLaw.singleArticle FuelSale.registeredVendor_60038.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60040 x1 x2 x3 =>
    ⟨"60040",[SingleDecisionsLaw.singleArticle FuelSale.busOperator_60040.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_60047 x =>
    ⟨"60047",[SingleDecisionsLaw.singleArticle FuelSale.pipeline_60047.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60053 x =>
    ⟨"60053",[SingleDecisionsLaw.singleArticle FuelSale.whom_60053.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60054 x =>
    ⟨"60054",[SingleDecisionsLaw.singleArticle FuelSale.whom_60054.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60055 x =>
    ⟨"60055",[SingleDecisionsLaw.singleArticle FuelSale.whom_60055.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60056 x1 x2 =>
    ⟨"60056",[SingleDecisionsLaw.singleArticle FuelSale.qualified_60056.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_60057 x1 x2 =>
    ⟨"60057",[SingleDecisionsLaw.singleArticle FuelSale.fueler_60057.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_60061 x =>
    ⟨"60061",[SingleDecisionsLaw.singleArticle FuelSale.whom_60061.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60106_2 x =>
    ⟨"60106.2",[SingleDecisionsLaw.singleArticle FuelSale.divert_60106_2.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60111 x1 x2 x3 =>
    ⟨"60111",[SingleDecisionsLaw.singleArticle FuelSale.user_60111.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_60128 x =>
    ⟨"60128",[SingleDecisionsLaw.singleArticle FuelSale.extendAdministration_60128.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60131 x =>
    ⟨"60131",[SingleDecisionsLaw.singleArticle FuelSale.supplierPermit_60131.rule .outCA_60131
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60141 x1 x2 x3 x4 x5 =>
    ⟨"60141",[SingleDecisionsLaw.singleArticle FuelSale.busPermit_60141.rule .outCA_60131
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5))]⟩
  | .readCA_60142 x =>
    ⟨"60142",[SingleDecisionsLaw.singleArticle FuelSale.form_60142.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60172 x =>
    ⟨"60172",[SingleDecisionsLaw.singleArticle FuelSale.beforeRefusal_60172.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60607 x =>
    ⟨"60607",[SingleDecisionsLaw.singleArticle FuelSale.conference_60607.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_60609 x1 x2 =>
    ⟨"60609",[SingleDecisionsLaw.singleArticle FuelSale.confidential_60609.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_60707 x1 x2 =>
    ⟨"60707",[SingleDecisionsLaw.singleArticle FuelSale.aggravated_60707.rule .outCA_60707
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactFuelSaleRule := readPlan enactFuelSalePlan
theorem enactFuelSale_cases (k : String) (x : EnactFuelSaleInput) (v : Judgments EnactFuelSaleValue) :
    resolve (enactFuelSaleRule k) x = some v ↔ permits (enactFuelSaleRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
