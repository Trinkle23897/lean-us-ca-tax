import TaxLaw.MarketEntries
import TaxLaw.TaxableGoods

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for SpecialExcise.Destination, SpecialExcise.Supply

structure SaleEvidence where
  supply : SpecialExcise.Supply
  usPossession : Bool := false
  foreignAircraftReciprocityRequiredAndMissing : Bool := false
  tireOtherQualifyingArticle : Bool := false
  tireForBus : Bool := false
  predominantPublicPaidRoutes : Bool := false
  scheduledRegular : Bool := false
  adultSeatsExcludingDriver : Nat := 0
  substantialAllSchoolBus : Bool := false
  initialSaleFreeCertificationInGoodFaith : Bool := false
  special4053 : Bool := false
  directorInterferenceOrRevenueFinding : Bool := false
  downstreamTaxableDisposition : Bool := false
  subsequentPrice : Nat := 0
  electionAsBoughtPrice : Option Nat := none
  electionOriginalMakerPrice : Option Nat := none
  deriving Repr, ToJson, FromJson

def intercityBus (x : SaleEvidence) :=
  x.predominantPublicPaidRoutes && (x.scheduledRegular || x.adultSeatsExcludingDriver ≥ 20)
def busQualified (x : SaleEvidence) := x.substantialAllSchoolBus || intercityBus x
def resaleDeadline (s : SpecialExcise.Supply) :=
  Procedure.months (Procedure.earlier s.sale s.earlierShipment) 6
def evidenceWithin (s : SpecialExcise.Supply) :=
  s.qualifyingEvidence.any (fun d =>
    d.stamp ≥ (Procedure.earlier s.sale s.earlierShipment).stamp && d.stamp < (resaleDeadline s).stamp)
def furtherSale (s : SpecialExcise.Supply) :=
  s.target == .ownProduction || s.target == .nextProducer

def deliveredFree (x : SaleEvidence) :=
  let s := x.supply
  let tire := s.levy == 4071
  let regular := SpecialExcise.documented s &&
    !(tire && furtherSale s) &&
    !(x.usPossession && s.levy == 4131 && s.target == .exportOrResaleForExport) &&
    !(x.foreignAircraftReciprocityRequiredAndMissing && s.target == .vesselAircraftSupplies)
  let special := tire && SpecialExcise.registerAll s &&
    ((x.tireOtherQualifyingArticle && evidenceWithin s) || (x.tireForBus && busQualified x))
  regular || special

def continuingProtection (x : SaleEvidence) :=
  let t := x.supply.target
  x.initialSaleFreeCertificationInGoodFaith &&
    (x.special4053 || (t != .exportOrResaleForExport && t != .nextProducer &&
      !x.tireOtherQualifyingArticle && deliveredFree
        {x with supply := {x.supply with useQualifiedBeforeOtherUse := true}}))

structure SaleStatus where
  freeOnUse : Bool
  manufacturerProtected : Bool
  downstreamManufacturer : Bool
  downstreamBase : Option Nat
  deriving Repr, DecidableEq, ToJson

def assuredStatus (x : SaleEvidence) : Option SaleStatus := do
  let s := x.supply
  guard (s.sale.valid && s.earlierShipment.all California.Date.valid &&
    s.qualifyingEvidence.all California.Date.valid &&
    !(x.electionAsBoughtPrice.isSome && x.electionOriginalMakerPrice.isSome))
  let free := deliveredFree x
  let maker := (free || continuingProtection x) && furtherSale s && s.levy != 4071 && !x.special4053
  let price := x.electionAsBoughtPrice.getD (x.electionOriginalMakerPrice.getD x.subsequentPrice)
  return ⟨free,continuingProtection x,maker,if maker && x.downstreamTaxableDisposition then some price else none⟩

def saleReliefRows (x : SaleEvidence) : TradeRows :=
  let s := x.supply
  let t := s.target
  let free := deliveredFree x
  let relief (b : Bool) := valueIf (free && b) 0
  let bus (b : Bool) := traceIf (x.tireForBus && b) "Qualified bus"
  let supply (kind : SpecialExcise.Destination) := relief (t == kind)
  let evidence := t == .nextProducer || t == .exportOrResaleForExport

  List.flatten
    [[[relief true],
      [relief (furtherSale s && s.levy != 4071)],
      [supply .exportOrResaleForExport],
      [supply .vesselAircraftSupplies],
      [supply .government],
      [supply .education],
      [supply .collection],
      [relief true],
      [dateIf evidence (resaleDeadline s)],
      [supply .nextProducer],
      [supply .exportOrResaleForExport],
      [traceIf (evidence && !evidenceWithin s) "Relief lapses"],
      [valueIf (continuingProtection x) 0],
      [relief true],
      [relief true],
      [supply .exportOrResaleForExport],
      [supply .vesselAircraftSupplies],
      [supply .government],
      [supply .education],
      [relief (furtherSale s && s.levy != 4071)],
      [relief (furtherSale s && s.levy != 4071)],
      [traceIf (s.levy == 4081 && furtherSale s) "Nonfuel manufacturing defined, 4081 excluded"],
      [bus (busQualified x)],
      [bus (intercityBus x)],
      [bus x.substantialAllSchoolBus],
      [bus (intercityBus x)],
      [bus (intercityBus x && x.scheduledRegular)],
      [bus (intercityBus x && x.adultSeatsExcludingDriver ≥ 20)],
      [bus x.substantialAllSchoolBus],
      [traceIf x.foreignAircraftReciprocityRequiredAndMissing "Aircraft supply privilege unavailable"]],
     List.replicate 3 [relief (s.levy == 4071 && x.tireOtherQualifyingArticle)],
     [[dateIf x.tireOtherQualifyingArticle (resaleDeadline s)],
      [traceIf (s.levy == 4071) "Further manufacture excluded"],
      [relief (s.levy == 4071 && x.tireForBus && busQualified x)]]]

def saleRegistrationRows (x : SaleEvidence) : TradeRows :=
  let s := x.supply

  List.flatten
    [[[traceIf (SpecialExcise.registerAll s) "All applicable registrations or exceptions established"],
      [checkIf (s.target == .government) "State purchaser compliance"],
      [checkIf (!SpecialExcise.registerAll s) "Secretary purchaser waiver"],
      [checkIf true "Federal transactions subject to regulations"],
      [traceIf false "Repealed"],
      [checkIf (s.target == .vesselAircraftSupplies) "Purchaser regulatory compliance"]],
     List.replicate 3 [traceIf x.directorInterferenceOrRevenueFinding "May deny, revoke or suspend registration"],
     [[traceIf x.directorInterferenceOrRevenueFinding "Separate penalties remain"],
      [checkIf true "Other statutory extensions by regulation"],
      [traceIf true "4221(d) definitions"]]]

def saleResumptionRows (x : SaleEvidence) : TradeRows :=
  let v := assuredStatus x
  let price := v.bind (·.downstreamBase)
  let elected := x.electionAsBoughtPrice.isSome || x.electionOriginalMakerPrice.isSome
  let base (b : Bool) := valueIf (price.isSome && b) (price.getD 0 : Nat)

  [[traceIf (v.any (·.downstreamManufacturer)) "Purchaser treated as manufacturer"],
   [base true],
   [base (!elected)],
   [base elected],
   [base x.electionAsBoughtPrice.isSome],
   [base x.electionOriginalMakerPrice.isSome],
   [traceIf (elected && price.isSome) "Elect on return, irrevocable and no price readjustments"]]

def exportedSupply : SaleEvidence :=
  {supply := ⟨true,true,true,true,4161,false,.exportOrResaleForExport,false,
    ⟨2025,3,14⟩,some ⟨2025,3,3⟩,some ⟨2025,9,2⟩⟩}
theorem earlier_shipment_controls :
    deliveredFree exportedSupply ∧
    !deliveredFree {exportedSupply with
      supply := {exportedSupply.supply with qualifyingEvidence := some ⟨2025,9,3⟩}} := by decide +kernel

def assuredSalesCalcRule (k : String) (x : SaleEvidence) : Option (Resolution SaleStatus) := do
  guard (["US:4221","US:4222","US:4223"].contains k)
  let r ← assuredStatus x
  return .onlyWhen true r r

theorem assuredSalesCalc_exact (k : String) (x : SaleEvidence) (r : SaleStatus) :
    resolve (assuredSalesCalcRule k) x = some r ↔ permits (assuredSalesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive SupplyQuestion where
  | saleRelief (facts : SaleEvidence)
  | saleRegistration (facts : SaleEvidence)
  | saleResumption (facts : SaleEvidence)
  deriving Repr, ToJson, FromJson

def assuredSalesPlan : SupplyQuestion → Plan TradeEffect
  | .saleRelief x => ⟨"US:4221",saleReliefRows x⟩
  | .saleRegistration x => ⟨"US:4222",saleRegistrationRows x⟩
  | .saleResumption x => ⟨"US:4223",saleResumptionRows x⟩

abbrev assuredSalesRule := readPlan assuredSalesPlan
theorem assuredSales_cases (k : String) (x : SupplyQuestion) (v : Judgments TradeEffect) :
    resolve (assuredSalesRule k) x = some v ↔ permits (assuredSalesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
