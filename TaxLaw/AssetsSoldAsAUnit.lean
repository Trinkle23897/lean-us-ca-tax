import TaxLaw.BusinessAppraisal
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Parcel (Stock Portfolio Part Craft)
deriving instance Repr, ToJson, FromJson for Craft

inductive MixedAssets where
  | parcels (p : Portfolio)
  | enterprise (unitAppraised goingConcern exclusivity otherIntangibles : Nat)
  | exemptAssets (p : Part)
  | stock (s : Stock) (discoveredValue year : Nat)
  | orchard (growersTreesOrVinesPersonal heldForOrchardOrVineyard plantedThisYear nursery : Bool)
  | craft (v : Craft) (usRegisteredEnrolledOrLicensed federalOceanographicFinding : Bool)
  deriving Repr, ToJson, FromJson

inductive AssetValue where
  | outside
  | allocatedPrice (presumptionArises rebutted : Bool)
      (valueNumeratorsForEachAsset : List Nat) (denominator : Nat) (assetsExemptBy212Or219 : List Bool)
  | reflectRealtyAttributesAndMayAssumeNecessaryRights (withoutEnterpriseIntangibles : Nat)
  | exemptUnderRule (free : Bool)
  | inventory (stock : Bool) (conclusivePrecedingLienValue : Option Nat)
  | mustExcludeFromAssessment (yes : Bool)
  | vessel (onWater documented usVessel oceanographic : Bool)
  deriving Repr, ToJson, DecidableEq

def unitPrices (p : Portfolio) :=
  let basis := if p.preponderanceRebutsPrice then Parcel.portfolioValue p else p.statutoryPurchaseDollars
  p.independentlyAppraisedAmounts.map fun member => basis * member.2

def unitLevy : String → MixedAssets → Option (Resolution AssetValue)
  | "110",.parcels p => do
    guard (p.multipleParcelsOtherRulesAndIntangiblesSeparated && Parcel.portfolioValue p>0 &&
      (p.independentlyAppraisedAmounts.filter (fun pair => Parcel.isParcel pair.1)).length≥2)
    return .onlyWhen true .outside
      (.allocatedPrice (Parcel.presumed p) p.preponderanceRebutsPrice (unitPrices p)
         (Parcel.portfolioValue p) (p.independentlyAppraisedAmounts.map (fun z => Parcel.exemptAsset z.1)))
  | k,.enterprise unit business exclusive rights => do
    guard ((k=="110" || k=="212") && business+exclusive+rights≤unit)
    return .onlyWhen true .outside
               (.reflectRealtyAttributesAndMayAssumeNecessaryRights (unit-business-exclusive-rights))
  | "212",.exemptAssets part =>
    some (.onlyWhen true .outside (.exemptUnderRule (Parcel.intangibleOrFinancial part)))
  | "129",.stock s v _ =>
    some ⟨true,s.mayNotBeLegallySoldOrLeasedInState && s.notReported441,.outside,
             .inventory (Parcel.inventory s) none, .inventory (Parcel.inventory s) (some v)⟩
  | "219",.stock s _ y =>
    some (.onlyWhen (y≥1980) .outside (.mustExcludeFromAssessment (Parcel.inventory s)))
  | "223",.orchard plantedSpecies marketed planted nursery =>
    some ⟨plantedSpecies && marketed && planted,nursery,.exemptUnderRule false,
                                .exemptUnderRule true,.exemptUnderRule false⟩
  | "130",.craft c federal qualified =>
    some (.onlyWhen true .outside (.vessel (Parcel.boat c) (Parcel.documented c)
       (Parcel.documented c && federal && !c.documentedUSYacht) (Parcel.boat c && qualified)))
  | _,_ => none

theorem sum_of_allocations (p : Portfolio) (unrebutted : p.preponderanceRebutsPrice=false) :
    (unitPrices p).sum = p.statutoryPurchaseDollars * Parcel.portfolioValue p := by
  simp only [unitPrices,unrebutted,Bool.false_eq_true,↓reduceIte,Parcel.portfolioValue]
  induction p.independentlyAppraisedAmounts with
  | nil => simp
  | cons first rest ih => simp [ih,Nat.mul_add]

theorem rented_machine_excluded (x : Stock) (v : Nat) :
  resolve (unitLevy "219") (.stock {x with actuallyRentedAtLien:=true} v 2025) =
     some (.mustExcludeFromAssessment false) := by
  rw [← Parcel.stock_changes x]
  rfl

theorem equipment_exception (s : Stock)
    (isEquipment : s.machineryOrOfficeContents) (notHeld : s.ordinarySaleOrLease=false) :
    Parcel.inventory s = false := by simp [Parcel.inventory,isEquipment,notHeld]

def forLease (rented illegal : Bool) : MixedAssets :=
  .stock ⟨true,false,false,rented,true,false,illegal,true⟩ 27000 2025

def industrialUnit (rebut : Bool) : MixedAssets :=
  .parcels ⟨true,true,rebut,900000,
            [(.acquiredParcel,300000),(.acquiredParcel,400000),(.enterpriseIntangible,300000)],true⟩

theorem mixed_or_exempt (k : String) (x : MixedAssets) (v : AssetValue) :
    resolve (unitLevy k) x=some v ↔ permits (unitLevy k) x v :=
  prescribed_effect (unitLevy k) x v
end TaxLaw.RealEstateLaw
