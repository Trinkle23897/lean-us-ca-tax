import TaxLaw.CollectionLitigation
import TaxLaw.ExciseExecution

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive LotKind where
  | realProperty | ordinaryPersonal | motorVehicle | qualifiedMotorVehicle
  deriving DecidableEq, Repr, ToJson, FromJson
structure PropertyTaking where
  sectionLiability : Bool
  bureau : Agency
  throughAuthorizedAgent : Bool
  delinquent : Date
  day : Date
  amounts : ExciseSecurity.Amounts
  -- §19262(b) amounts and interest not already included above.
  additionalArticle7Cents : Nat
  costsCents : Nat
  ftbAction : Option FranchiseSuit
  debtorIsSupplier : Bool
  debtorIsUser : Bool
  salesTax : Bool
  retailerProperty : Bool
  ccpExecutionExempt : Bool
  kind : LotKind
  belongsToDebtor : Bool
  subjectToTaxLien : Bool
  privateVehicleSale : Bool
  deriving Repr, ToJson, FromJson
def saleAgency (basis : String) : Agency :=
  if basis == "19262" then .franchiseBoard else if basis == "7891" then .controller else .board
def directSeizureOnly (basis : String) :=
  ["11511","38551","6796","19262"].contains basis
def propertyClock (basis : String) (x : PropertyTaking) :=
  if basis == "19262" then x.ftbAction.any fun s =>
    let data := {s.facts with
      suit := x.day
      deficitCents := x.amounts.tax+x.additionalArticle7Cents
      interestCents := x.amounts.interest
      penaltyCents := x.amounts.penalty}
    canSueForFTB {s with facts := data}
  else if directSeizureOnly basis then
    timeFrom (some x.delinquent) (if basis == "11511" then 4 else 3) x.day
  else true
def permitsPrivateSale (basis : String) := basis == "60461" || basis == "9011"
def interestCollectedBySale (basis : String) :=
  !["32371","43431","45551","46441","50128","55181"].contains basis
def effectiveArrears (basis : String) (x : PropertyTaking) :=
  if basis == "19262" then {x.amounts with tax := x.amounts.tax+x.additionalArticle7Cents} else x.amounts
def coveredPropertyAmount (basis : String) (x : PropertyTaking) : Option Nat := do
  let amounts := effectiveArrears basis x
  guard (x.sectionLiability && x.delinquent.valid && x.day.valid && x.delinquent.stamp ≤ x.day.stamp)
  guard (x.bureau == saleAgency basis && (!x.throughAuthorizedAgent || (!directSeizureOnly basis && !x.privateVehicleSale)))
  guard (ExciseSecurity.full amounts > 0 && (basis != "7891" || x.debtorIsSupplier) &&
     (basis != "9011" || x.debtorIsUser) && (basis != "19262" || x.kind != .realProperty))
  if x.privateVehicleSale then
    guard (permitsPrivateSale basis && x.subjectToTaxLien &&
      (x.kind == .qualifiedMotorVehicle || (basis == "9011" && x.kind == .motorVehicle)))
    return ExciseSecurity.full amounts + x.costsCents
  else
    guard (propertyClock basis x && (basis != "6796" || !x.salesTax || (x.retailerProperty && !x.ccpExecutionExempt)))
    let byLien := basis == "30355" || permitsPrivateSale basis
    ExciseSecurity.propertySale byLien (interestCollectedBySale basis) true x.belongsToDebtor x.subjectToTaxLien amounts x.costsCents
def propertyValueDue (basis : String) (x : PropertyTaking) :=
  let amounts := effectiveArrears basis x
  amounts.tax + amounts.penalty + x.costsCents + (if basis == "50128" then 0 else amounts.interest)
def takingClauses (basis : String) (privateLot : Bool) (x : PropertyTaking) :=
  let amount := coveredPropertyAmount basis x
  let approved := x.privateVehicleSale == privateLot && amount.isSome
  [clause approved False (Effect.instruction (if privateLot then "Board may seize and sell this vehicle by private sale."
    else agencyName (saleAgency basis) ++ " may seize and collect by public auction of the property or a sufficient portion.")),
   clause approved False (.cents (amount.getD 0))]
def takeForAuctionRows (src basis : String) (privateLot : Bool) (x : PropertyTaking) : Plan Effect :=
  let additional := if src == "6796" then
    [directRow x.salesTax "Sales tax seizure is limited to retailer property not exempt from execution under the CCP."]
    else []
  ⟨src,[takingClauses basis privateLot x] ++ additional⟩

def singleTruck : PropertyTaking :=
  ⟨true,.board,false,⟨2024,4,3⟩,⟨2025,4,3⟩,⟨900,70,110⟩,0,60,none,
    true,true,true,true,false,.motorVehicle,true,true,false⟩
def privateTruck : PropertyTaking := {singleTruck with privateVehicleSale := true}
theorem vehicle_sale_limits :
    coveredPropertyAmount "9011" privateTruck = some 1140 ∧
    coveredPropertyAmount "60461" privateTruck = none ∧
    coveredPropertyAmount "60461" {privateTruck with kind := .qualifiedMotorVehicle} = some 1140 ∧
    coveredPropertyAmount "6796" {singleTruck with ccpExecutionExempt := true} = none ∧
    coveredPropertyAmount "50128" singleTruck = some 1070 := by decide +kernel
end TaxLaw.StateProcedureLaw
