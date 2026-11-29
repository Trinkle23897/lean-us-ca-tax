import TaxLaw.TransportProducts
import TaxLaw.WaterDiscovery

namespace TaxLaw.Products
open Lean SourceReading California

structure Fixed where
  contractDate : Nat
  atDate : Nat
  enumeratedContractObligation : Bool
  terminableOnNotice : Bool
  still6051_2 : Bool
  still6051_5 : Bool
  still6051_6 : Bool
  formerlyExemptCategoryD : Bool
  july14Rate : Nat

def locked (p : Fixed) (threshold : Nat) :=
  p.contractDate < threshold && p.enumeratedContractObligation && !p.terminableOnNotice

def quakeContract : Article "CA:6376" :=
  ⟨direct (fun p => locked p 19891107 && 19891201 ≤ p.atDate && p.atDate ≤ 19901231)
    (fun _ => "Exempt five percent of covered taxes")⟩
def rates91 (p : Fixed) :=
  (2500+(if p.still6051_2 then 5000 else 0)+(if p.still6051_5 then 5000 else 0),
    if p.formerlyExemptCategoryD then p.july14Rate else 0)
def olderContract : Article "CA:6376.1" :=
  ⟨direct (fun p => locked p 19910715 && p.atDate ≥ 19910715) rates91⟩
def laterContract : Article "CA:6376.2" :=
  ⟨direct (fun p => locked p 19930701 && p.atDate ≥ 19930701 && p.still6051_6)
    (fun _ => Effect.specifiedRate 5000)⟩

structure Production where
  primarily512191 : Bool
  qualifyingPropertyNotManagementFurnitureInventoryStorage : Bool
  telePostOrSupportHours : Nat
  total : Nat
  certificateRetained : Bool
  divertedOrRemovedInFirstYear : Bool

def postproduction : Article "CA:6378" :=
  ⟨direct (fun x : Production => x.primarily512191 && x.qualifyingPropertyNotManagementFurnitureInventoryStorage &&
     atleastHalf x.telePostOrSupportHours x.total && x.certificateRetained)
    (fun x => (Effect.specifiedRate 50000,x.divertedOrRemovedInFirstYear,"Recover purchaser tax at cost and interest on diversion"))⟩

structure Maker where
  taxpayerOrEntireCombinedGroup : Multistate.Revenue
  exception25128c1 : Option Bool
  equipment : Retail.Equipment
  date : Date
  location : Sales.Location
  price : Nat
  changedOrRemoved : Option Date
  deriving Repr, ToJson, FromJson

structure MachineReceipt where
  threeFactors : Bool
  disqualified : Bool
  purchase : Sales.Receipt
  additionalCents : Nat
  includingRecaptureCents : Nat
  deriving Repr, ToJson, DecidableEq

/-- Verify the existing input to Retail.qualified rather than silently
    override an inconsistent group declaration. §25128(c) changed in
    2025. Do not infer the scope of the c(1) reference by renumbering. -/
def factory (s : Maker) : Except String MachineReceipt := do
  if Multistate.gross s.taxpayerOrEntireCombinedGroup = 0 then throw "Identify gross business receipts"
  let special := Multistate.method s.taxpayerOrEntireCombinedGroup 2025 == .equalThree
  if special && s.exception25128c1.isNone then throw "Resolve §6377.1(b) and §25128(c)(1) activity exception"
  let denied := special && s.exception25128c1 != some true
  if denied != s.equipment.disqualifiedApportioningTrade ||
     s.changedOrRemoved.any (fun d => !d.valid || d.stamp < s.date.stamp) then
    throw "Review group apportionment and postpurchase change"
  let treatment ← Retail.treatment s.date (.equipment s.equipment)
  let first ← Sales.compute ⟨s.date,s.location,.retailSale,s.price,treatment,0⟩
  let extra := (s.changedOrRemoved.map (fun d => Retail.clawback s.date d true
                  first.baseCents first.partialBaseCents first.ratePPM)).getD 0
  return ⟨special,denied,first,extra,first.netCents+extra⟩

def manufacturing : Article "CA:6377.1" :=
  ⟨direct (fun p => p.date.valid2025) (fun p => (factory p).toOption)⟩

def mine (extract : Nat) : Maker :=
  ⟨⟨0,extract,0,1000000-extract⟩,some false,
    {Cases.tool with disqualifiedApportioningTrade := extract > 500000, priorGroupCents := 19999600000},
   ⟨2025,3,1⟩,.verifiedAllIn 90000,1000000,none⟩
theorem manufacturing_link :
    (factory (mine 500000)).toOption.map MachineReceipt.includingRecaptureCents = some 74250 ∧
    (factory (mine 500001)).toOption.map MachineReceipt.includingRecaptureCents = some 90000 ∧
    (factory {mine 500001 with exception25128c1 := none}).toOption = none := by decide +kernel

end TaxLaw.Products
