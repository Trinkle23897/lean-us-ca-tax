import TaxLaw.ProfessionalConsumer
import TaxLaw.UseOnReturn
namespace TaxLaw.Shops
open Lean SourceReading California.Sales
structure Entry where
  on : Date
  foreignRetailCents : Nat
  handCarriedPersonally : Bool
  deriving Repr, ToJson, FromJson
def within30 (a b : Entry) :=
  civilDay a.on ≤ civilDay b.on && civilDay b.on < civilDay a.on+30
def travelBase (x : Entry) (otherWithin30 : Nat) :=
  if x.handCarriedPersonally then qualifiedHandCarriedBase x.foreignRetailCents otherWithin30
  else x.foreignRetailCents
def previous (a b : Entry) := if a.handCarriedPersonally && within30 a b then a.foreignRetailCents else 0
def personalLimit : Article "CA:6405" :=
  ⟨direct (fun q : Entry × Nat => q.1.on.valid) (fun v => travelBase v.1 v.2)⟩
theorem within_limit (a b : Entry) (both : a.handCarriedPersonally && b.handCarriedPersonally)
    (window : within30 a b) :
    travelBase a 0 + travelBase b (previous a b) =
      a.foreignRetailCents+b.foreignRetailCents-80000 := by
  simp only [Bool.and_eq_true] at both
  simp [travelBase,previous,both.1,both.2,window,qualifiedHandCarriedBase]; omega
theorem no_parcel_limit (x : Entry) (n : Nat) (shipped : x.handCarriedPersonally = false) :
    travelBase x n = x.foreignRetailCents := by simp [travelBase,shipped]

structure TwoTrips where
  taxpayer : Returns.WagesOnly
  first : Entry
  next : Entry
  usedAt : Location
  samePersonAllImportsNoPriorPersonalGoodsActualMethodNoOtherPayment : Bool
  deriving Repr, ToJson, FromJson
structure ReturnTravel where
  owner : Personal.Output
  insideSameWindow : Bool
  first : California.Sales.Receipt
  next : California.Sales.Receipt
  useLine91 : Nat
  settlement : Returns.Applied
  deriving Repr, ToJson
def travelBill (x : TwoTrips) : Except String ReturnTravel := do
  let a := x.first
  let b := x.next
  if !x.samePersonAllImportsNoPriorPersonalGoodsActualMethodNoOtherPayment ||
    a.on.stamp > b.on.stamp then
    throw "Establish ordered foreign retail purchases by one person, no other use items or intervening imports, same return, ordinary TPP, no credits or special collection."
  let event := fun (v : Entry) n => compute ⟨v.on,x.usedAt,.taxableUse,travelBase v n,.ordinary,0⟩
  let p ← event a 0
  let q ← event b (previous a b)
  let sheet ← PurchaseTax.compute91 0 false [⟨p,false⟩,⟨q,false⟩]
  let use := sheet.due
  let m ← Returns.withWages x.taxpayer
  let s := m.owner.california
  let payments := x.taxpayer.first.withheldCA+
    (x.taxpayer.jointSpouse.map (·.withheldCA)).getD 0+(s.totalTax-s.netTax).toNat
  return ⟨m.owner,within30 a b,p,q,use,Returns.applyFirst payments use s.totalTax.toNat⟩
def bring (day : Nat) (carry := true) : TwoTrips :=
  ⟨(Returns.buyer false).wages,⟨⟨2025,8,1⟩,70000,true⟩,
    ⟨⟨2025,8,day⟩,120000,carry⟩,.verifiedCity "Los Angeles" "Los Angeles",true⟩

structure PriorTax where
  sale : Bool
  digitalByRemoteOrElectronic : Bool
  imposedHere : Nat
  paidOnSameToOtherStateLocalOrDC : Nat
  timeOfSaleByRetailerOrBeforeLocalUse : Bool
  bothPeriodicEarlierLease : Bool
def allowanceAfter (v : PriorTax) :=
  if (!v.sale || v.digitalByRemoteOrElectronic) &&
    v.timeOfSaleByRetailerOrBeforeLocalUse && !v.bothPeriodicEarlierLease then
    min v.imposedHere v.paidOnSameToOtherStateLocalOrDC else 0
def revisedCredit : Article "CA:6406" := ⟨after27 allowanceAfter⟩
end TaxLaw.Shops
