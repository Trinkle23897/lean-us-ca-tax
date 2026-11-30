import TaxLaw.FeedAndSellerEvents

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw RetailTransactionsLaw
open California (Date)

inductive StockTreatment where
  | retainedForSale | deliveryOrRepairAccommodation (fairRentPerLoan : List Nat)
  | frequentDemoMixed (fairRentOtherUse : Nat) | equipment (choice : EquipmentElection) | other
  deriving Repr, ToJson, FromJson
structure RetailStockUse where
  certificate : Bool
  resalePurpose : Bool
  storageOnly : Bool
  use : StockTreatment
  priceCents : Nat
  firstDay : Date
  deriving Repr, ToJson, FromJson
def stockUse (s : StockTreatment) : Option SalesAct.Use :=
  match s with
  | .retainedForSale => some .holdsForSaleRetentionDisplayOnly
  | .deliveryOrRepairAccommodation r => some (.deliveryOrRepairAccommodation r)
  | .frequentDemoMixed r => some (.frequentDemoMixed r)
  | .equipment x =>
    if electRental x then (rentBase x).map (fun r => .onlyMTELease true r none)
    else some .other
  | .other => some .other
def stockCharge (storage : Bool) (p : RetailStockUse) : Option Accrual := do
  let u ← stockUse p.use
  initialMeasure storage ⟨p.certificate,p.resalePurpose,p.storageOnly,u,p.priceCents,p.firstDay⟩
def resaleStockRows (src : String) (p : RetailStockUse) : Plan RegionalEffect :=
  let a := stockCharge (src == "6244") p
  let r := a.getD ⟨none,0,false,false⟩
  let taxable := r.taxableFromStamp.isSome
  let amount := fun b => regionalAmount (taxable && b) r.measureCents
  ⟨src,[regionalRow taxable "Purchaser liable from first taxable storage or use." ++ startsOn taxable p.firstDay ++
      amount true ++ seek a.isNone "Check first use and rental reimbursement.",
    amount (p.use matches .deliveryOrRepairAccommodation _),amount (p.use matches .frequentDemoMixed _),
    regionalRow (r.electionIrrevocable && r.eachPeriodIncludingOutsideCalifornia)
      "Binding election. Report fair rental each period even outside California.",
    amount r.electionIrrevocable ++ regionalRow r.electionIrrevocable
      "Contract rentals net of reimbursement, substituting board value on finding of nominal rent."]⟩
def equipmentCertificateRows (src : String) (p : SpecialLessor) : Plan RegionalEffect :=
  let a := limitedUse p
  ⟨src,[regionalRow a.1 "May issue certificate solely for fair-rental reporting under §§6094(d) and 6244(d).",
    regionalRow a.2 "Apply rule also to pending merger or acquisition matter."]⟩

structure PurchasedWithCertificate where
  specialHome : Option ResidentialPurchase
  retailerPurchasingMobilehome : Bool
  knowinglyNoOrdinaryBusinessResale : Bool
  personalGain : Bool
  evadingTax : Bool
  taxAbsentCertificate : Nat
  deriving Repr, ToJson, FromJson
def improperResale (p : PurchasedWithCertificate) : SalesAct.FalseResale :=
  let allowed := p.retailerPurchasingMobilehome && p.specialHome.any
    (fun q => GoodsLaw.newOccupancy true q.home || GoodsLaw.newOccupancy false q.home)
  ⟨allowed,p.knowinglyNoOrdinaryBusinessResale,p.personalGain,p.evadingTax,p.taxAbsentCertificate⟩
def certificateMisuseRows (src : String) (p : PurchasedWithCertificate) : Plan RegionalEffect :=
  let x := improperResale p
  let a := falseDocument x
  let b := !x.exception6012_8or9 && x.knowinglyGaveCertificateForNonResale
  ⟨src,[regionalRow x.exception6012_8or9 "Mobilehome certificate exception.",
    regionalRow a.2.2 "Misdemeanor under §7153.",
    regionalRow b "Issuer, including corporate officer or employee, owes tax and any additional penalty per purchase." ++
      regionalAmount b a.1 ++ regionalAmount b a.2.1]⟩
def rentedEquipment (day : Nat) : RetailStockUse :=
  ⟨true,true,false,.equipment (onRental day),800000,⟨2025,3,22⟩⟩
def wrongCertificate : PurchasedWithCertificate := ⟨none,false,true,true,false,10000⟩
theorem elected_rental_and_certificate_misuse :
    (stockCharge true (rentedEquipment 121)).map (·.measureCents) = some 40000 ∧
    (stockCharge false (rentedEquipment 122)).map (·.measureCents) = some 800000 ∧
    falseDocument (improperResale wrongCertificate) = (10000,50000,false) ∧
    falseDocument (improperResale {wrongCertificate with
      specialHome := some (newManufacturedPurchase true), retailerPurchasingMobilehome := true}) =
      (0,0,false) := by decide +kernel

end TaxLaw.StateProcedureLaw
