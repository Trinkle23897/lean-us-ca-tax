import TaxLaw.SpecialMerchandise
import TaxLaw.SalesDuties
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
open SalesAct (WhenDue)
deriving instance Repr,ToJson,FromJson for WhenDue
-- The sole-show premise includes all representatives. Duration counts
-- partial days and tests every rolling 12 months. At-show orders include
-- later sales pursuant to those orders. Related volumes use IRC 267(b).
def Authorized : Retail.Representative → Prop
 | .none => False
 | .agent => True
 | .onlyTradeShows days priorNet thisOrder =>
    thisOrder ∨ ¬ (days ≤ 15 ∧ priorNet ≤ 10000000)
theorem trade_show_order (s : Retail.Representative) :
     Retail.representative s ↔ Authorized s := by
    cases s <;> simp [Retail.representative,Authorized]; grind
def PhysicalOrEconomic (n : Retail.Nexus) :=
    n.officeOrPlace ∨ Authorized n.representative ∨ n.otherEstablishedStateDuty ∨
    50000000 < n.stateDeliveries.prior.sum ∨ 50000000 < n.stateDeliveries.beforeThisSale.sum
theorem either_year (n : Retail.Nexus) : Retail.stateNexus n ↔ PhysicalOrEconomic n := by
  simp [Retail.stateNexus,PhysicalOrEconomic,←trade_show_order,Retail.reaches,
       California.Sales.economicNexusCents,or_assoc]

structure Collection where
  date : Date
  finalAdverseDecision : Option Date
  nexus : Retail.Nexus
  retailerSellingGoodsForConsumptionHere : Bool
  rentalsOnPropertyHere : Bool
  exemptChapterThreePointFiveOrFour : Bool
  except6292Or6293 : Bool
  leaseTaxedOnRent : Bool
  firstTaxableLater : Bool
  deriving Repr,ToJson,FromJson
def findings (x : Collection) : SalesAct.Collection :=
   ⟨x.date,false,x.finalAdverseDecision,x.nexus,x.rentalsOnPropertyHere,false,false,none,false,
    false,false,x.exemptChapterThreePointFiveOrFour || x.except6292Or6293,
    x.retailerSellingGoodsForConsumptionHere,x.leaseTaxedOnRent,x.firstTaxableLater⟩
def activeDuty (x : Collection) := x.date.valid2025 && x.finalAdverseDecision.all Date.valid &&
   SalesAct.variant (findings x) == some .economic
def collectAt (x : Collection) : Option WhenDue :=
   if activeDuty x then some (SalesAct.collecting (findings x) .economic) else none
def DutyWithReceipt (x : Collection) :=
  x.retailerSellingGoodsForConsumptionHere ∧ ¬x.except6292Or6293 ∧ ¬x.exemptChapterThreePointFiveOrFour ∧
    (PhysicalOrEconomic x.nexus ∨ x.rentalsOnPropertyHere)
def Timing (x : Collection) : WhenDue → Prop
   | .noDutyHere => ¬DutyWithReceipt x
   | .leasePayment => DutyWithReceipt x ∧ x.leaseTaxedOnRent
   | .taxableUse => DutyWithReceipt x ∧ ¬x.leaseTaxedOnRent ∧ x.firstTaxableLater
   | .sale => DutyWithReceipt x ∧ ¬x.leaseTaxedOnRent ∧ ¬x.firstTaxableLater
theorem collection_with_receipt (x : Collection) (v : WhenDue) :
    collectAt x = some v ↔ activeDuty x ∧ Timing x v := by
   have p : SalesAct.engaged (findings x) .economic ↔
       PhysicalOrEconomic x.nexus ∨ x.rentalsOnPropertyHere := by
      simp [SalesAct.engaged,findings,SalesAct.physical,←either_year,Retail.stateNexus];grind
   simp only [collectAt,SalesAct.collecting]
   cases v <;> simp [Timing,DutyWithReceipt,p] <;> simp only [findings] at * <;> grind
theorem stops_on_judgment (x : Collection) (j : Date)
    (d : x.finalAdverseDecision = some j) (l : j.stamp ≤ x.date.stamp) :
    collectAt x = none := by
   simp [collectAt,activeDuty,SalesAct.variant,findings,d,l]
-- The registered program has no output conferring or denying civil jurisdiction.
end TaxLaw.GoodsLaw
