import TaxLaw.FirstUseAndRentalValue
import TaxLaw.FuelUse
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SalesAct (Inventory)

structure Movement where
    resaleLayerCommingledAndFungible : Bool
    stock : Inventory
    sale : Bool
    quantity : Nat
    deriving Repr,ToJson,FromJson

def enoughForDraw (x : Movement) :=
   x.resaleLayerCommingledAndFungible && x.quantity≤x.stock.resale+x.stock.other

def depleted (q : Inventory) (taken : Inventory) : Inventory × Inventory :=
    (taken,⟨q.resale-taken.resale,q.other-taken.other⟩)

def moveStock (x : Movement) :=
   if x.resaleLayerCommingledAndFungible then SalesAct.step x.stock x.sale x.quantity else none

theorem inventory_layers (x : Movement) (r : Inventory × Inventory) :
   moveStock x=some r ↔
     enoughForDraw x ∧ r.1.resale+r.1.other=x.quantity ∧
     r.2.resale+r.1.resale=x.stock.resale ∧ r.2.other+r.1.other=x.stock.other ∧
     (if x.sale then r.1.other=0 ∨ r.2.resale=0 else r.1.resale=0 ∨ r.2.other=0) := by
   obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := r
   cases s : x.sale <;> simp [moveStock,SalesAct.step,SalesAct.draw,enoughForDraw,s] <;> grind

def inventory (sold : Bool) : Movement := ⟨true,⟨10,7⟩,sold,12⟩

open JointCondition (ManufacturerTax CertificateResult)
def requestValid (x : ManufacturerTax) :=
   x.facts.wasEligible≤x.facts.priorPurchases && x.facts.expectedEligible≤x.facts.expectedPurchases &&
     x.facts.affectedExcise≤x.amountPaidCents

def taxOnFuelChange (x : ManufacturerTax) := (JointCondition.certificate x).toOption

def certificateAmount (x : ManufacturerTax) (recaptured : Option California.Sales.Receipt) : CertificateResult :=
    let allow := JointCondition.mayCertify x
    ⟨allow,x.facts.gaveCertificate && !allow,JointCondition.excludedExcise x,
     recaptured.map (fun _ => x.reportingPeriodContainingUse),recaptured⟩

theorem period_of_fuel_use (x : ManufacturerTax) (r : CertificateResult) :
   taxOnFuelChange x=some r ↔ requestValid x ∧
    (if JointCondition.disqualifiedUse x then
       ∃ a,JointCondition.exciseTakenBack x = .ok a ∧ r=certificateAmount x (some a)
     else r=certificateAmount x none) := by
    have bound : (x.facts.wasEligible > x.facts.priorPurchases ||
         x.facts.expectedEligible > x.facts.expectedPurchases ||
         x.facts.affectedExcise > x.amountPaidCents) = !requestValid x := by
        simp [requestValid];grind
    simp only [taxOnFuelChange,JointCondition.certificate,bound]
    cases ok : requestValid x
    · change (none : Option CertificateResult)=_ ↔ _
      simp
    · cases d : JointCondition.disqualifiedUse x <;> cases t : JointCondition.exciseTakenBack x <;>
        simp [Bind.bind,Except.bind,certificateAmount,Pure.pure,Except.pure,Except.toOption,eq_comm]

theorem prior_and_expected_majorities (x : ManufacturerTax) :
    JointCondition.mayCertify x ↔ x.paidSection4081or4091 ∧ x.facts.permit ∧
     x.facts.similarBusiness ∧ 2*x.facts.wasEligible>x.facts.priorPurchases ∧
     2*x.facts.expectedEligible>x.facts.expectedPurchases := by
    simp [JointCondition.mayCertify,SalesAct.fuelPermit];grind
end TaxLaw.RetailTransactionsLaw
