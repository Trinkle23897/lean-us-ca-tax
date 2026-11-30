import TaxLaw.ProductBill
import TaxLaw.LocalCaseProof
namespace TaxLaw.SaleExemptionsLaw
open Lean
/-! §6351. A grant under one provision determines scope and amount.
Consumer treatment affects the resale side. A partial rate reduction
keeps the protected local and constitutional taxes. -/
open Products

structure Basis where
 grossReceiptsCents : Nat
 exemptReceiptsCents : Nat
 deriving Repr,ToJson,FromJson

def salesRemainder (x : Basis) :=
 if x.exemptReceiptsCents ≤ x.grossReceiptsCents
 then some (x.grossReceiptsCents-x.exemptReceiptsCents) else none

theorem exempt_receipts_once (x : Basis) (v : Nat) :
 salesRemainder x=some v ↔ v+x.exemptReceiptsCents=x.grossReceiptsCents := by
 simp [salesRemainder];grind

structure Terms where
 sectionNumber : String
 eligible : Bool
 excepted : Bool
 ordinary : Effect
 alternative : Effect

def Terms.classify (x : Terms) : Result :=
 ⟨x.sectionNumber, if !x.eligible then .noGrant else if x.excepted then x.alternative else x.ordinary⟩

def claim (id : String) (includeItem : Bool) (bar : Bool := false)
    (ordinary : Effect := .exemptBoth) (alternative : Effect := .noGrant) : Terms :=
 ⟨id,includeItem,bar,ordinary,alternative⟩

def byNumber (key : String) (x : Result) :=
 if key=x.provision then some x.effect else none

def entitlement (x : Terms) (key : String) (v : Effect) :=
 key=x.sectionNumber ∧
 ((¬x.eligible ∧ v = .noGrant) ∨ (x.eligible ∧ x.excepted ∧ v=x.alternative) ∨
    (x.eligible ∧ ¬x.excepted ∧ v=x.ordinary))

theorem authorized_effect (key : String) (x : Terms) (v : Effect) :
 byNumber key x.classify=some v ↔ entitlement x key v := by
 simp [byNumber,entitlement,Terms.classify];grind

theorem covered_events (kind : California.Sales.Kind) (grant : Products.Effect) :
 Products.reliefScope kind grant ↔
    grant = .exemptBoth ∨ (kind = .retailSale ∧ (grant = .consumer ∨ grant = .exemptSale)) ∨
    (kind = .taxableUse ∧ grant = .exemptUse) := by
 cases kind <;> cases grant <;> simp [Products.reliefScope]
end TaxLaw.SaleExemptionsLaw
