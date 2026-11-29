import TaxLaw.ClassOfRetainedAssets
namespace TaxLaw.PropertyPartnerLaw
open Lean
open FirmPartner (Sale Gain onTransfer Exchange Acquisition)
deriving instance Repr, ToJson, FromJson for Acquisition
/-- Overall amount realized is net of selling expenses. Inventory
    and other attributable amounts are disjoint, valued after §751(f). -/
def gain (ca : Bool) := onTransfer ca
theorem split_price (ca : Bool) (q : Sale) (v : Gain) :
 some (gain ca q)=some v ↔
    v.amountRealized + q.sellingCosts = (q.cashAndValue:Int)+q.debtFreed ∧
    v.ordinary = q.fs.ordinaryReceivablesAndRecapture + q.fs.inventory +
       (if ca then 0 else (q.fs.foreignStock1248+q.fs.naturalResources1254:Nat)) ∧
    v.capital+v.ordinary+q.taxBasis=v.amountRealized := by
 cases v; cases ca <;> simp [gain,onTransfer,FirmPartner.receivables] <;> omega
structure Goods where
 basis : Nat
 market : Nat
 acquiredWithPrincipalAvoidancePurpose : Bool
 deriving Repr,FromJson,ToJson

def qualified (xs : List Goods) :=
 xs.filter (fun x=> !x.acquiredWithPrincipalAvoidancePurpose)
def worth (xs : List Goods) := ((qualified xs).map Goods.market).sum
def aggregate (xs : List Goods) := ((qualified xs).map Goods.basis).sum

/-- Test one separately identified portion of a distribution. -/
structure Swap where
 hotForOtherOrOtherForHot : Bool
 contributedPortion : Bool
 payment736a : Bool
 exchangedReceivable : Bool
 exchangedInventory : Bool
 allInventoriesAfterAttribution : List Goods
 deriving Repr,FromJson,ToJson
def exchange (q : Swap) :=
 let xs:=q.allInventoriesAfterAttribution
 FirmPartner.deemSale ⟨q.hotForOtherOrOtherForHot,q.contributedPortion||q.payment736a,
          q.exchangedReceivable,if q.exchangedInventory then worth xs else 0, aggregate xs⟩
theorem distribution_exchange (q : Swap) (v : Bool) :
 some (exchange q)=some v ↔
   (v=true ↔ q.hotForOtherOrOtherForHot ∧ ¬q.contributedPortion ∧ ¬q.payment736a ∧
     (q.exchangedReceivable ∨ (q.exchangedInventory ∧
       100*worth q.allInventoriesAfterAttribution > 120*aggregate q.allInventoriesAfterAttribution))) := by
 cases v <;> cases t:q.exchangedInventory <;>
    simp [exchange,FirmPartner.deemSale,FirmPartner.appreciated,t] <;>grind
def stocked (one : Nat) : Swap :=
 ⟨true,false,false,false,true,[⟨10000,12000+one,false⟩,⟨100000,20000,true⟩]⟩

/-- For §751(f) the fractions are field-specific ownership shares
    through a chain, including a trust only as the regulations permit. -/
def through (q : Nat × List (Nat × Nat)) :=
 if q.2.all (fun (a,b)=> b>0 && a≤b) then
    some (q.1*(q.2.map Prod.fst).prod,(q.2.map Prod.snd).prod) else none
theorem joint_ownership (q : Nat × List (Nat × Nat)) (v : Nat × Nat) :
 through q=some v ↔ (∀ ab∈q.2,0<ab.2 ∧ ab.1≤ab.2) ∧
   v.1=q.1*(q.2.map Prod.fst).prod ∧ v.2=(q.2.map Prod.snd).prod := by
 rcases v with ⟨x,y⟩;simp [through];grind

def purchase (q : Acquisition) := FirmPartner.acquired q
theorem origin_for_cost (q : Acquisition) (v : Wealth.Basis) :
 some (purchase q)=some v ↔ v.loss≤v.gain ∧
   match q with
   | .cost totalCost => v.gain=totalCost ∧ v.loss=totalCost
   | .bequest old value back ird => v=Wealth.inherited old (value-ird) back
   | .gift old value taxable paid => v=Wealth.gifted old value taxable paid := by
 cases v; cases q <;>simp [purchase,FirmPartner.acquired,Wealth.inherited,Wealth.gifted] <;>grind
end TaxLaw.PropertyPartnerLaw
