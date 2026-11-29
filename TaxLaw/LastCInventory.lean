import TaxLaw.SubchapterCCoordination
namespace TaxLaw.SubSLaw
open Lean
/-- Inventory values as of the last C year end. Tax increase
    separately computed; expression per installment is in cents. -/
structure StockGoods where
 wasCBeforeFirstS : Bool
 inventoryAssetUnder471 : Bool
 used472 : Bool
 retail : Bool
 retailFIFO : Nat
 cost : Nat
 market : Nat
 lifo : Nat
 taxIncrease : Nat
 lastCUnextended : Nat
 nextThreeUnextended : List Nat
 affiliationExceptionByRegulation : Bool
 deriving Repr,ToJson,FromJson
def firstIn (x : StockGoods) := if x.retail then x.retailFIFO else min x.cost x.market
def added (x : StockGoods) :=
 SmallFirm.lifoRecapture x.wasCBeforeFirstS (x.inventoryAssetUnder471 && x.used472) (firstIn x) x.lifo
structure PaymentPlan where
 incomeAndInventoryBasisIncrease : Nat
 eachCents : Nat
 dueUnextended : List Nat
 noAffiliation : Bool
 exceptions1367a2DAnd1371c1 : Bool
 interestUnder : Nat
 excludedFromStateEstimates : Bool
 deriving Repr,ToJson,DecidableEq
def installments (ca : Bool) (x : StockGoods) : Option PaymentPlan :=
 let r:=added x
 let tax:=x.taxIncrease
 if (r>0 || tax==0) && x.nextThreeUnextended.length==3 then
   some ⟨r,25*tax,if tax>0 then x.lastCUnextended::x.nextThreeUnextended else [],
       r>0 && !x.affiliationExceptionByRegulation,tax>0,if ca then 19101 else 6601,ca⟩
 else none
theorem lifo_schedule (ca : Bool) (x : StockGoods) (v : PaymentPlan) :
 installments ca x=some v ↔
   (v.incomeAndInventoryBasisIncrease>0 ∨ x.taxIncrease=0) ∧ x.nextThreeUnextended.length=3 ∧
   v.incomeAndInventoryBasisIncrease=(if x.inventoryAssetUnder471 ∧ x.used472 ∧ x.wasCBeforeFirstS
    then firstIn x-x.lifo else 0) ∧
   4*v.eachCents=100*x.taxIncrease ∧
   v.dueUnextended=(if x.taxIncrease>0 then x.lastCUnextended::x.nextThreeUnextended else []) ∧
   (v.noAffiliation=true ↔ v.incomeAndInventoryBasisIncrease>0 ∧ ¬x.affiliationExceptionByRegulation) ∧
   (v.exceptions1367a2DAnd1371c1=true ↔ x.taxIncrease>0) ∧
   v.interestUnder=(if ca then 19101 else 6601) ∧ v.excludedFromStateEstimates=ca := by
 have a : added x=(if x.inventoryAssetUnder471 ∧ x.used472 ∧ x.wasCBeforeFirstS
    then firstIn x-x.lifo else 0):=by simp [added,SmallFirm.lifoRecapture,and_left_comm,and_comm]
 rw [←a]
 cases v
 simp [installments];grind
def closingStock : StockGoods :=
 ⟨true,true,true,false,83000,94401,94001,84000,2101,20250415,[20260316,20270315,20280315],false⟩
structure CorporateRule where
 electionNumber : Nat
 allowedToIndividual : Bool
 denial703a2 : Bool
 expense248 : Bool
 corporationOrPredecessorCTaxYearsAgo : Option Nat
 separatelyAffectsShareholder : Bool
 deriving Repr,FromJson,ToJson
def formerC (x : CorporateRule) :=
 x.corporationOrPredecessorCTaxYearsAgo.any (fun n=>0<n && n≤3)
def ordinaryItems (q : CorporateRule) :=
 (q.expense248 || (q.allowedToIndividual && !q.denial703a2),formerC q,
   q.electionNumber==617 || q.electionNumber==901,q.separatelyAffectsShareholder)
theorem individuals_except (q : CorporateRule) (v : Bool × Bool × Bool × Bool) :
 some (ordinaryItems q)=some v ↔
 (v.1=true ↔ q.expense248 ∨ (q.allowedToIndividual ∧ ¬q.denial703a2)) ∧
 (v.2.1=true ↔ ∃ n,q.corporationOrPredecessorCTaxYearsAgo=some n ∧ 1≤n ∧ n≤3) ∧
 (v.2.2.1=true ↔ q.electionNumber=617 ∨ q.electionNumber=901) ∧
 v.2.2.2=q.separatelyAffectsShareholder := by
 rcases v with ⟨a,b,c,d⟩
 cases t:q.corporationOrPredecessorCTaxYearsAgo <;>simp [ordinaryItems,formerC,t] <;>grind
end TaxLaw.SubSLaw
