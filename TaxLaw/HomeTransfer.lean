import TaxLaw.DeedBill
import TaxLaw.ClosingStatements
import TaxLaw.PaidAssets
namespace TaxLaw.LocalLevies
open SourceReading Procedure Merchants Lean
def sellerCost (s : Home.Sale) (paidDollars : Nat) : Home.Sale :=
 { s with sellingExpenses := s.sellingExpenses + paidDollars }
theorem transfer_gain (s : Home.Sale) (paid : Nat) (ca : Bool) :
 (Home.compute (sellerCost s paid) ca).gain = (Home.compute s ca).gain - paid := by
 cases ca <;> simp [Home.compute,sellerCost] <;> omega
structure HomeClosing where
 closing : ReturnsData.Closing
 deed : Deed
 personallySoldWholeAndNoExpensesDuplicated : Bool
 transferPaidBySeller : Nat
 transferPaidByBuyer : Nat
 deriving Repr,ToJson,FromJson
structure Closed where
 transferTax : Bill
 sellerExpense : Nat
 addedBuyerBasis : Nat
 income : ReturnsData.ClosedSale
 netIncomeTax : Int
 deriving Repr,DecidableEq,ToJson
def close (p : HomeClosing) : Except String Closed := do
 let s := p.closing.sale
 if !p.personallySoldWholeAndNoExpensesDuplicated || s.sold != p.deed.signed ||
    s.grossProceeds*100 != p.deed.considerationOrValueCents || !p.deed.coveredRealtyConveyance ||
    p.deed.foreclosure.isSome || !p.deed.possibleExceptions.isEmpty then
   throw "Use one matching personal home sale, no foreclosure, exclusion from transfer tax or duplicate selling costs."
 let amount ← transfer p.deed
 if (p.transferPaidBySeller+p.transferPaidByBuyer)*100 != amount.totalCents then
   throw "Reconcile actual whole-dollar seller and buyer transfer tax payments."
 let income ← ReturnsData.legalClosing { p.closing with sale:=sellerCost s p.transferPaidBySeller }
 return ⟨amount,p.transferPaidBySeller,p.transferPaidByBuyer,income,income.usTax+income.stateTax⟩
def saleScenario (seller : Bool) : HomeClosing :=
 let init := ReturnsData.agentSale 400000 false
 let base := (SpecialAssets.sameAmount 0).owner
 let first := { init with base:=base, sale:={init.sale with sellingExpenses:=0} }
 let d := { exampleDeed 40000000 with signed:=first.sale.sold }
 ⟨first,d,true,if seller then 440 else 0,if seller then 0 else 440⟩
end TaxLaw.LocalLevies
