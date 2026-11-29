import TaxLaw.EarlySElections
namespace TaxLaw.SubSLaw
open Lean
/-- Amounts are disjoint after any regulatory rental and royalty
    exclusions. Provide paired interest exclusions net of overlap. -/
structure Receipts where
 grossFromOther : Nat
 capitalExceptSecuritiesNet : Int
 stockAndSecuritySales : List Int
 royaltiesRentsAnnuitiesBeforeFinanceExclusion : Nat
 directlyFromActiveFinanceRents : Nat
 interest : Nat
 ordinaryInventoryCreditInterest : Nat
 activeFinanceInterestNotOnInventory : Nat
 dividends : Nat
 subsidiaryActiveDividendsMeeting1504 : Nat
 requiredBankDividendsRemaining : Nat
 activeFinanceDividendsRemaining : Nat
 lendingFinance542c6 : Bool
 bankOrDepository : Bool
 categoryAdjustmentsAndSourceConfirmed : Bool
 deriving Repr,FromJson,ToJson
structure Counted where
 gross : Nat
 investment : Nat
 deriving Repr,DecidableEq,ToJson,FromJson
def fromFinance (q : Receipts) (n : Nat) := if q.lendingFinance542c6 then n else 0
def interestExcepted (q : Receipts) :=
 if q.bankOrDepository then q.interest
 else q.ordinaryInventoryCreditInterest+fromFinance q q.activeFinanceInterestNotOnInventory
def dividendExcepted (q : Receipts) :=
 q.subsidiaryActiveDividendsMeeting1504+
 (if q.bankOrDepository then q.requiredBankDividendsRemaining else 0)+
 fromFinance q q.activeFinanceDividendsRemaining
def investments (q : Receipts) := q.royaltiesRentsAnnuitiesBeforeFinanceExclusion+q.interest+q.dividends
def salesInGross (q : Receipts) :=
 q.capitalExceptSecuritiesNet.toNat+(q.stockAndSecuritySales.map Int.toNat).sum
def validReceipts (q : Receipts) :=
 q.categoryAdjustmentsAndSourceConfirmed && q.directlyFromActiveFinanceRents≤q.royaltiesRentsAnnuitiesBeforeFinanceExclusion &&
 q.ordinaryInventoryCreditInterest+q.activeFinanceInterestNotOnInventory≤q.interest &&
 q.subsidiaryActiveDividendsMeeting1504+q.requiredBankDividendsRemaining+q.activeFinanceDividendsRemaining≤q.dividends
def countReceipts (q : Receipts) : Option Counted :=
 if validReceipts q then
 some ⟨q.grossFromOther+salesInGross q+investments q,
     investments q-fromFinance q q.directlyFromActiveFinanceRents-interestExcepted q-dividendExcepted q⟩
 else none
theorem exceptions_leave_gross (q : Receipts) (v : Counted) :
 countReceipts q=some v ↔
 validReceipts q ∧ v.gross=q.grossFromOther+q.capitalExceptSecuritiesNet.toNat+
   (q.stockAndSecuritySales.map Int.toNat).sum+investments q ∧
 v.investment+fromFinance q q.directlyFromActiveFinanceRents+interestExcepted q+dividendExcepted q=investments q ∧
 v.investment≤v.gross := by
 cases v
 unfold countReceipts
 split
 · rename_i h
   simp only [Option.some.injEq,Counted.mk.injEq,h,salesInGross,true_and]
   cases f:q.lendingFinance542c6 <;>cases b:q.bankOrDepository <;>
    simp [validReceipts,investments,fromFinance,dividendExcepted,interestExcepted,f,b] at * <;>omega
 · simp_all
def salesLedger (bank : Bool) : Receipts :=
 ⟨390000,-8000,[20000,-30000],130000,0,90000,35000,0,70000,18000,28000,0,false,bank,true⟩
structure OnTest where
 amounts : Counted
 wasS : Bool
 hasAccumulatedEP : Bool
 deriving Repr,ToJson,FromJson
def quarter (y : OnTest) := y.wasS && SmallFirm.grossExcess y.hasAccumulatedEP y.amounts.gross y.amounts.investment
structure Three where
 consecutiveFederal : List OnTest
 nextYearBegins : California.Date
 datesAndNoReliefConfirmed : Bool
 deriving Repr,FromJson,ToJson
def yearsConfirmed (q : Three) :=
 q.consecutiveFederal.length==3 && q.nextYearBegins.valid && q.datesAndNoReliefConfirmed &&
 q.consecutiveFederal.all (fun y=>y.amounts.investment≤y.amounts.gross)
def noFourth (q : Three) : Option Nat :=
 if yearsConfirmed q then some (if q.consecutiveFederal.all quarter then q.nextYearBegins.stamp else 0)
 else none
theorem same_termination (q : Three) (v : Nat) :
 noFourth q=some v ↔ yearsConfirmed q ∧
 ((v=q.nextYearBegins.stamp ∧ ∀ y∈q.consecutiveFederal,
    y.wasS ∧ y.hasAccumulatedEP ∧ 4*y.amounts.investment>y.amounts.gross) ∨
  (v=0 ∧ ∃ y∈q.consecutiveFederal, ¬y.wasS ∨ ¬y.hasAccumulatedEP ∨ 4*y.amounts.investment≤y.amounts.gross)) := by
 unfold noFourth
 split <;> simp_all
 split <;>simp_all [quarter,SmallFirm.grossExcess] <;>grind
def lastThree (passive : Nat) : Three :=
 let y:OnTest:=⟨⟨100000,26000⟩,true,true⟩
 ⟨[y,y,⟨⟨100000,passive⟩,true,true⟩],⟨2026,1,1⟩,true⟩
end TaxLaw.SubSLaw
