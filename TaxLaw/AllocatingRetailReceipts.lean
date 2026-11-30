import TaxLaw.TransportRevenues
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights
deriving instance Repr, ToJson, FromJson for TraderRights.Allocation

/-- Ordinary disbursements of the retail fund in a quarter starting
    FY2009 or later. Estimates are after refunds and any correcting
    transfers. Use half-cents internally to avoid a rounding policy. -/
def doubleAmounts (x : Allocation) : Allocation :=
 ⟨x.fiscalStartYear,2*x.fundAvailableLessRefunds,2*x.specialFuelExcessEstimate,
   2*x.post1989IncreasePlusUseAndDieselRevenues,2*x.localRevenue,2*x.safetyRevenue⟩

theorem exact_allocations (x : Allocation) (h : dedicated x≤x.fundAvailableLessRefunds) :
    let (mass,pub,localFunds,safety,general) := accounts (doubleAmounts x)
    mass+pub+localFunds+safety+general=2*x.fundAvailableLessRefunds := by
  have d : dedicated (doubleAmounts x) ≤ (doubleAmounts x).fundAvailableLessRefunds := by
    simp only [dedicated,doubleAmounts] at *
    omega
  exact balanced _ d

inductive AccountReceipt where
 | money (covered paidThrough6452point1 from6051point5or6201point5 : Bool) (gross refunds : Nat)
 | quarterly (estimates : Allocation)
 | diesel (reportDay saleDay : Date) (financeConcurs : Bool) (netEstimateAt475bp lessLocal2011 : Nat)
 | eventSale (x : TraderRights.Event)
 | venueBudget (act : Date) (totalAdjustedSales thisVenueSales appropriated : Nat)
 deriving Repr, ToJson, FromJson

inductive RetailAllocation where
 | outside | specialProcedure6452point1 | retailGross (cents : Nat) | fiscalRecoveryNet (cents : Nat)
 | halfCents (massTransit publicTransportation localRevenue safety general : Nat)
 | quarterlyTransferToPublicTransportation (cents : Nat)
 | event (x : TraderRights.Report)
 | venueFund (budgetNumeratorInCents budgetDenominator thisShareNumeratorInCents thisShareDenominator : Nat)
    (reportToController transferByController : Date)
 deriving Repr, ToJson, DecidableEq

def allocateReceipts (k : String) : ProcedureRule AccountReceipt RetailAllocation
 | .money covered special recovery gross refunds => do
   guard ((k=="7101" || k=="7101.3") && refunds≤gross)
   let regular := if special then RetailAllocation.specialProcedure6452point1 else .retailGross gross
   return ⟨covered && (k=="7101" || recovery),recovery,.outside,regular,.fiscalRecoveryNet (gross-refunds)⟩
 | .quarterly a => do
   guard (k=="7102" && a.fiscalStartYear≥2009 && dedicated a≤a.fundAvailableLessRefunds)
   let (mass,pta,loc,safe,gen) := accounts (doubleAmounts a)
   return .onlyWhen true .outside (.halfCents mass pta loc safe gen)
 | .diesel transfer sale concurs estimate local2011 => do
   guard (k=="7102.1" && transfer.valid && sale.valid && local2011≤estimate)
   let active := 20230401≤transfer.stamp && transfer.stamp<20240401 &&
       20221001≤sale.stamp && sale.stamp≤20230930 && concurs
   return .onlyWhen active .outside (.quarterlyTransferToPublicTransportation (estimate-local2011))
 | .eventSale e => do
   guard (k=="7103")
   let r ← (ticketDay e).toOption
   return .onlyWhen true .outside (.event r)
 | .venueBudget day total individual available => do
   guard (k=="7103" && day.valid && total>0 && individual≤total)
   return .onlyWhen (day.stamp≥20250101 && day.stamp<20301101) .outside
     (.venueFund total 20 (available*individual) total (California.Statute.plusDays 15 day)
       (California.Statute.plusDays 30 day))

theorem allocated_by_share (available a b : Nat) :
   available*a + available*b = available*(a+b) := (Nat.mul_add ..).symm

def transfers (year : Nat) := AccountReceipt.quarterly ⟨year,10000,303,240,606,2020⟩

theorem restored_split :
   resolve (allocateReceipts "7102") (transfers 2012)=some (.halfCents 606 480 1212 4040 13662) ∧
   resolve (allocateReceipts "7102") (transfers 2025)=some (.halfCents 303 783 1212 4040 13662) :=
   by decide +kernel

theorem venue_5_percent_is_budget_request (day : Date) (total share cash : Nat)
    (ok : day.valid) (size : 0<total) (portion : share≤total) (active : 20250101 ≤ day.stamp ∧ day.stamp < 20301101) :
    resolve (allocateReceipts "7103") (.venueBudget day total share cash)=some
     (.venueFund total 20 (cash*share) total (California.Statute.plusDays 15 day)
       (California.Statute.plusDays 30 day)) := by
  simp [resolve,allocateReceipts,guard,ok,size,portion,active.1,active.2,Resolution.onlyWhen,Resolution.result]

theorem select_receipts_fund (k : String) (x : AccountReceipt) (v : RetailAllocation) :
    resolve (allocateReceipts k) x=some v ↔ permits (allocateReceipts k) x v :=
  prescribed_effect (allocateReceipts k) x v
end TaxLaw.ReturnsAndCollectionLaw
