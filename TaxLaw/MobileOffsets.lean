import TaxLaw.TelephoneFunds
import TaxLaw.QuarterReceipts
namespace TaxLaw.Telephone
open SourceReading Procedure Merchants Lean
def offsetFifths (refund receipts : Nat) := 5*refund - max 250000 receipts
theorem floor_is_both (r q : Nat) :
 0<offsetFifths r q ↔ 50000<r ∧ q<5*r := by unfold offsetFifths; omega
def noCommission_42103 : Article "CA:42103" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (thirdPartyContract,contingent) := q
    thirdPartyContract && contingent)⟩
def return_42103_1 : Article "CA:42103.1" :=
  ⟨onFacts (fun q : Bool × Date × Nat × Nat =>
    let (toDepartment,quarter,grossCharges,lawfullyRetained) := q
    if toDepartment then some (HistoricalLevies.monthFollowingEnd quarter,grossCharges-lawfullyRetained) else none)⟩
def register_42103_2 : Article "CA:42103.2" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (seller,exempt42101_7) := q
    seller && !exempt42101_7)⟩
def liquidity_42104 : Article "CA:42104" :=
  ⟨onFacts (fun q : Nat × Bool × Date × Bool =>
    let (fyStart,directorApproves,subsequentBudgetDate,neededNow) := q
    if fyStart==2015 && directorApproves then some (neededNow,months subsequentBudgetDate 6) else none)⟩
def locality_42105 : Article "CA:42105" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (ordinanceCovered,validityOrInterpretationWithinPower,qualifyingConsumerRefundOrReallocation) := q
    ordinanceCovered && (validityOrInterpretationWithinPower || qualifyingConsumerRefundOrReallocation))⟩
def offset_42106 : Article "CA:42106" :=
  ⟨onFacts (fun q : Nat × Nat × Date × Date × Bool × Nat =>
    let (refundDollars,quarterlyCharges,deducted,requested,obstructsRefundOrOtherLocalities,quarters) := q
    if requested.stamp≤(months deducted 3).stamp && !obstructsRefundOrOtherLocalities && quarters≥2 && quarters≤8 then some (offsetFifths refundDollars quarterlyCharges,5*quarters) else none)⟩
def prorate_42107 : Article "CA:42107" :=
  ⟨onFacts (fun q : Nat × List Nat =>
    let (amount,weights) := q
    Utilities.apportion amount weights)⟩
def annual_42109 : Article "CA:42109" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (totalCost,recovered) := q
    (recovered,totalCost-recovered))⟩
def confidential_42110 : Article "CA:42110" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (departmentBelievesUnlawfulDisclosureOrUse,protectiveAndReasonable) := q
    departmentBelievesUnlawfulDisclosureOrUse && protectiveAndReasonable)⟩
def sunset_42111 : Article "CA:42111" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (date,effectiveLaterStatutoryExtension) := q
    date.stamp≥20310101 && !effectiveLaterStatutoryExtension)⟩
end TaxLaw.Telephone
