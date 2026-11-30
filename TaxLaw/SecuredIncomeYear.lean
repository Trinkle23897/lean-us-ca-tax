import TaxLaw.SecuredPenalties
import TaxLaw.AnnualHomeTax

namespace TaxLaw.RealtyCollectionsLaw
open Lean California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- One real valuation and two cleared payments. Receipt for delinquency
    and the tax payment for cash-basis income tax may have different dates.
    Obtain both, particularly for escrow, mail and returned payments. -/
structure ClearedInstallment where
  noticeSent : Date
  remittance : BillPayment.Remit
  taxPaidForIncomeReturn : Date
  closingMinute : Nat
  holidays : List Date
  collectorFailedCorrectAddressAndCausedDefault : Bool
  timelyAcquisitionAndCountyApprovalOfRelief : Bool
  deriving Repr,ToJson,FromJson

structure SecuredOwner where
  owner : Personal.Input
  lien : Realty.Lien
  first : ClearedInstallment
  second : ClearedInstallment
  election : CountyElection
  oddCentOnSecond : Bool
  delinquencyNoticeActualAndAuthorizedCost : Nat
  fullCashPaymentsOneDomesticHomeWithoutOtherReliefOrDiscount : Bool
  deriving Repr,ToJson,FromJson

def levyPayment (q : SecuredOwner) (second : Bool) (tax : Nat) : Option BillPayment.Penalty := do
  let m := if second then q.second else q.first
  guard (m.remittance.clearance == .complete && m.taxPaidForIncomeReturn.valid &&
    20251101 ≤ m.taxPaidForIncomeReturn.stamp && m.taxPaidForIncomeReturn.stamp ≤ 20260630)
  let entry := BillPayment.SecuredBill.mk tax 0 q.oddCentOnSecond (splitPersonal q.election)
    second second m.noticeSent m.remittance m.holidays m.closingMinute
    q.delinquencyNoticeActualAndAuthorizedCost m.collectorFailedCorrectAddressAndCausedDefault
    m.timelyAcquisitionAndCountyApprovalOfRelief true
  (BillPayment.installment entry).toOption

def allocatedReceipts (q : SecuredOwner) (basic allTax : Nat) : List Parcel.Remitted :=
  let (b₁,b₂) := Property.installments basic 0 q.oddCentOnSecond false
  let (t₁,t₂) := Property.installments allTax 0 q.oddCentOnSecond false
  [⟨q.first.taxPaidForIncomeReturn,b₁,t₁-b₁,0,0⟩,⟨q.second.taxPaidForIncomeReturn,b₂,t₂-b₂,0,0⟩]

theorem secured_salt_bound (q : SecuredOwner) (basic debt : Nat) :
    Parcel.paidEligible (allocatedReceipts q basic (basic+debt)) ≤ basic+debt := by
  simp only [Parcel.paidEligible,Parcel.entries25,allocatedReceipts,Property.installments]
  cases q.oddCentOnSecond <;>
    by_cases first : q.first.taxPaidForIncomeReturn.year = 2025 <;>
    by_cases second : q.second.taxPaidForIncomeReturn.year = 2025 <;>
    simp [first,second,Parcel.allowedComponents] <;> omega

theorem omit_collection_costs (q : SecuredOwner) (basic total cost : Nat) :
    allocatedReceipts {q with delinquencyNoticeActualAndAuthorizedCost := cost} basic total =
      allocatedReceipts q basic total := rfl

structure SecuredOwnerBill where
  levyCents : Nat
  first : BillPayment.Penalty
  second : BillPayment.Penalty
  cashIncludingChargesCents : Nat
  propertyPaidFor2025 : Nat
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr,ToJson,DecidableEq

def securedForIncomeTax (q : SecuredOwner) : Option SecuredOwnerBill := do
  guard (q.fullCashPaymentsOneDomesticHomeWithoutOtherReliefOrDiscount && q.lien.directChargesCents == 0)
  let bill ← (Realty.annual q.lien).toOption
  let first ← levyPayment q false bill.totalCents
  let second ← levyPayment q true bill.totalCents
  let paidFirst ← first.creditedOn
  let paidSecond ← second.creditedOn
  guard (20251101 ≤ paidFirst.stamp && paidFirst.stamp ≤ paidSecond.stamp &&
    q.first.taxPaidForIncomeReturn.stamp ≤ q.second.taxPaidForIncomeReturn.stamp &&
    q.first.remittance.actualReceiptOrAcceptance.value ≤ q.second.remittance.actualReceiptOrAcceptance.value)
  let receipts := allocatedReceipts q bill.basicCents bill.totalCents
  let income ← (Parcel.paidAgainst ⟨q.lien,q.owner,receipts,0,true⟩ bill).toOption
  let cash := bill.totalCents+first.chargeCents+second.chargeCents+second.recordCostBeforeSeparateReliefCents
  return ⟨bill.totalCents,first,second,cash,income.propertyEligibleDollars,
    income.owner.federal.line.netTax,income.owner.california.netTax,income.owner.netTax⟩

def securedOwnerRule (key : String) (x : SecuredOwner) : Option (Resolution SecuredOwnerBill) :=
  let regime := if splitPersonal x.election then ["2701","2702","2704","2705","2705.5","2706"]
    else ["2605","2606","2617","2618","2619","2621"]
  if (["2512","2610.5","2700","US:164","17220"] ++ regime).contains key then
    (securedForIncomeTax x).map fun r => .onlyWhen true r r
  else none

theorem securedOwner_cases (k : String) (x : SecuredOwner) (r : SecuredOwnerBill) :
    resolve (securedOwnerRule k) x = some r ↔ permits (securedOwnerRule k) x r :=
  prescribed_effect _ _ _

def clearedAt (d sent : Date) : ClearedInstallment :=
  ⟨sent,⟨.counter,⟨d,860⟩,none,none,none,.complete,false,true,d.year⟩,d,1020,[],false,false⟩

def twoInstallments (second : Date) : SecuredOwner :=
  let old := Parcel.paidTwice false 29000
  ⟨old.owner,{old.residence with directChargesCents := 0},
   clearedAt ⟨2025,12,1⟩ ⟨2025,10,22⟩,
   clearedAt second ⟨2025,10,22⟩,
   ⟨true,false,true,false⟩,false,6400,true⟩

def correctedInstallment (day : Nat) : SecuredOwner :=
  let x := twoInstallments ⟨2026,4,day⟩
  {x with second := {x.second with noticeSent := ⟨2026,3,14⟩}}

def securedCosts (x : SecuredOwner) :=
  (securedForIncomeTax x).map fun y =>
    (y.propertyPaidFor2025,y.second.chargeCents,y.cashIncludingChargesCents,y.federalTax,y.stateTax)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem december_or_january :
    securedCosts (twoInstallments ⟨2025,12,31⟩) = some (22000,0,2200000,8120,3540) ∧
    securedCosts (twoInstallments ⟨2026,1,2⟩) = some (11000,0,2200000,8120,4563) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem corrected_bill_and_both_income_returns :
    securedCosts (correctedInstallment 13) = some (11000,0,2205500,8120,4563) ∧
    securedCosts (correctedInstallment 14) = some (11000,110000,2315500,8120,4563) := by decide +kernel
end TaxLaw.RealtyCollectionsLaw
