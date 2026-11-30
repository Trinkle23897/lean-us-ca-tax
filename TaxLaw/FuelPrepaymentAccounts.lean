import TaxLaw.PrepaidCredit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, FromJson, ToJson for Dealer, FuelSale, Unpaid, RefundSource

/-- One reportable wholesale lot in one period. Board payment and
    satisfactory downstream proof refer to this lot only. -/
structure Lot where
  sales : FuelSale
  prepaidByWholesalerCents : Nat
  boardPaymentCents : Nat
  provedRetailTaxPaid : Bool
  consumingSupplierOrWholesalerPaidUse : Bool
  deriving Repr, ToJson, FromJson

def collectedAmount (lot : Lot) := prepaid lot.sales
def netRequired (lot : Lot) :=
  if wholesale lot.sales.person then collectedAmount lot-lot.prepaidByWholesalerCents
  else collectedAmount lot
def endsDebt (lot : Lot) :=
  lot.provedRetailTaxPaid ||
    activeSupplier lot.sales.person && lot.consumingSupplierOrWholesalerPaidUse

inductive FuelFacts where
  | tank (lot : Lot)
  | retailCredit (sale : DieselSale)
  | information (person : Dealer) (listNecessary failureToComply : Bool)
  | filing (person : Dealer) (during : Date) (requiredCents : Nat)
  | unpaid (late : Unpaid)
  | recovery (paid : Nat) (cause : RefundSource) (creditApproved : Bool)
  | farm (certificate : FarmCertificate) (retainedLocalOrOtherTax additionalOnOutsideExemption : Nat)
       (knowinglyEvades : Bool) (gainOrEvasionCertificates : Nat)
  deriving Repr, ToJson, FromJson

inductive FuelEntry where
  | inapplicable
  | dealer (wholesale activeSupply sold : Bool)
  | invoice (collectAndStateSeparately : Bool) (coveredAmount debtCents : Nat)
  | retailCredit (balance : FuelBalance)
  | information (mayOrderBuyerList mayOrderSupplement misdemeanor7153 : Bool)
  | fileAndPay (nominal : Date) (cents : Nat)
  | penaltyAndInterest (cents interest : Nat)
  | remedy (refund credit firstSubsequentReturnCents : Nat)
  | certificate (volumeFree taxDueWithSale : Nat) (misdemeanor7153 : Bool) (fineDollars : Nat)
  deriving Repr, ToJson, DecidableEq

def fuelDealer (p : Dealer) := p.supplyingUnderPart2or31 || wholesale p

def balanceAtSource (x : Lot) (satisfied : Bool) :=
  FuelEntry.invoice (sold x.sales) (collectedAmount x)
    (if satisfied then 0 else netRequired x-x.boardPaymentCents)

def salesPrepaid (k : String) : ProcedureRule FuelFacts FuelEntry
  | .tank x => do
    let q := x.sales
    guard (q.onDay.valid2025 && farmFree q.farm ≤ q.milliGallons)
    if k="6480" then
      return .onlyWhen true .inapplicable (.dealer (wholesale q.person) (activeSupplier q.person) (sold q))
    guard (k=="6480.1")
    return ⟨mustPay q,endsDebt x,.inapplicable,balanceAtSource x false,balanceAtSource x true⟩
  | .retailCredit x => do
    guard (k=="6480.1")
    let r ← (retailOffset x).toOption
    return .onlyWhen true .inapplicable (.retailCredit r)
  | .information d need failed => do
    guard (k=="6480.2")
    return .onlyWhen (fuelDealer d) .inapplicable (.information need true failed)
  | .filing d day n => do
    guard (k=="6480.3" && day.valid)
    return .onlyWhen (fuelDealer d) .inapplicable (.fileAndPay (monthEndAfter day 1) n)
  | .unpaid q => do
    guard (k=="6480.4")
    let amount := q.supplierOrWholesalerDueLate
    let interest := Insurers.simpleCents amount false q.adjustedBP
    return ⟨amount>0,q.knowingOrIntentional,.inapplicable,
        .penaltyAndInterest (nearest amount 10) interest,.penaltyAndInterest (nearest amount 25) interest⟩
  | .recovery n src byCredit => do
    guard (k=="6480.6")
    let (allowed,owed) := fuelRefund n src
    return ⟨allowed>0 || owed>0,byCredit,.inapplicable,.remedy allowed 0 owed,.remedy 0 allowed owed⟩
  | .farm cert retained extraTax misuse count => do
    guard (k=="6480.9" && (!misuse || count>0))
    let liable := FuelEntry.certificate 0 (retained+extraTax) misuse (1000*count)
    return ⟨eligible cert,misuse,liable,
       .certificate cert.coveredMilliGallons (retained+extraTax) false (1000*count),liable⟩

def julyDealer : Dealer := ⟨.diesel,false,false,false,false,false,true⟩
def julyLot : Lot :=
  ⟨⟨⟨2025,7,1⟩,julyDealer,1000000,false,false,none⟩,30000,2500,false,false⟩

theorem wholesale_account :
  resolve (salesPrepaid "6480.1") (.tank julyLot)=some (.invoice true 38500 6000) ∧
  resolve (salesPrepaid "6480.1") (.tank {julyLot with provedRetailTaxPaid:=true})=
       some (.invoice true 38500 0) ∧
  resolve (salesPrepaid "6480.6")
     (.recovery 10000 (.worthlessChargedOffForIncomeOrNonfilerGAAP 100000 30000 20000) true)=
       some (.remedy 0 7000 2000) := by decide +kernel

theorem prepaid_fuel (k : String) (x : FuelFacts) (v : FuelEntry) :
    resolve (salesPrepaid k) x=some v ↔ permits (salesPrepaid k) x v :=
  prescribed_effect (salesPrepaid k) x v
end TaxLaw.ReturnsAndCollectionLaw
