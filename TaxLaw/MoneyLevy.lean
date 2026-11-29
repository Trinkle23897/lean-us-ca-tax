import TaxLaw.BuyerTrust
import TaxLaw.Options
namespace TaxLaw.Withheld
open SourceReading Lean California

structure Deposit where
  electronic : Bool
  statementServiceAndAddressValid : Bool
  institutionWithinSection461 : Bool
  ftbBeliefPossession : Bool
  verifiableAmount : Nat
  mailedToHoldingBranchOrPrincipalOffice : Bool
  noticeAmount : Nat
  attachableAtReceipt : Nat
  remitted : Nat
  businessDaysFromReceipt : Nat

def attachedDeposit (x : Deposit) := min x.noticeAmount x.attachableAtReceipt
def identifiedDeposit (x : Deposit) :=
  if x.electronic || x.mailedToHoldingBranchOrPrincipalOffice then
    min (attachedDeposit x) x.verifiableAmount else attachedDeposit x
def depositFacts (v : Deposit) :=
  (attachedDeposit v,v.businessDaysFromReceipt ≥ 10 |> decide,
   identifiedDeposit v-v.remitted)
def electronicDeposit : Article "CA:18670.5" :=
  ⟨direct (fun x => x.electronic && x.institutionWithinSection461 && x.ftbBeliefPossession &&
     x.statementServiceAndAddressValid) depositFacts⟩
theorem electronic_exposure (v : Deposit) (h : v.electronic) :
    (depositFacts v).2.2 ≤ v.verifiableAmount := by
  simp only [depositFacts,identifiedDeposit,h,Bool.true_or,↓reduceIte]; omega

-- Two distinct clocks: from issuance for sale, from service for
-- selection. Normal reasonable fees reduce the amount remitted.
structure SecurityOrder where
  validOrderToHolderOrAuthorizedManager : Bool
  issued : Nat
  served : Nat
  instructed : Option Nat
  sold : Nat
  remittedDay : Nat
  taxDue : Nat
  assetValue : Nat
  saleProceeds : Nat
  allowedFees : Nat
  deriving Repr, ToJson, FromJson
structure LiquidationRule where
  canChoose : Bool
  lastChoiceDay : Option Nat
  newestFirst : Bool
  lastSaleDay : Nat
  lastRemitDay : Nat
  lateSale : Bool
  lateTransfer : Bool
  proceedsDue : Nat
  deriving Repr, ToJson, DecidableEq
def sellOrder (v : SecurityOrder) : LiquidationRule :=
  let excess := decide (v.taxDue < v.assetValue)
  let choice := excess && v.instructed.any (fun d => v.served ≤ d && d ≤ v.served+60)
  ⟨choice,if excess then some (v.served+60) else none,excess && !choice,
   v.issued+90,v.sold+5,v.sold > v.issued+90,v.remittedDay > v.sold+5,v.saleProceeds-v.allowedFees⟩
-- §18670(b) clocks for notices to an information-return address.
structure AddressNotice where
  mailedDay : Nat
  addressRequestSent : Nat
  addressRequestReceived : Nat
  noDesignationOrReply : Bool
  newAddressNotified : Option Nat
def addressTiming (q : AddressNotice) :=
  (decide (q.mailedDay ≥ q.addressRequestSent+45),
   q.noDesignationOrReply && q.mailedDay > q.addressRequestReceived+30,
   q.newAddressNotified.any (fun d => d+30 ≤ q.mailedDay))
inductive LevyKind where
  | address (q : AddressNotice)
  | deposit (d : Deposit)
  | asset (q : SecurityOrder)
def levyValid : LevyKind → Bool
  | .address q => q.addressRequestSent ≤ q.addressRequestReceived
  | .deposit d => !d.electronic && d.institutionWithinSection461 && d.statementServiceAndAddressValid
  | .asset v => v.validOrderToHolderOrAuthorizedManager

def bankOrSecurity : Article "CA:18670" :=
  ⟨direct levyValid (fun x => match x with
     | .address q => Sum.inl (addressTiming q)
     | .deposit d => Sum.inr (Sum.inl (depositFacts d))
     | .asset q => Sum.inr (Sum.inr (sellOrder q)))⟩
def levied (v : SecurityOrder) : Except String LiquidationRule :=
  if !v.validOrderToHolderOrAuthorizedManager || v.issued > v.served ||
    v.sold < v.served || v.remittedDay < v.sold || v.allowedFees > v.saleProceeds ||
    v.instructed.any (fun d => d < v.served || d > v.sold) ||
    (v.taxDue < v.assetValue && !v.instructed.isSome && v.sold ≤ v.served+60) then
      .error "Verify commercially reasonable liquidation, attachable financial assets, notice validity, unadjusted deadlines, choice opportunity and normal fees."
  else .ok (sellOrder v)

def instruction (afterService : Nat) : SecurityOrder :=
  ⟨true,10,14,some (14+afterService),100,105,9800,27000,10000,200⟩
theorem after_service (x : SecurityOrder) (i : Nat)
    (v : x.instructed = some i) (excess : x.taxDue < x.assetValue) (late : i > x.served+60) :
    (sellOrder x).newestFirst = true := by simp [sellOrder,v,excess,show ¬i ≤ x.served+60 by omega]
end TaxLaw.Withheld
