import TaxLaw.TaxedFuelUses

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

def fitsQuarter (x : FuelReimbursement) :=
  match x.fuelUse with
  | .gasFarm _ | .farm4041 _ | .gasOffroad (.machinery _) | .exemptDieselOrKerosene true => false
  | _ => true

def fitsVendorWeek (x : FuelReimbursement) : Bool :=
  match x.fuelUse with
  | .aircraftKerosene _ | .governmentDieselOrKerosene | .blockedPumpKerosene | .extremeColdHeatingMix =>
    x.claimant == .registeredVendor
  | _ => false

def accruesLateInterest (x : FuelReimbursement) : Bool :=
  match x.fuelUse with
  | .busOther4041or4081 _ | .aircraftKerosene .businessNoncommercial4081 =>
    x.claimant == .registeredVendor
  | .governmentDieselOrKerosene | .blockedPumpKerosene | .extremeColdHeatingMix =>
    x.claimant != .statutoryUser
  | _ => false

inductive FuelClaimant where
  | government | exemptWithoutIncomeReturn | incomeTaxpayer
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RefundWindow where
  | regularQuarter (lastQuarter : Nat)
  | vendorPeriod (start endDate : Date)
  deriving Repr, ToJson, FromJson

structure FuelBatch where
  window : RefundWindow
  facts : List FuelReimbursement
  filed : Date
  electronic : Bool
  elapsedToPaymentOrReviewDays : Nat
  filedClaimAndTimingVerified : Bool
  deriving Repr, ToJson, FromJson

def endingFuelQuarter (n : Nat) : Date :=
  match n with
  | 1 => ⟨2025,3,31⟩
  | 2 => ⟨2025,6,30⟩
  | 3 => ⟨2025,9,30⟩
  | 4 => ⟨2025,12,31⟩
  | 5 => ⟨2026,3,31⟩
  | _ => ⟨0,0,0⟩

def aggregateFuel (items : List FuelReimbursement) := (items.map refundMills).sum
def batchThreshold (b : FuelBatch) : Nat :=
  match b.window with
  | .regularQuarter _ => 750000
  | .vendorPeriod .. => if b.facts.all (·.kerosene) then 100000 else 200000
def paymentDeadline (w : RefundWindow) : Date :=
  match w with
  | .regularQuarter n => endingFuelQuarter (n+1)
  | .vendorPeriod d _ => endingFuelQuarter (quarterOfDate d+1)
def batchEnd (w : RefundWindow) :=
  match w with
  | .regularQuarter n => endingFuelQuarter n
  | .vendorPeriod _ d => d

def batchKnown (b : FuelBatch) :=
  b.filedClaimAndTimingVerified && b.filed.valid && !b.facts.isEmpty &&
    (match b.window with
     | .regularQuarter n => 1 ≤ n && n ≤ 4 &&
        b.facts.all (fun x => fitsQuarter x && quarterOfDate x.useOrSaleDate ≤ n)
     | .vendorPeriod start last =>
       start.valid2025 && last.valid2025 && start.stamp ≤ last.stamp &&
       b.facts.all (fun x => fitsVendorWeek x && start.stamp ≤ x.useOrSaleDate.stamp && x.useOrSaleDate.stamp ≤ last.stamp) &&
       (b.facts.map FuelReimbursement.kerosene).eraseDups.length == 1)

def batchPayable (b : FuelBatch) :=
  let periodOK := match b.window with
    | .regularQuarter _ => decide ((batchEnd b.window).stamp < b.filed.stamp)
    | .vendorPeriod start last => decide ((California.Statute.plusDays 6 start).stamp ≤ last.stamp)
  batchKnown b && periodOK && batchThreshold b ≤ aggregateFuel b.facts &&
    (batchEnd b.window).stamp ≤ b.filed.stamp && b.filed.stamp ≤ (paymentDeadline b.window).stamp

def interestFromFiling (b : FuelBatch) :=
  batchPayable b && b.facts.any accruesLateInterest &&
    b.elapsedToPaymentOrReviewDays > (if b.electronic then 20 else 45)

structure FuelUseYear where
  person : FuelClaimant
  unmatchedAnnual : List FuelReimbursement
  submitted : List FuelBatch
  directAnnualClaimFor6421c : Bool
  /-- Calendar-year claimant. Invoice portions are disjoint, at
      most one annual claim of each class, remaining claims timely,
      deadlines take account of holidays and special relief. -/
  annualEntitlementAndNoDuplicatedQuarters : Bool
  deriving Repr, ToJson, FromJson

def fuelLines (x : FuelUseYear) :=
  x.unmatchedAnnual ++ x.submitted.flatMap (·.facts)

def is4221Sale : FuelUseClass → Bool
  | .gasSale4221 _ => true
  | _ => false

def directFuelLine (x : FuelUseYear) (f : FuelReimbursement) :=
  x.person != .incomeTaxpayer || (x.directAnnualClaimFor6421c && is4221Sale f.fuelUse) ||
    x.submitted.any (fun b => batchPayable b && b.facts.any (fun k => k.invoiceIndex == f.invoiceIndex))

def closedQuarters (b : FuelBatch) : List Nat :=
  match b.window with
  | .regularQuarter n => (n :: b.facts.map (fun f => quarterOfDate f.useOrSaleDate)).eraseDups
  | .vendorPeriod .. => []

def annualFuelKnown (x : FuelUseYear) :=
  let lines := fuelLines x
  let closed := x.submitted.flatMap closedQuarters
  x.annualEntitlementAndNoDuplicatedQuarters && lines.all refundKnown &&
    (lines.map FuelReimbursement.invoiceIndex).eraseDups.length == lines.length &&
    closed.eraseDups.length == closed.length && x.submitted.all batchKnown

def claimsBySection (x : FuelUseYear) (code : Nat) (directOnly : Bool) :=
  aggregateFuel ((fuelLines x).filter (fun f => recoveryProvision f.fuelUse == code &&
    (!directOnly || directFuelLine x f)))

/-- Compute in mills through the §34 coordination. Round only at
    the point of posting to the taxpayer's income-tax return. -/
structure FuelAnnualReceipt where
  for6420 : Nat
  for6421 : Nat
  for6427 : Nat
  directMills : Nat
  credit34Mills : Nat
  credit34Dollars : Nat
  deriving Repr, DecidableEq, ToJson

def fuelDistribution (f : FuelRefundClaims) (farmDirect : Nat) : FuelAnnualReceipt :=
  let remainder := credit34 f - farmDirect
  ⟨f.farm,f.otherGas,f.otherFuel,f.paidDirectly6421+f.paidDirectly6427+farmDirect,
    remainder,DRD.ratio 1 1000 remainder⟩

def fuelYearAmounts (x : FuelUseYear) : Option FuelAnnualReceipt := do
  guard (annualFuelKnown x)
  let value := claimsBySection x
  let f : FuelRefundClaims := ⟨value 6420 false,value 6421 false,value 6427 false,
    value 6421 true,value 6427 true,true⟩
  let farmDirect := value 6420 true
  guard (fuelRefundKnown f && farmDirect ≤ f.farm)
  return fuelDistribution f farmDirect

theorem refund_in_one_channel (f : FuelRefundClaims) (d : Nat)
    (ok : fuelRefundKnown f) (farm : d ≤ f.farm) :
    let v := fuelDistribution f d
    v.credit34Mills + v.directMills = v.for6420+v.for6421+v.for6427 := by
  simp only [fuelDistribution,credit34,fuelRefundFacts,Marketplace.counted]
  simp only [fuelRefundKnown,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega

def ordinaryGasYear (enough : Bool) : FuelUseYear :=
  let x := SpecialExcise.atThreshold enough true
  let farm := ordinaryFill (.gasFarm (cropCare 5100)) 1 x.taxableFarmBusinessGas 184
  let trade := ordinaryFill (.gasOffroad (.ordinary true false false)) 2 x.otherEligibleGas 184
  let diesel := ordinaryFill (.exemptDieselOrKerosene false) 3 x.eligibleNontaxableDiesel 244
  ⟨.incomeTaxpayer,[farm],[⟨.regularQuarter 1,[trade,diesel],⟨2025,6,30⟩,false,30,true⟩],false,true⟩

theorem two_fuel_quarter_matches_legacy (enough : Bool) :
    let old := SpecialExcise.claims (SpecialExcise.atThreshold enough true)
    (fuelYearAmounts (ordinaryGasYear enough)).map (fun r => (r.credit34Mills,r.directMills)) =
      some (old.remainingIncomeCreditMills,old.quarterlyPayableMills) := by
  cases enough <;> decide +kernel

def busReturn : FuelUseYear :=
  let k := ordinaryFill (.busOther4041or4081 (busCarriage 20)) 1 300 244
  ⟨.incomeTaxpayer,[k],[],false,true⟩

end TaxLaw.BusinessCreditsLaw
