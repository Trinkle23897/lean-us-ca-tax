import TaxLaw.DisasterBill
import TaxLaw.Households
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
def fullValue : Article "CA:401" :=
  ⟨direct (fun generalValue : Bool × Nat => generalValue.1) (fun v => v.2)⟩
def basicLevy : Article "CA:93" :=
  ⟨onFacts (fun p : California.Property.RealProperty =>
    let line := CountyCharge.secured p
    (line.basicCents,line.debtCents))⟩
theorem equivalent_percent (taxable : Nat) : 4*(25*taxable) = 100*taxable := by omega
structure Remitted where
  paidToCollector : Date
  basicTaxCents : Nat
  debtTaxCents : Nat
  deductibleMaintenanceInterestCents : Nat
  nondeductibleChargesCents : Nat
  deriving Repr, ToJson, FromJson
def allowedComponents (r : Remitted) := r.basicTaxCents+r.debtTaxCents+r.deductibleMaintenanceInterestCents
def ordinaryPaid (r : Remitted) := allowedComponents r+r.nondeductibleChargesCents
def entries25 (xs : List Remitted) := xs.filter (fun r => r.paidToCollector.year == 2025)
def paidEligible (xs : List Remitted) := ((entries25 xs).map allowedComponents).sum
-- With every *other* eligible amount an integer number of dollars,
-- rounding this sum once also rounds the whole line once.
def paidDollars (xs : List Remitted) := (paidEligible xs+50)/100
def addProperty (xs : List Remitted) (l : SALT.Ledger) : SALT.Ledger :=
  { l with domesticRealOther := l.domesticRealOther + paidDollars xs }
theorem omit_later (xs : List Remitted) (r : Remitted) (s : SALT.Ledger)
    (h : r.paidToCollector.year ≠ 2025) : addProperty (r::xs) s = addProperty xs s := by
  simp [addProperty,paidDollars,paidEligible,entries25,h]
theorem two_bases (xs : List Remitted) (l : SALT.Ledger) :
    let c := paidDollars xs
    (SALT.split (addProperty xs l)).federalBeforeCap = (SALT.split l).federalBeforeCap+c ∧
    (SALT.split (addProperty xs l)).stateBeforeLimit = (SALT.split l).stateBeforeLimit+c := by
  simp only [SALT.split,SALT.estimates,addProperty]; omega
structure HomePayments where
  residence : Realty.Lien
  owner : Personal.Input
  uniqueOutlaysOnThisBill : List Remitted
  stillHeldByLenderAtYearEndCents : Nat
  personalCashNoTransferOrRefundQualifyingAllocationsAndNoOverlap : Bool
  deriving Repr, ToJson, FromJson
structure PaidHome where
  bill : California.Property.Bill
  totalToCollectorIn2025Cents : Nat
  propertyEligibleDollars : Nat
  excludedEscrowCents : Nat
  owner : Personal.Output
  deriving Repr, ToJson
def matchedPayments (xs : List Remitted) (b : California.Property.Bill) :=
  (xs.map Remitted.basicTaxCents).sum ≤ b.basicCents &&
  (xs.map Remitted.debtTaxCents).sum ≤ b.debtCents &&
  (xs.map (fun a => a.deductibleMaintenanceInterestCents+a.nondeductibleChargesCents)).sum ≤ b.directCents
def paidAgainst (p : HomePayments) (b : California.Property.Bill) : Except String PaidHome := do
  let xs := p.uniqueOutlaysOnThisBill
  let some li := p.owner.localTaxes? | throw "Supply the SALT payment ledger. Its other-property total excludes this bill."
  if !p.personalCashNoTransferOrRefundQualifyingAllocationsAndNoOverlap ||
      !xs.all (fun p => p.paidToCollector.valid && p.paidToCollector.stamp ≥ 20250701) ||
      !matchedPayments xs b then
    throw "Check personally assessed 2025–26 bill, actual payment, itemization, eligibility and units."
  let result ← Personal.calculate {p.owner with localTaxes? := some (addProperty xs li)}
  return ⟨b,((entries25 xs).map ordinaryPaid).sum,paidDollars xs,p.stillHeldByLenderAtYearEndCents,result⟩
def paidHome (p : HomePayments) : Except String PaidHome := do
  paidAgainst p (← Realty.annual p.residence)
-- The first half was paid in December. Funds for the second half either
-- reached the county before New Year or stayed in escrow until January.
def paidTwice (delayed : Bool) (otherStateWHT : Nat) : HomePayments :=
  let h : Realty.Lien := ⟨.newlyEstablished 2007000,2100000,
    .ordinary true .principal .carried,1000,80000⟩
  let item : Remitted := ⟨⟨2025,12,1⟩,1000000,100000,0,40000⟩
  let rest := {item with paidToCollector := if delayed then ⟨2026,1,2⟩ else ⟨2025,12,31⟩}
  let taxes := SALT.Ledger.mk true otherStateWHT [] 0 0 none .income 0 0 none 0
  ⟨h,{Cases.baseline with localTaxes? := some taxes},[item,rest],
    if delayed then 1140000 else 0,true⟩
end TaxLaw.Parcel
