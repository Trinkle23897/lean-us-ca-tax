import TaxLaw.MobileTaxChoice
namespace TaxLaw.Norms
open Lean
open California
structure RentalValue where
  reportPeriodDate : Date
  laterOutsideState : Bool
  invoice : Bill
  deriving Repr,ToJson,FromJson
def amountRental (rate : Nat) (x : RentalValue) :=
  let b := rentBase rate x.invoice
  let basis := SalesAct.measure 0 (.onlyMTELease true b none)
  (basis.1,Sales.gross basis.1 0 rate)
theorem reporting_after_move (r : Nat) (x : RentalValue) :
    amountRental r {x with laterOutsideState := true} = amountRental r {x with laterOutsideState := false} := rfl

-- A lessor buying outside CA for taxable use here. Lease only.
-- No other state credit, interstate exemption, rate change,
-- prior use, cap reduction, surplus or deficiency, partial
-- exemption, advance sale for leaseback or outstanding claim.
structure Fleet where
  equipment : Leases.TransportEquipment
  firstUsed : Date
  situs : Sales.Location
  purchaseCents : Nat
  filing : FilingTime
  periods : List RentalValue
  useHereStableRateAndRentalOnlyPeriodsVerified : Bool
  deriving Repr,ToJson,FromJson
structure Comparison where
  statuteElection : Bool
  regulationElection : Bool
  purchaseChargeCents : Option Nat
  rentalChargesCents : List (Nat × Nat)
  useTaxToDateCents : Option Nat
  continuingDuty : Option Bool
  deriving Repr,ToJson,DecidableEq
def appliedChoice (p : FilingTime) (priceTax : Nat) (charges : List (Nat × Nat)) : Comparison :=
  match resolvedChoice p with
  | none => ⟨timing false p,timing true p,none,[],none,none⟩
  | some false => ⟨false,false,some priceTax,[],some priceTax,some false⟩
  | some true => ⟨true,true,some 0,charges,some (charges.map Prod.snd).sum,some true⟩
theorem exclusive_obligation (p : FilingTime) (t : Nat) (xs : List (Nat×Nat)) :
    let z := appliedChoice p t xs
    (z.useTaxToDateCents.isNone ↔ timing true p ≠ timing false p) ∧
    (z.continuingDuty = some true → z.purchaseChargeCents = some 0 ∧ z.rentalChargesCents = xs) ∧
    (z.continuingDuty = some false → z.rentalChargesCents = []) := by
  unfold appliedChoice resolvedChoice
  cases timing true p <;> cases timing false p <;> simp

def fleetTax (v : Fleet) : Except String Comparison := do
  let p := v.filing
  if !v.useHereStableRateAndRentalOnlyPeriodsVerified || !v.firstUsed.valid2025 ||
    !Leases.mobile v.equipment || !p.firstLeaseDeadline.valid || !p.entryDeadline.valid ||
    p.entryDeadline.stamp < v.firstUsed.stamp || p.filed.any (fun q => !q.valid) then
    throw "Establish taxable lease-only use, filing method and periods, and first California use of qualifying MTE"
  if (resolvedChoice p).isNone then return appliedChoice p 0 []
  let some rate := Sales.locationRate v.firstUsed v.situs | throw "Resolve first-use situs"
  let ps := v.periods.map fun q => q.reportPeriodDate.stamp
  if ps.isEmpty || ps.eraseDups != ps || v.periods.any (fun q =>
      q.reportPeriodDate.stamp < v.firstUsed.stamp ||
        Sales.locationRate q.reportPeriodDate v.situs != some rate) then
    throw "Review billing dates, duplicates and rate changes at first-use situs"
  return appliedChoice p (Sales.gross v.purchaseCents 0 rate) (v.periods.map (amountRental rate))

def leasedCargo (election : Bool) (early := false) : Fleet :=
  let day := Date.mk 2025 10 31
  ⟨.cargoContainer,⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",6500000,
   ⟨if early then ⟨2025,7,31⟩ else day,day,true,if election then some day else none⟩,
   [⟨⟨2025,9,30⟩,false,.lumpSum 329250⟩,⟨⟨2025,12,31⟩,true,.separate 100000 9750⟩],true⟩
end TaxLaw.Norms
