import TaxLaw.CompanyChecks
import TaxLaw.GrossOrPurchase
import TaxLaw.BaseYear
import California.Sales

/-! 2025 checks of the amounts returned by the corporate, retail and annual
    assessment calculators. Each namespace specifies its own fact pattern. -/

namespace TaxLaw.FranchiseYear
open Corp Cases California.Enterprise

/-- Form 100, line 23, in whole dollars before credits. RTC §§23151, 23153. -/
theorem rounded_floor (x : Corporation) (f : x.financial = false) (s : x.status = .franchise) :
    (corporate x).regular = 800 ↔ (corporate x).taxable ≤ 9055 := by
  simp only [corporate, cRate, minimum, f, s, Bool.false_eq_true, ↓reduceIte,
    California.portion, California.nearest]
  omega

/-- The first-year exemption and the amount deductible federally are separate
    determinations. The tuple gives state tax, federal income before losses,
    federal net tax and the two taxes combined. -/
def lines (first : Bool) (profit : Int) (deduction : StateDeduction) :=
  let activities := {regularCA with firstTaxableYearAfterSOS := first}
  let group := if first then {regularUS.group with start := 2025, history := []} else regularUS.group
  let firm := {company with
    operatingProfit := profit, stateDeduction := deduction,
    us := {regularUS with group}, state := {company.state with activities}}
  (Corp.calculate firm).toOption.map fun bill =>
    (bill.california.tax, bill.federal.beforeLoss, bill.federal.netTax, bill.netTax)

/-- For the $20,000 cases assume a continuing company and both years' taxes
    paid in their respective years. Rev. Rul. 2003-90 defers accrual of the
    income-measured franchise tax. The prior-year tax in this example is $884. -/
theorem returns :
    lines true 700 .currentLiabilityDeductible = some (62,638,134,196) ∧
    lines false 700 .currentLiabilityDeductible = some (800,-100,0,800) ∧
    lines false 20000 (.paidOrAccrued 884) = some (1768,19116,4014,5782) ∧
    lines false 20000 .currentLiabilityDeductible = some (1768,18232,3829,5597) :=
  by decide +kernel
end TaxLaw.FranchiseYear

namespace TaxLaw.Freight
open GoodsLaw

/-- RTC §§6011(c)(7), 6012(c)(7), Regulation 1628(b). An ordinary direct
    shipment by the retailer, freight separately stated. All amounts are cents.
    Passage of title is established from the contract and delivery facts. -/
def truck (sale titleBeforeTrip : Bool) (goods freight reasonable : Nat) : Option Nat :=
  let p : Retail.Price := {
    money := goods, freight, reasonableChargeOrCarrierCost := reasonable,
    afterSale := titleBeforeTrip, separatelyStatedDirectShipment := true,
    retailerTransportOrDeliveredPrice := true }
  let invoice : Invoice := ⟨p, none, false, [], ⟨0,false,false,0,false⟩, 0, false,
    ⟨0,false,false,false,false,false⟩, none, 0, true⟩
  (basis sale invoice).map (fun r => if sale then r.receiptsCents else r.salesPriceCents)

theorem truck_basis (sale early : Bool) (goods charge cap : Nat) :
    truck sale early goods charge cap = some (goods + if early then charge - cap else charge) := by
  cases sale <;> cases early <;>
    simp [truck, basis, documented, figures, Shops.validAccount, Shops.accounts,
      salesReimbursement, taxedEarlier, omitted, Retail.salePrice, Retail.freightExclusion] <;> omega

theorem passage_of_title :
    truck true false 100000 12500 10000 = some 112500 ∧
    truck true true 100000 12500 10000 = some 102500 := by decide +kernel

/-- Free fill hauled by the retailer from excavation to the purchaser's
    landfill site. The separately stated charge is solely for transportation.
    This compares eligibility under (c)(8) with the limit in Regulation
    1628(c)(2). The transaction's taxability needs a separate determination. -/
theorem landfill_gap (charge reasonable : Nat) :
    let haul := Movement.mk charge true true reasonable true
    let within1628c := decide (haul.amount ≤ haul.reasonable)
    (omitted haul = true ∧ within1628c = false) ↔ reasonable < charge := by
  simp [omitted]
end TaxLaw.Freight

namespace TaxLaw.LocalRate
open California California.Sales
def arcata (date : Date) :=
  (compute ⟨date, .verifiedCity "Humboldt" "Arcata", .retailSale, 1000000, .ordinary, 0⟩).toOption.map
    Receipt.netCents

set_option maxRecDepth 20000 in
theorem april_first :
    arcata ⟨2025,3,31⟩ = some 85000 ∧ arcata ⟨2025,4,1⟩ = some 102500 := by decide +kernel
end TaxLaw.LocalRate

namespace TaxLaw.HomeValue

/-- January 1, 2025 lien. Prior factored base and full cash value are whole
    dollars. An eligible owner-occupant carries the $7,000 exemption forward.
    No change of ownership, construction, special assessments or debt levies. -/
def home (base market : Nat) := (Realty.annual
  ⟨.continuing base 0, market, .ordinary true .principal .carried, 0, 0⟩).toOption

/-- Value and basic one-percent levy in cents. Natural subtraction floors
    the taxable value at zero. The calculator drops fractional cents. -/
theorem assessed2025 (base market : Nat) :
    let assessed := if 100*market ≤ 102*base then 100*market else 102*base
    (home base market).map (fun r => (r.assessedCents,r.totalCents)) =
      some (assessed,(assessed-700000)/100) := by
  let value := min (102*base) (100*market)
  change some (value,(value-min 700000 value)*10000/(100*10000)) = _
  rw [Nat.mul_div_mul_right _ _ (by decide : 0 < 10000),
    show value-min 700000 value = value-700000 by omega]
  simp [value, Nat.min_comm (102*base), Nat.min_def]

def review (pending : Bool) (factor buildingMarket : Nat) := BaseYear.taxable
  ⟨true,true,⟨300000*factor,30000000,0⟩,⟨450000*factor,100*buildingMarket,0⟩,
    false,false,none,false,pending⟩

/-- LTA 2024/053, RTC §51(a),(e). Once a decline has occurred, equality
    with the factored base still requires review at the next lien date. -/
theorem recovery :
    BaseYear.multiplier ⟨20250101,.october,335150,343575⟩ = some (102000,100000) ∧
    review false 100 300000 = some ⟨60000000,none,false,true,false⟩ ∧
    review true 102 390000 = some ⟨69000000,none,true,true,false⟩ ∧
    review true 102 465000 = some ⟨76500000,none,true,true,false⟩ ∧
    review true 102 510000 = some ⟨76500000,none,true,false,false⟩ ∧
    (home 750000 690000).map (·.totalCents) = some 683000 ∧
    (home 750000 810000).map (·.totalCents) = some 758000 := by decide +kernel
end TaxLaw.HomeValue
