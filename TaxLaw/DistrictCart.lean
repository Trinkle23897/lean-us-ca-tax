import TaxLaw.DistrictOrders
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
structure RetailCase where
  day : Date
  resolvedOrdinary725SingleRetailSaleDistrictsUseAndEnactmentOrder : Bool
  order : Order
  origin : District
  transactionTaxOrReimbursementActuallyPaidCents : Nat
  destinationsOldestFirst : List District
  validatedStatutoryExcessOverCountyCapPPM : Nat
  deriving ToJson, Repr, FromJson
structure TaxDue where
  stateWithBradleyBurnsCents : Nat
  transactionCents : Nat
  destinationInOrder : List Balance
  consumerExtraUncollectedCents : Nat
  totalCents : Nat
  deriving Repr, DecidableEq, ToJson

def validOrdinanceDay (day : Date) (d : District) := d.ratePPM % 1250 == 0 &&
  d.ratePPM > 0 && d.enacted.valid && d.operative.valid && civilDay d.enacted < civilDay d.operative &&
  civilDay d.operative ≤ civilDay day
def retail (x : RetailCase) : Except String TaxDue := do
  let ds := x.destinationsOldestFirst
  let sale := originNum x.order x.origin
  let paid := x.transactionTaxOrReimbursementActuallyPaidCents
  let statewide := x.order.taxableBaseCents*California.Sales.statewide
  if !x.day.valid2025 || !x.resolvedOrdinary725SingleRetailSaleDistrictsUseAndEnactmentOrder ||
      !(x.origin::ds).all (validOrdinanceDay x.day) || ds.isEmpty ||
      x.order.authorizedExclusiveNonfuelCarrierPrincipallyOutsideOrigin ||
      ds.any District.qualifyingNonfuelAircraftUse ||
      x.order.sellerAndPurchaserBoundToFixedAmountFrom.any (fun d => !d.valid || civilDay d > civilDay x.day) ||
      !capOK (max x.origin.ratePPM (ds.map District.ratePPM).sum - x.validatedStatutoryExcessOverCountyCapPPM) then
    throw "Verify retail sale, 7.25% base, binding obligations, distinct districts, §7251.1 overrides, exemptions and ordinance dates."
  if statewide % 1000000 != 0 || paid*1000000 != sale || !exactOrder x.order ds then
    throw "Requires exact cents, full documented origin tax paid and earliest enacted district first."
  let loc := useBalances x.order ds paid
  let consumer := (loc.map Balance.purchaserSelfReportsCents).sum
  let extra := (loc.map Balance.retailerMustCollectCents).sum
  return ⟨statewide/1000000, paid, loc, consumer, statewide/1000000 + paid + extra + consumer⟩
def levy (year rate : Nat) (shipped : Bool) : District :=
  ⟨⟨year,11,1⟩,⟨year+1,4,1⟩,rate,false,shipped,false,false⟩
def across (ship : Bool) (current : Nat) : RetailCase :=
  ⟨⟨2025,11,12⟩,true,⟨none,false,true,ship,false,0,current,2000000⟩,levy 2016 10000 false,
   if ship then 0 else 20000,[levy 2008 7500 ship,levy 2024 12500 ship],0⟩
def continuingPrice (cancel : Bool) : RetailCase :=
  let e := across true 50000001
  { e with order := { e.order with sellerAndPurchaserBoundToFixedAmountFrom := some ⟨2025,3,31⟩,
                                   anyPartyMayTerminateOnNoticeForThisPeriod := cancel } }
end TaxLaw.Local
