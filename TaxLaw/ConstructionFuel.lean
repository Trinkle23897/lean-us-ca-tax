import TaxLaw.RefundHearing
import TaxLaw.FuelRecoveries
namespace TaxLaw.ExciseReimbursement
open SourceReading Procedure Merchants Lean
-- Whole gallons, money in thousandths of a dollar. Calendar-year ultimate purchaser.
def fuelRate25 (diesel fromJuly : Bool) : Nat :=
 if diesel then (if fromJuly then 466 else 454) else (if fromJuly then 612 else 596)
def stateQuarter (quarter mills : Nat) :=
 quarter ≥ 1 && quarter ≤ 3 && mills > 750000
theorem state_at_line (i : Nat) : stateQuarter i 750000 = false := by simp [stateQuarter]
theorem united_states_at_line (gas diesel : Nat) (h : 183*gas+243*diesel=750000) :
 (SpecialExcise.claims ⟨0,gas,diesel,true,true⟩).quarterlyPayableMills = 750000 := by
 simp [SpecialExcise.claims,SpecialExcise.fuelUse,h]
structure WorkFuel where
 constructionBusinessUnregisteredSiteOnly : Bool
 eligibleInvoiceProofNoPriorClaimBothJurisdictions : Bool
 taxesPaidAt2025OrdinaryUndyedRates : Bool
 calendarYearQuarter : Nat
 gasBeforeJuly : Nat
 gasFromJuly : Nat
 dieselBeforeJuly : Nat
 dieselFromJuly : Nat
 federal8849Filed : Option Date
 deriving Repr,FromJson,ToJson
structure BothFuels where
 us : SpecialExcise.Replenish
 federalFiledInNextQuarter : Bool
 gasolineMills : Nat
 dieselMills : Nat
 caGasolineMayFileQuarter : Bool
 caDieselMayFileQuarter : Bool
 combinedRecoverableMills : Nat
 deriving DecidableEq,Repr,ToJson
def gross (diesel : Bool) (beforeJuly afterJuly : Nat) :=
 fuelRate25 diesel false * beforeJuly + fuelRate25 diesel true * afterJuly
def inNextQuarter (q : Nat) (day : Date) :=
 (day.year = 2025 ∧ (day.month-1)/3=q) || (q==4 && day.year==2026 && day.month ≤ 3)
def workPair (x : WorkFuel) : BothFuels :=
 let q := x.calendarYearQuarter
 let filed := x.federal8849Filed.any (inNextQuarter q)
 let us := SpecialExcise.claims ⟨0,x.gasBeforeJuly+x.gasFromJuly,
   x.dieselBeforeJuly+x.dieselFromJuly,filed,true⟩
 let g := gross false x.gasBeforeJuly x.gasFromJuly
 let d := gross true x.dieselBeforeJuly x.dieselFromJuly
 ⟨us,filed,g,d,stateQuarter q g,stateQuarter q d,
   us.remainingIncomeCreditMills + us.quarterlyPayableMills + g + d⟩
theorem only_one_federal_payment (x : WorkFuel) :
 let u := (workPair x).us
 u.remainingIncomeCreditMills + u.quarterlyPayableMills =
  183*(x.gasBeforeJuly+x.gasFromJuly)+243*(x.dieselBeforeJuly+x.dieselFromJuly) := by
 simp only [workPair,SpecialExcise.claims,SpecialExcise.fuelUse,Marketplace.counted]
 split <;> omega
theorem gas_and_diesel_separate (x : WorkFuel) (g : Nat) :
 (workPair {x with gasFromJuly := g}).caDieselMayFileQuarter =
 (workPair x).caDieselMayFileQuarter := by rfl
def account (x : WorkFuel) : Except String BothFuels := do
 if !x.constructionBusinessUnregisteredSiteOnly ||
    !x.eligibleInvoiceProofNoPriorClaimBothJurisdictions || !x.taxesPaidAt2025OrdinaryUndyedRates ||
    x.calendarYearQuarter = 0 || x.calendarYearQuarter > 4 ||
    (x.calendarYearQuarter < 3 && x.gasFromJuly+x.dieselFromJuly>0) ||
    x.federal8849Filed.any (fun d => !d.valid) then
   throw "Verify both sets of ultimate purchaser, use, rate, timing and claim facts for 2025. No special extensions."
 return workPair x
def stateLine (extra : Nat) : WorkFuel :=
 ⟨true,true,true,3,96,1132+extra,177,1437,none⟩
def federalLine (filed : Bool) : WorkFuel :=
 ⟨true,true,true,3,0,55,0,3045,if filed then some ⟨2025,10,14⟩ else none⟩
inductive Purpose where
 | offHighway (gasExcludedRecreation : Bool)
 | exportOutside (inVehicleTank importTaxed : Bool)
 | constructionSite (registrationExempt : Bool)
 | forest (usdaHighway authorizedContribution : Bool)
 | government (statutorySaleExemption : Bool)
 | consular (supplierDirectExemption : Bool)
 | repeated (approvedRackSameSupplierAndAmount : Bool)
 | taxableBlendAfter2011
 | usReservationQualifyingPortion | trainOperatorWithExemption
 | ordinaryLoss | neither
def listed (diesel : Bool) : Purpose → Bool
 | .offHighway recreation => diesel || !recreation
 | .exportOutside tank taxed => !tank || taxed
 | .constructionSite exempt => exempt
 | .forest highway paid => highway && paid
 | .government test | .consular test | .repeated test => test
 | .taxableBlendAfter2011 => !diesel
 | .usReservationQualifyingPortion | .trainOperatorWithExemption | .ordinaryLoss => diesel
 | .neither => false
def useRefund (diesel : Bool) (purpose : Purpose) (eligiblePurchaserOrSupplier conditions : Bool)
 (excludedOrSeparateVendor : Bool) (paid : Nat) :=
 if eligiblePurchaserOrSupplier && conditions && !excludedOrSeparateVendor && listed diesel purpose
 then paid else 0
theorem ordinary_loss_only_diesel (paid : Nat) :
 useRefund false .ordinaryLoss true true false paid = 0 ∧
 useRefund true .ordinaryLoss true true false paid = paid := ⟨rfl,rfl⟩
def refundBy (bought : Date) (lateInvoice : Option Date) :=
 later (months bought 36) (lateInvoice.map (months · 6))
def diesel_60501 : Article "CA:60501" :=
  ⟨onFacts (fun q : Purpose × Bool × Bool × Bool × Nat × Option Nat × Nat × Nat =>
    let (purpose,qualifiedInvoiceAndClaim,buyerNoForbiddenResale,farmOrBus,imposedMills,previouslyTaxedSameSupplierDyedBlendException,quarter,usedOrExportedUnclaimed) := q
    (previouslyTaxedSameSupplierDyedBlendException.getD (useRefund true purpose buyerNoForbiddenResale qualifiedInvoiceAndClaim farmOrBus imposedMills), stateQuarter quarter usedOrExportedUnclaimed))⟩
def motor_8101 : Article "CA:8101" :=
  ⟨onFacts (fun q : Purpose × Bool × Bool × Bool × Nat =>
    let (purpose,qualified,evidenceAndUse,exclusionOrSpecialRefund,paid) := q
    useRefund false purpose qualified evidenceAndUse exclusionOrSpecialRefund paid)⟩
def claim_8102 : Article "CA:8102" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat × Nat =>
    let (evidence,contentsAndDeclaration,unclaimed,exportClaim,quarter,amount) := q
    (evidence && contentsAndDeclaration && unclaimed, exportClaim || stateQuarter quarter amount))⟩
def agriculture_8101_1 : Article "CA:8101.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (usda,permissionAndPayment) := q
    listed false (.forest usda permissionAndPayment))⟩
def noAircraft_8101_5 : Article "CA:8101.5" :=
  ⟨onFacts (fun fuelPropelsAircraftHere : Bool => !fuelPropelsAircraftHere)⟩
def boats_8101_7 : Article "CA:8101.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (propelsVesselInState,operatedByOwner,privateOwnedOrControlled) := q
    !propelsVesselInState || (operatedByOwner && privateOwnedOrControlled))⟩
def loss_8107 : Article "CA:8107" :=
  ⟨onFacts (fun lostHandlingTransportStorage : Bool => !lostHandlingTransportStorage)⟩
def threeYears_60507 : Article "CA:60507" :=
  ⟨onFacts (fun q : Date × Option Date × Date =>
    let (purchase,invoiceLater,submitted) := q
    purchase.stamp ≤ submitted.stamp && submitted.stamp ≤ (refundBy purchase invoiceLater).stamp)⟩
def threeYears_8105 : Article "CA:8105" :=
  ⟨threeYears_60507.rule⟩
def extend_8104_5 : Article "CA:8104.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (notYetUsed,writtenTimely,volumeDateMethodAndEquipment) := q
    notYetUsed && writtenTimely && volumeDateMethodAndEquipment)⟩
def instead_60508 : Article "CA:60508" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (eligibleClaim,eligibleTaxpayer,authorizedRefundAsCredit,amount) := q
    if eligibleClaim && eligibleTaxpayer && authorizedRefundAsCredit then (amount,0) else (0,if eligibleClaim then amount else 0))⟩
def instead_8106 : Article "CA:8106" :=
  ⟨instead_60508.rule⟩
def instead_60508_3 : Article "CA:60508.3" :=
  ⟨instead_60508.rule⟩
end TaxLaw.ExciseReimbursement
