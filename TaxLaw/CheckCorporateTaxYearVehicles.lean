import TaxLaw.CheckCorporateSalesDates
import TaxLaw.CleanCar

namespace TaxLaw.CheckCorporate.VehicleDeadlines
open Lean StatutoryCheck
open California (Date)
structure Deal where
  writtenBindingContract : Date
  firstPayment : Date
  possession : Option Date
  deriving Repr, ToJson, FromJson

def acquired (x : Deal) := max x.writtenBindingContract.stamp x.firstPayment.stamp

def supportedDeal (x : Deal) :=
  x.writtenBindingContract.valid && x.firstPayment.valid &&
  20250101 ≤ acquired x && acquired x ≤ 20251231 &&
  x.possession.all (fun d => d.valid && acquired x ≤ d.stamp)

def timely (x : Deal) := decide (acquired x ≤ 20250930)
def Timely (x : Deal) := x.writtenBindingContract.stamp ≤ 20250930 ∧ x.firstPayment.stamp ≤ 20250930
theorem both_by_deadline (x : Deal) : timely x ↔ Timely x := by
  unfold timely Timely acquired
  simp; omega

def thisYear (x : Deal) := x.possession.any (fun d => d.year == 2025)

structure Credit where
  withinAcquisitionWindow : Bool
  yearPlacedInService : Option Nat
  grossCredit2025Dollars : Nat
  deriving Repr, DecidableEq, ToJson

def determine (x : Deal) (amount : Nat) : Credit :=
  ⟨timely x, x.possession.map (·.year), if timely x && thisYear x then amount else 0⟩
def CreditByYear (x : Deal) (amount : Nat) (v : Credit) :=
  (v.withinAcquisitionWindow ↔ Timely x) ∧
  v.yearPlacedInService = x.possession.map (·.year) ∧
  (v.grossCredit2025Dollars = if v.withinAcquisitionWindow ∧ v.yearPlacedInService = some 2025
     then amount else 0)

theorem possession_year (x : Deal) (amount : Nat) (v : Credit) :
    determine x amount = v ↔ CreditByYear x amount v := by
  cases v
  cases h : x.possession <;> simp [determine,CreditByYear,thisYear,h,←both_by_deadline] <;> grind

def nextYear : Deal := ⟨⟨2025,9,30⟩,⟨2025,9,30⟩,some ⟨2026,1,10⟩⟩
theorem payment_cliff :
    determine nextYear 7500 = ⟨true,some 2026,0⟩ ∧
    determine { nextYear with firstPayment := ⟨2025,10,1⟩ } 7500 = ⟨false,some 2026,0⟩ ∧
    determine { nextYear with possession := some ⟨2025,10,3⟩ } 7500 = ⟨true,some 2025,7500⟩ := by
  decide +kernel

namespace PlugIn

open PersonalCredit (Purchase Buyer isUsed underLimit)
structure Facts where
  deal : Deal
  car : Purchase
  current : Buyer
  previous : Buyer
  gvwr : Nat
  batteryWh : Nat
  acquiringToUse : Bool
  vinAndReports : Bool
  complianceAndDomesticUse : Bool
  duplicateVehicleClaim : Bool
  deriving Repr, ToJson, FromJson

def gross (x : Facts) :=
  if x.acquiringToUse && x.vinAndReports && x.complianceAndDomesticUse && !x.duplicateVehicleClaim &&
      x.gvwr < 14000 && x.batteryWh ≥ 7000 && (underLimit x.car x.current || underLimit x.car x.previous) then
    match x.car with
    | .usedEV car => PersonalCredit.usedAmount car
    | .newEV car => PersonalCredit.factoryAmount car
  else 0
def sample (used : Bool) : Facts :=
  ⟨{ nextYear with possession := some ⟨2025,10,3⟩ },
   if used then .usedEV ⟨2023,1800000,true,true,true⟩
   else .newEV ⟨5400000,false,true,true,6000,6000⟩,
   ⟨.mfj,140000⟩,⟨.mfj,220000⟩,8000,36000,true,true,true,false⟩

def valid (used : Bool) (x : Facts) : Bool :=
  used == isUsed x.car && supportedDeal x.deal

def missing := "Matching purchase and valid 2025 acquisition chronology"

def result (_used : Bool) (x : Facts) : Credit :=
  determine x.deal (gross x)

def Terms (_used : Bool) (x : Facts) (z : Credit) : Prop :=
  CreditByYear x.deal (gross x) z

theorem effect (used : Bool) (x : Facts) (z : Credit) : result used x = z ↔ Terms used x z := by
  exact possession_year x.deal (gross x) z

def run (used : Bool) (x : Facts) :=
  requireFacts (valid used x) missing
    (assess true false (result used x))

def Law (used : Bool) (x : Facts) (y : Outcome Credit) :=
  Supported (valid used x) missing
    (Determination True False (Terms used x) y) y

theorem agrees (used : Bool) (x : Facts) (y : Outcome Credit) : run used x = y ↔ Law used x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect used x) y

def regime (used : Bool) : Rule := rule (Law used) (run used) (agrees used) (sample used)


end PlugIn


namespace Commercial

structure Facts where
  deal : Deal
  basis : Nat
  price : Nat
  comparablePrice : Nat
  gasolineOrDieselEngine : Bool
  gvwr : Nat
  rechargeableSubstantialElectricWh : Nat
  fuelCell30B : Bool
  eligibleRoadVehicleOrMobileMachinery : Bool
  qualifiedManufacturer : Bool
  resale : Bool
  leased : Bool
  depreciable : Bool
  exempt168h2AiIiOrIv : Bool
  vinOnReturn : Bool
  prior30D : Bool
  deriving Repr, ToJson, FromJson

def eligible (x : Facts) :=
  !x.prior30D && x.vinOnReturn && !x.resale && x.qualifiedManufacturer &&
    x.eligibleRoadVehicleOrMobileMachinery &&
    (x.fuelCell30B || x.rechargeableSubstantialElectricWh ≥ (if x.gvwr < 14000 then 7000 else 15000)) &&
    (x.depreciable || (x.exempt168h2AiIiOrIv && !x.leased))

def amount (x : Facts) :=
  if !eligible x then 0 else
    min (if x.gvwr < 14000 then 7500 else 40000)
      (min (x.price-x.comparablePrice) ((x.basis*(if x.gasolineOrDieselEngine then 15 else 30)+50)/100))

def valid (x : Facts) : Bool :=
  supportedDeal x.deal

def missing := "Binding contract, first payment and possession dates for a 2025 acquisition"

def result (x : Facts) : Credit :=
  determine x.deal (amount x)

def Terms (x : Facts) (z : Credit) : Prop :=
  CreditByYear x.deal (if eligible x then
    min (min ((x.basis*(if x.gasolineOrDieselEngine then 15 else 30)+50)/100)
             (if x.gvwr ≥ 14000 then 40000 else 7500)) (x.price-x.comparablePrice)
    else 0) z

theorem effect (x : Facts) (z : Credit) : result x = z ↔ Terms x z := by
  unfold result Terms
  rw [possession_year]
  congr 2
  unfold amount
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Credit) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Credit) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨{ nextYear with possession := some ⟨2025,10,1⟩ },80000,80000,55000,false,
    14000,15000,false,true,true,false,false,true,false,true,false⟩
theorem exemption_stops_at_lease (x : Facts) (h : ¬x.depreciable) (lease : x.leased) :
    amount x = 0 := by simp [amount,eligible,h,lease]

end Commercial

end TaxLaw.CheckCorporate.VehicleDeadlines
