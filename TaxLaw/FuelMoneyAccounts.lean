import TaxLaw.MarketEntries
import TaxLaw.TransportAccounts
import TaxLaw.CaliforniaPumpClaims

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace FuelFundEntries
deriving instance Repr, ToJson, FromJson for FuelSale.Program, FuelSale.Split
end FuelFundEntries

structure FuelFundPeriod where
  releaseDay : California.Date := ⟨2025,1,1⟩
  ordinary : Nat := 0
  surchargeB : Nat := 0
  additional2017 : Nat := 0
  deposited : Nat := 0
  refund : Nat := 0
  controllerExpenses : Nat := 0
  boardExpenses : Nat := 0
  overhead : Nat := 0
  cashflowLoan : Nat := 0
  rateBP : Nat := 0
  loanDays : Nat := 0
  priorHarborTransfers : Nat := 0
  calculatedHarbor : Nat := 0
  annualAviationCost : Nat := 0
  offRoadRegistered : Nat := 0
  streetLegalOnDirt : Nat := 0
  recreationAttendance : Nat := 0
  federalUses : Nat := 0
  conservationBalance : Nat := 0
  dieselReceipts : Nat := 0
  dieselRefunds : Nat := 0
  loanConsistentWithFundPurpose : Bool := false
  departmentEstimateUpdated : Bool := false
  appropriated : Bool := false
  useClass : FuelSale.Program := .offHighway

  deriving Repr, FromJson, ToJson

structure FuelFundOrder where
  split : Option FuelSale.Split
  harborOffset : Int
  loanAuthorized : Bool
  loanInterestCents : Option Nat
  farmReport : Option California.Date
  mayRevise : Bool
  cooperativeLimit : Nat
  grantPerCycleLimit : Nat
  diesel : (Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def roadAndGeneralFunds (x : FuelFundPeriod) : FuelFundOrder :=
  let offroad := x.useClass == .offHighway
  let raw := FuelSale.transferBuckets x.useClass x.releaseDay x.ordinary x.surchargeB x.additional2017
  let fiscal := if x.releaseDay.month < 7 then x.releaseDay.year-1 else x.releaseDay.year
  let raw := if x.useClass == .aircraft && (fiscal == 2010 || fiscal == 2011) then
     {raw with toProgram := raw.toProgram - x.surchargeB, toGeneral := x.surchargeB} else raw
  let split := if !x.releaseDay.valid || (offroad && x.releaseDay.day != 1) ||
      (x.useClass == .agriculture && x.releaseDay.month < 10) then none
    else if offroad then FuelSale.withholdOffroad raw else some raw
  let loan := x.loanConsistentWithFundPurpose &&
    x.cashflowLoan + x.refund + x.controllerExpenses + x.boardExpenses + x.overhead ≤ x.deposited
  { split := split
    harborOffset := FuelSale.harborCorrection x.priorHarborTransfers x.calculatedHarbor
    loanAuthorized := loan
    loanInterestCents := if loan then some (DRD.ratio (x.rateBP*x.loanDays) (365*100) x.cashflowLoan) else none
    farmReport := if x.releaseDay.year ≥ 2012 && x.releaseDay.year % 2 == 0 then some ⟨x.releaseDay.year,9,30⟩ else none
    mayRevise := offroad && fiscal ≥ 2013 && (fiscal-2013)%5 == 0
    cooperativeLimit := if x.appropriated then 2*x.conservationBalance/5 else 0
    grantPerCycleLimit := if x.appropriated then min x.conservationBalance 1100000 else 0
    diesel := FuelSale.appliedToHighway x.dieselReceipts x.dieselRefunds }

def applyRoadAndGeneralFunds (x : FuelFundPeriod) := some (roadAndGeneralFunds x)
def fundMonthly (old : Nat) : FuelFundPeriod :=
  {ordinary := old,surchargeB := 100000,additional2017 := 60000,releaseDay := ⟨2025,4,1⟩}

theorem road_money_three_buckets :
    (roadAndGeneralFunds (fundMonthly 1000000)).split = some ⟨167000,933000,60000⟩ ∧
    (roadAndGeneralFunds (fundMonthly 832999)).split = none ∧
    FuelSale.harborCorrection 6600000 6550001 = 0 ∧
    FuelSale.harborCorrection 6600000 6550000 = -50000 := by decide +kernel

def fuelReceipts8351Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true x.deposited],
   [traceIf true "Transportation Tax Fund, Motor Vehicle Fuel Account"],
   [val v.loanAuthorized x.cashflowLoan, centProjection v.loanInterestCents id]]

def fuelReceipts60652Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true x.dieselReceipts],
   [val true v.diesel.1],
   [val true v.diesel.2]]

def fuelReceipts8352_1Rows (x : FuelFundPeriod) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true x.deposited],
   [val true x.refund],
   [val true x.controllerExpenses],
   [val true x.boardExpenses],
   [val true x.overhead]]

def fuelReceipts8352_3Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let val (b : Bool) (n : Nat) := valueIf b n
  let aviation := x.useClass == .aircraft
  let base (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toProgram)
  let general (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toGeneral)

  [[base aviation],
   [val aviation (x.controllerExpenses+x.boardExpenses)],
   [val aviation x.annualAviationCost],
   [cashProjection (v.split.filter fun _ => aviation) (fun s => (s.toProgram-x.annualAviationCost-x.controllerExpenses-x.boardExpenses : Nat))],
   [general aviation]]

def fuelReceipts8352_4Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let val (b : Bool) (n : Nat) := valueIf b n
  let harbor := x.useClass == .harbor
  let base (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toProgram)
  let general (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toGeneral)
  let park (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toParks)

  [[val harbor 6600000, base harbor, valueIf harbor v.harborOffset],
   [general harbor],
   [park harbor]]

def fuelReceipts8352_5Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let farm := x.useClass == .agriculture
  let base (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toProgram)
  let general (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toGeneral)

  [[base farm],
   [traceIf farm "Net gross refunds before highway account transfers"],
   [general farm],
   [val (farm && x.releaseDay.stamp ≥ 20171101) x.additional2017],
   [day v.farmReport]]

def fuelReceipts8352_6Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let offroad := x.useClass == .offHighway
  let base (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toProgram)
  let general (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toGeneral)
  let park (active : Bool) := cashProjection (v.split.filter fun _ => active) (·.toParks)

  [[base offroad],
   [general offroad],
   [park offroad],
   [val (offroad && v.split.isSome) 833000],
   [ok v.mayRevise],
   [countIf offroad x.offRoadRegistered],
   [countIf offroad x.streetLegalOnDirt],
   [countIf offroad x.recreationAttendance],
   [countIf offroad x.federalUses],
   [traceIf offroad "Unrefunded fuel of registered off-highway, street and unregistered vehicles"],
   [ok x.departmentEstimateUpdated],
   [dateIf offroad ⟨2016,1,1⟩]]

def fuelReceipts8352_8Rows (x : FuelFundPeriod) : TradeRows :=
  let v := roadAndGeneralFunds x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true x.conservationBalance],
   [ok x.appropriated],
   [val x.appropriated v.cooperativeLimit],
   [val x.appropriated v.grantPerCycleLimit]]

def fuelTransferAccountsCalcRule (k : String) (x : FuelFundPeriod) : Option (Resolution FuelFundOrder) := do
  guard (["CA:8351@RTC8351.201216","CA:60652@RTC60652.199491217","CA:8352.1@RTC8352.1.2000105345","CA:8352.3@RTC8352.3.20123230","CA:8352.4@RTC8352.4.2017528","CA:8352.5@RTC8352.5.2017529","CA:8352.6@RTC8352.6.2017530","CA:8352.8@RTC8352.8.2008179199"].contains k)
  let r ← applyRoadAndGeneralFunds x
  return .onlyWhen true r r

theorem fuelTransferAccountsCalc_exact (k : String) (x : FuelFundPeriod) (r : FuelFundOrder) :
    resolve (fuelTransferAccountsCalcRule k) x = some r ↔ permits (fuelTransferAccountsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FuelTransferAccountsQuestion where
  | fuelReceipts8351 (facts : FuelFundPeriod)
  | fuelReceipts60652 (facts : FuelFundPeriod)
  | fuelReceipts8352_1 (facts : FuelFundPeriod)
  | fuelReceipts8352_3 (facts : FuelFundPeriod)
  | fuelReceipts8352_4 (facts : FuelFundPeriod)
  | fuelReceipts8352_5 (facts : FuelFundPeriod)
  | fuelReceipts8352_6 (facts : FuelFundPeriod)
  | fuelReceipts8352_8 (facts : FuelFundPeriod)
  deriving Repr, ToJson, FromJson

def fuelTransferAccountsPlan : FuelTransferAccountsQuestion → Plan TradeEffect
  | .fuelReceipts8351 x => ⟨"CA:8351@RTC8351.201216",fuelReceipts8351Rows x⟩
  | .fuelReceipts60652 x => ⟨"CA:60652@RTC60652.199491217",fuelReceipts60652Rows x⟩
  | .fuelReceipts8352_1 x => ⟨"CA:8352.1@RTC8352.1.2000105345",fuelReceipts8352_1Rows x⟩
  | .fuelReceipts8352_3 x => ⟨"CA:8352.3@RTC8352.3.20123230",fuelReceipts8352_3Rows x⟩
  | .fuelReceipts8352_4 x => ⟨"CA:8352.4@RTC8352.4.2017528",fuelReceipts8352_4Rows x⟩
  | .fuelReceipts8352_5 x => ⟨"CA:8352.5@RTC8352.5.2017529",fuelReceipts8352_5Rows x⟩
  | .fuelReceipts8352_6 x => ⟨"CA:8352.6@RTC8352.6.2017530",fuelReceipts8352_6Rows x⟩
  | .fuelReceipts8352_8 x => ⟨"CA:8352.8@RTC8352.8.2008179199",fuelReceipts8352_8Rows x⟩

abbrev fuelTransferAccountsRule := readPlan fuelTransferAccountsPlan
theorem fuelTransferAccounts_cases (k : String) (x : FuelTransferAccountsQuestion) (v : Judgments TradeEffect) :
    resolve (fuelTransferAccountsRule k) x = some v ↔ permits (fuelTransferAccountsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
