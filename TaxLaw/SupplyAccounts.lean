import TaxLaw.NoteReturn
import TaxLaw.InterestRules

namespace TaxLaw.Accounts
open Lean SourceReading

inductive FarmTrade where | other | nursery | sod | timber | fruitOrNuts | crops | livestock
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Test each corporate partner after group aggregation, then apply
    §447; §448 and §263A remain independent. -/
structure Agriculture where
  trade : FarmTrade
  corporatePersonsNotS : List (List Interest.Receipts)
  historicAnnualAccrual : Bool
  harvestMonths : Nat
  grandfatherConditions : Bool
  deriving Repr, ToJson, FromJson

inductive Books where | no447 | annualAllowed | accrual
  deriving Repr, ToJson, DecidableEq

def specialFarming (s : Agriculture) := [.fruitOrNuts,.crops,.livestock].contains s.trade &&
  s.corporatePersonsNotS.any (fun p => !Interest.small p)
def requireAccrual (x : Agriculture) :=
  if !specialFarming x then Books.no447
  else if x.grandfatherConditions && x.historicAnnualAccrual && x.harvestMonths ≥ 12 then .annualAllowed
  else .accrual
def validFarming (s : Agriculture) := s.corporatePersonsNotS.all fun p =>
  p.length ≤ 3 && p.all (fun t => t.months > 0 && t.months ≤ 12 && t.returnsAndAllowances ≤ t.gross)

def books : Article "US:447" := ⟨direct validFarming requireAccrual⟩
def localBooks : Article "CA:24652" := ⟨books.rule⟩

structure Suspense where
  endDate : Nat
  firstDate : Nat
  balanceBefore : Nat
  yearCountingFromOne : Nat
  reducedOtherwise : Nat
  netOrLoss : Int

def annualSuspense (q : Suspense) :=
  let annual := DRD.ratio 1 (max 1 (21-q.yearCountingFromOne)) q.balanceBefore
  let room := if q.netOrLoss < 0 then (-q.netOrLoss).toNat else q.netOrLoss.toNat/2
  min room (annual-q.reducedOtherwise)

def storedIncome : Article "CA:24652.5" :=
  ⟨direct (fun x : Suspense => 19970608 < x.firstDate && x.firstDate < 19980101 &&
    x.endDate ≥ 19971231 && x.yearCountingFromOne > 0) annualSuspense⟩
def oldBalance : Article "CA:24652.6" :=
  ⟨direct (fun q : Nat × Bool × Bool × Bool => q.1 ≥ 2019 && !q.2.1 && (q.2.2.1 || q.2.2.2))
    (fun _ => "preserveExistingAccountAndApproveTaxpayerChange")⟩

structure Flex where
  taxEnd : Nat
  beginsContract : Nat
  option112d2or3 : Bool
  optionToAccelerate : Bool

def flex (corp : Bool) (x : Flex) :=
  (if x.taxEnd > 19951231 && x.option112d2or3 then some (if corp then 19981012 else 19981021) else none,
   if x.beginsContract ≥ 20020101 && x.optionToAccelerate then some 19991217 else none)

def agriculturePayment : Article "CA:17552.3" := ⟨direct (fun _ => true) (flex false)⟩
def agricultureReprint : Article "CA:17552.3" := agriculturePayment
def paymentYear : Article "CA:24661.3" := ⟨direct (fun _ => true) (flex true)⟩

theorem different_statute_dates :
    (flex false ⟨20021231,20020101,true,true⟩).1 = some 19981021 ∧
    (flex true ⟨20021231,20020101,true,true⟩).1 = some 19981012 := by decide +kernel

def drought : Article "CA:17559" := ⟨direct
  (fun x : Nat × Nat × Bool => x.1 > 19961231 && x.2.1 < 19980101 && x.2.2)
  (fun _ => "includeFloodsAndOtherWeatherConditions")⟩
def livestock : Article "CA:24661.5" :=
  ⟨direct (fun election451g3 : Bool => election451g3) (fun _ => "useRTC24949_1b")⟩

structure Prepay where
  cash : Bool
  supplies : Nat
  casualtyOnHand : Nat
  otherExpense : Nat
  residenceOccupationOrFamily : Bool
  prepaidPriorThree : Nat
  otherPriorThree : Nat
  extraordinaryChangeCausedExcess : Bool
  tradeUseAndPrepaymentTested : Bool
  deriving Repr, ToJson, FromJson

def qualifiedFarmRelated (x : Prepay) := x.residenceOccupationOrFamily &&
  (2*x.prepaidPriorThree < x.otherPriorThree || x.extraordinaryChangeCausedExcess)

structure Quote where
  qualifies : Bool
  delayed : Nat
  deductibleNow : Nat
  deriving Repr, ToJson, DecidableEq

def allowed (x : Prepay) :=
  let related := qualifiedFarmRelated x
  let later := if related then 0 else x.supplies-x.casualtyOnHand-x.otherExpense/2
  Quote.mk related later (x.supplies-later)

def validPrepay (x : Prepay) := x.cash && x.tradeUseAndPrepaymentTested && x.casualtyOnHand ≤ x.supplies
def supplies : Article "US:464" := ⟨direct validPrepay allowed⟩

def reportPrepay (s : Prepay) : Except String Quote := do
  if !validPrepay s then throw "Limit to qualifying cash payments for feed, seed and fertilizer; verify item, prepayment and three-year facts"
  return allowed s

def fertilizer (p : Nat) : Prepay :=
  ⟨true,40000+10000+5000,0,100000,true,p,300000,false,true⟩

theorem publication_225 :
    allowed (fertilizer 150000) = ⟨false,5000,50000⟩ ∧
    allowed (fertilizer 149999) = ⟨true,0,55000⟩ := by decide +kernel

theorem saved_by_weather (s : Prepay) (p : s.casualtyOnHand ≤ s.supplies) :
    s.casualtyOnHand ≤ (allowed s).deductibleNow ∧
      (allowed s).deductibleNow + (allowed s).delayed = s.supplies := by
  unfold allowed; dsimp only; split <;> omega

end TaxLaw.Accounts
