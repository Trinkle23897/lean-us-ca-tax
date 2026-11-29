import TaxLaw.Entertainment
import TaxLaw.InterestReturn

namespace TaxLaw.Overhead
open Lean

/-- Single lot, no beginning inventory. Keep ordinary inventory
    method under §471 even if it could be changed. Additional
    §263A costs would otherwise be currently deductible. -/
structure Reseller where
  aggregatePrevious3 : List Interest.Receipts
  taxShelter : Bool
  inventory471 : Nat
  additionalAllocable263A : Nat
  purchasedCount : Nat
  soldCount : Nat
  deriving Repr, ToJson, FromJson

structure Account where
  subjectTo263A : Bool
  otherDeduction : Nat
  costOfGoodsSold : Nat
  endingInventory : Nat
  deriving Repr, ToJson, DecidableEq

def unsold (x : Reseller) : Account :=
  let subject := x.taxShelter || !Interest.small x.aggregatePrevious3
  let capital := x.inventory471 + if subject then x.additionalAllocable263A else 0
  let held := min capital (DRD.ratio (x.purchasedCount-x.soldCount) x.purchasedCount capital)
  ⟨subject,if subject then 0 else x.additionalAllocable263A,capital-held,held⟩

theorem accounted (x : Reseller) :
    let a := unsold x
    a.otherDeduction+a.costOfGoodsSold+a.endingInventory = x.inventory471+x.additionalAllocable263A := by
  unfold unsold; dsimp only; split <;> omega

structure Firm where
  company : Corp.Corporation2025
  reseller : Option Reseller
  mealReceipt : Option Meal
  /-- Profit already includes proceeds. Before these inventory,
      incremental costs and any hospitality expense. US and state
      agree on unit costs and elections. Roll AMT and ACE separately
      if adjustments for these amounts are required. -/
  activeAllHereSameCostsClearedMethodsAndEvidenceConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Both where
  inventory : Option Account
  allowedUSMealEtc : Nat
  allowedStateMealEtc : Nat
  company : Corp.Both
  deriving Repr, ToJson

def proper (x : Reseller) :=
  x.aggregatePrevious3.length == 3 &&
  x.aggregatePrevious3.all (fun p => p.months > 0 && p.months ≤ 12 && p.gross ≥ p.returnsAndAllowances) &&
    x.purchasedCount > 0 && x.soldCount ≤ x.purchasedCount

def calculate (p : Firm) : Except String Both := do
  let f := p.company
  let .allHere := f.state.apportionment | throw "Resourcing income or changing an accounting method needs review"
  if !p.activeAllHereSameCostsClearedMethodsAndEvidenceConfirmed ||
      (p.reseller.isNone && p.mealReceipt.isNone) || p.reseller.any (fun x => !proper x) ||
      f.state.solicitation.isSome || f.us.retained.isSome ||
      f.us.erosion.benefits > 0 || Corp.applicable f.us.group then
    throw "Review aggregated receipts, allocation, method, unit counts, evidence or special taxes"
  let units := p.reseller.map unsold
  let base := (units.map (fun a => a.costOfGoodsSold+a.otherDeduction)).getD 0
  let u := (p.mealReceipt.map (meal false)).getD 0
  let v := (p.mealReceipt.map (meal true)).getD 0
  let totals ← Corp.calculate (Interest.deductCompany f (base+u) (base+v))
  return ⟨units,u,v,totals⟩

def tickets (separatePrice related : Bool) : Firm :=
  ⟨Cases.company,none,some ⟨true,true,1000,3000,separatePrice,related,false,false⟩,true⟩

def box (one : Nat) (shelter := false) : Firm :=
  let company := (Interest.cSample one).firm
  let history := (Interest.grossSample one).preceding
  ⟨{company with operatingProfit := 180000},some ⟨history,shelter,100000,14000,1000,600⟩,none,true⟩

end TaxLaw.Overhead
