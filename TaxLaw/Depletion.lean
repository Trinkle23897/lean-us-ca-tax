import TaxLaw.DeferredPlans
import TaxLaw.CompanyChecks
import TaxLaw.MinimumItems

namespace TaxLaw.Extraction
open Lean SourceReading

/-- Categories are as classified under §613(b), including domestic
    source and use tests. Both the ¶5 and ¶6 use classifications
    override more general clay and shale categories. -/
inductive Mineral where
  | critical1 | domesticMetal2 | ironUS | oilShale | ores3 | coal
  | listed4 | brick5 | aggregate6 | other7 (ballast bidAgainst3 : Bool)
  | petroleum | naturalGas | timber | noPercentage
  deriving DecidableEq, Repr, ToJson, FromJson

def basicRate : Mineral → Nat
  | .critical1 => 2200
  | .domesticMetal2 | .ironUS | .oilShale => 1500
  | .ores3 => 1400
  | .coal | .listed4 => 1000
  | .brick5 => 750
  | .aggregate6 => 500
  | .other7 road bid => if road && !bid then 500 else 1400
  | _ => 0

def well (m : Mineral) := m == .petroleum || m == .naturalGas
def removed (m : Mineral) := well m || m == .coal || m == .oilShale

structure Fuel where
  domestic : Bool
  regulatedOrFixedContractGas : Bool
  geopressuredBrine : Bool
  eligibleIndependent : Bool
  specifiedRetailReceipts : Nat
  groupedRefineryBarrels : Nat
  daysInYear : Nat
  /-- After family attribution, marginal priority and gas equivalence,
      both figures in the same units. For regular gas use 6000 ft³/bbl. -/
  unitsUnderAllocatedQuota : Nat
  aggregateUnitsUsed : Nat
  annualAdjustedTaxableIncome : Nat
  deriving Repr, ToJson, FromJson

def fuelRate (m : Mineral) (f : Fuel) :=
  if !f.domestic then 0
  else if m == .naturalGas && f.regulatedOrFixedContractGas then 2200
  else if m == .naturalGas && f.geopressuredBrine then 1000
  else if f.eligibleIndependent && f.specifiedRetailReceipts ≤ 5000000 &&
     f.groupedRefineryBarrels ≤ 75000*f.daysInYear then 1500 else 0

def basicQuota (toGas marginalPriority : Nat) :=
  let available := 1000-marginalPriority
  (available-toGas,6000 * min available toGas)

structure Deposit where
  mineral : Mineral
  fuel? : Option Fuel
  adjustedMineralBasis : Nat
  costUnitsTaken : Nat
  recoverableIncludingTaken : Nat
  grossExtraction : Nat
  rentRoyaltyExpense : Nat
  eligibleTaxableFromDeposit : Nat
  corporate291 : Bool
  costAndInterestEstablished : Bool
  deriving Repr, ToJson, FromJson

def cost (q : Deposit) :=
  min q.adjustedMineralBasis (DRD.ratio q.costUnitsTaken q.recoverableIncludingTaken q.adjustedMineralBasis)
def rate (ca : Bool) (p : Deposit) :=
  if ca && removed p.mineral then 0
  else if well p.mineral then (p.fuel?.map (fuelRate p.mineral)).getD 0
  else basicRate p.mineral

structure Depleted where
  usedBP : Nat
  costDepletion : Nat
  percentagePotential : Nat
  excess65ToCarry : Nat
  reduced291 : Nat
  allowance : Nat
  excessOverBasis : Nat
  basisLeft : Nat
  deriving Repr, ToJson, DecidableEq

def allowance (ca : Bool) (s : Deposit) :=
  let per := rate ca s
  let amount := DRD.ratio per 10000 (s.grossExtraction-s.rentRoyaltyExpense)
  let limited := min amount (if well s.mineral then s.eligibleTaxableFromDeposit
      else DRD.ratio 50 100 s.eligibleTaxableFromDeposit)
  let special := well s.mineral && per == 1500
  let (value,next) := match s.fuel? with
    | none => (limited,0)
    | some f =>
      if special then
        let net := DRD.ratio f.unitsUnderAllocatedQuota f.aggregateUnitsUsed limited
        (net, net - DRD.ratio 65 100 f.annualAdjustedTaxableIncome)
      else (limited,0)
  let reduce := if s.corporate291 && (s.mineral == Mineral.coal || s.mineral == Mineral.ironUS)
    then DRD.ratio 20 100 (value-s.adjustedMineralBasis) else 0
  let base := cost s
  let allowed := max base (value-next-reduce)
  Depleted.mk per base value next reduce allowed (Alt.taxDepletion special allowed s.adjustedMineralBasis)
    (s.adjustedMineralBasis-allowed)

def verified (q : Deposit) :=
  q.costAndInterestEstablished && q.recoverableIncludingTaken ≥ q.costUnitsTaken &&
    q.recoverableIncludingTaken > 0 && well q.mineral == q.fuel?.isSome &&
    !q.fuel?.any (fun f => f.daysInYear != 365 || f.aggregateUnitsUsed == 0 ||
       f.unitsUnderAllocatedQuota > f.aggregateUnitsUsed ||
       f.unitsUnderAllocatedQuota > 365000*(if q.mineral == .naturalGas then 6000 else 1))

def mineralBasis : Article "US:612" := ⟨direct verified cost⟩
def mining : Article "US:613" := ⟨direct (fun x => verified x && !well x.mineral) (allowance false)⟩
def wells : Article "US:613A" := ⟨direct (fun x => verified x && well x.mineral) (allowance false)⟩
def california : Article "CA:17681" := ⟨direct verified (allowance true)⟩
def enterprise : Article "CA:24831" := ⟨california.rule⟩

theorem cost_preserved (p : Deposit) (h : removed p.mineral = true) :
    (allowance true p).allowance = cost p := by
  have r : rate true p = 0 := by simp [rate,h]
  cases hf:p.fuel? <;> simp [allowance,r,hf,DRD.ratio]

theorem quotas_conserve (g m : Nat) :
    let q := basicQuota g m
    6000*q.1+q.2 = 6000*(1000-m) := by simp only [basicQuota]; omega

structure Mine where
  deposit : Deposit
  totalNetBefore : Nat
  after1989 : Bool
  simpleCAllHereNoPaidTaxesOrOtherACE : Bool
  deriving Repr, ToJson, FromJson
structure Both where
  us : Depleted
  state : Depleted
  statePreference : Nat
  stateExtraACE : Int
  corporation : Corp.Both
  deriving Repr, ToJson

def oreSale (q : Mine) : Except String Both := do
  let p := q.deposit
  if !verified p || !p.corporate291 || !q.simpleCAllHereNoPaidTaxesOrOtherACE ||
    q.totalNetBefore > 50000000 || q.totalNetBefore < p.eligibleTaxableFromDeposit ||
    p.fuel?.any (fun f => f.annualAdjustedTaxableIncome != q.totalNetBefore) then
    throw "Check one asset, allocation, verified identical costs, economic interest, income limits, §291 and AMT/ACE assumptions"
  let u := allowance false p
  let c := allowance true p
  let ace := if q.after1989 then (c.allowance:Int)-c.excessOverBasis-c.costDepletion else 0
  let here := {Cases.company.state with
    amtAdjustmentAfterSourcing := c.excessOverBasis,aceDifferenceAfterSourcing := ace}
  let b := {Cases.company with
    operatingProfit := q.totalNetBefore, stateDeduction := .paidOrAccrued 0,state := here}
  let r ← Corp.calculate (Payout.gainCompany b (-(u.allowance:Int)) (-(c.allowance:Int)))
  return ⟨u,c,c.excessOverBasis,ace,r⟩

def mineralCase (iron : Bool) : Mine :=
  ⟨⟨if iron then .ironUS else .coal,none,100000,800,1000,2000000,0,500000,true,true⟩,
    500000,true,true⟩

def petroleumCase (retail : Nat) : Mine :=
  let o := Fuel.mk true false false true retail 0 365 365000 400000 1000000
  ⟨⟨.petroleum,some o,800000,400000,4000000,24000000,1000000,980000,true,true⟩,1000000,true,true⟩

theorem mineral_cases :
    (allowance true (mineralCase false).deposit).allowance = 80000 ∧
    (allowance false (mineralCase false).deposit).allowance = 180000 ∧
    (allowance true (mineralCase true).deposit).excessOverBasis = 120000 ∧
    (allowance false (petroleumCase 5000000).deposit).excess65ToCarry = 244250 := by decide +kernel

end TaxLaw.Extraction
