import TaxLaw.PartnershipLookThrough
namespace TaxLaw.PersonalLaw
open Lean
open TaxCode.Individual
open California (Date)

structure DirectSale where
  kind : Asset
  bought : Date
  dispose : Date
  adjustedCost : Nat
  netProceeds : Nat
  wages : Nat
  /-- Single CA resident. One taxable cash investment held
      continuously. Equal federal, state and AMT bases. Excludes
      inventory, personal loss, wash sales and payment deferral. -/
  investmentTaxabilityConfirmed : Bool
  deriving ToJson, FromJson, Repr

def DirectSale.long (s : DirectSale) :=
  decide ((ISO.afterMonths s.bought 12).stamp < s.dispose.stamp)

def DirectSale.gain (s : DirectSale) := (s.netProceeds:Int)-s.adjustedCost

def aggregates (w : Nat) (ordinary st lt at28 : Int) (gain1250 : Nat) : Personal.Input :=
  let cls : Personal.Classes := ⟨at28, gain1250⟩
  let h := {California.Examples.worker with
     wages := w,otherIncome := ordinary,shortTermGains := st,longTermGains := lt}
  {base := {California.Examples.owner with
     household := h, federalItemize := some false,californiaItemize := some false},
   classes := cls, alternativeClasses := cls}

def lot (s : DirectSale) :=
  aggregates s.wages 0 (if s.long then 0 else s.gain) (if s.long then s.gain else 0)
    (to28 s.kind true s.long s.gain) 0

structure DirectTax where
  longTerm : Bool
  specialOnScheduleD : Int
  owner : Personal.Output
  deriving ToJson, Repr

def sellAsset (s : DirectSale) : Except String DirectTax := do
  if !s.investmentTaxabilityConfirmed || !s.bought.valid || s.bought.stamp > s.dispose.stamp ||
    !s.dispose.valid2025 || s.wages < 80000 then
    throw "Check acquisition, recognized investment sale in 2025 and common regular and AMT amounts"
  let x := lot s
  return ⟨s.long,x.classes.collectiblesLessLongLossCarry,← Personal.calculate x⟩

-- Gain is taxed just once. The collectible class adjusts only the
-- worksheet ceilings and cannot create a second taxable gain.
theorem one_gain (s : DirectSale) :
    let p := lot s
    p.base.household.shortTermGains + p.base.household.longTermGains = s.gain ∧
    p.classes = p.alternativeClasses ∧
    (p.classes.collectiblesLessLongLossCarry ≠ 0 ↔
       s.gain ≠ 0 ∧ collectible s.kind ∧ (ISO.afterMonths s.bought 12).stamp < s.dispose.stamp) := by
  simp only [lot,aggregates,to28,DirectSale.long]
  grind

structure TransferInput where
  facts : Transfer
  wages : Nat
  allocationsHoldingAndCAConfirmed : Bool
  deriving ToJson, FromJson, Repr

structure TransferTax where
  split : Separation
  owner : Personal.Output
  deriving ToJson, Repr

def receipt (s : TransferInput) : Personal.Input :=
  let r := splitInterest s.facts
  aggregates s.wages r.ordinary r.short r.long r.collectibleGain r.gain1250

def sellInterest (s : TransferInput) : Except String TransferTax := do
  let r := splitInterest s.facts
  if !s.allocationsHoldingAndCAConfirmed || !enabled s.facts ||
     (s.facts.entity != .partnership && s.facts.allocated1250 > 0) ||
     -- One source, no deferral, passive suspension, loss offset
     -- to the 1250 category or NIIT special pass-through rule.
     (r.gain1250 > 0 && (r.short < 0 || r.ordinary < 0 || r.residualLong < 0)) ||
     (s.wages:Int) + min 0 r.ordinary < 80000 ||
     (s.wages:Int) + max 0 r.ordinary + max 0 r.short + max 0 r.long > 195000 then
    throw "Review recognition, ordinary income, look-through allocations, NIIT or depreciation netting"
  return ⟨r,← Personal.calculate (receipt s)⟩

theorem gross_return (s : TransferInput) :
    let g := (receipt s).base.household
    g.shortTermGains + g.longTermGains + g.otherIncome = s.facts.recognizedBeforeOrdinary ∧
      (receipt s).classes.collectiblesLessLongLossCarry = (splitInterest s.facts).collectibleGain := by
  simp only [receipt,aggregates,splitInterest,and_true]; omega

def sale (other : Bool) (day : Nat) : DirectSale :=
  ⟨if other then .other else .coin (.gold5112a 7),
    ⟨2024,7,1⟩,⟨2025,7,day⟩,20000,30000,420000,true⟩

def exampleInterest (n : Nat) : TransferInput :=
  let a := if n=4 then antiques else if n=5 then splitHolding else equalPartner (n == 2) (n == 3)
  ⟨a,100000,true⟩
end TaxLaw.PersonalLaw
