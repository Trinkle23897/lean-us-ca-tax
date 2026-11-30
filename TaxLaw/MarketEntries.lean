import TaxLaw.TimeValue
import TaxLaw.ReadingEveryParagraph

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Markets (Entry Four)

inductive TradeEffect where
  | amount (dollars : Int)
  | ratio (numerator : Int) (denominator : Nat)
  | units (count : Nat)
  | day (d : California.Date)
  | income (e : Entry)
  | applies (rule : String)
  | review (question : String)
  deriving Repr, DecidableEq, ToJson

abbrev TradeRows := List (List (Norm TradeEffect))
def valueIf (b : Bool) (v : Int) := clause b False (TradeEffect.amount v)
def ratioIf (b : Bool) (v : Int) (d : Nat) := clause b (d = 0) (TradeEffect.ratio v d)
def countIf (b : Bool) (n : Nat) := clause b False (TradeEffect.units n)
def dateIf (b : Bool) (d : California.Date) := clause b False (TradeEffect.day d)
def traceIf (b : Bool) (s : String) := clause b False (TradeEffect.applies s)
def checkIf (b : Bool) (s : String) := clause b False (TradeEffect.review s)
def impactIf (b : Bool) (e : Entry) := clause b False (TradeEffect.income e)

structure TaxedPositions where
  recognized : Four Entry
  usTaxable : Int
  caTaxable : Int
  usNet : Int
  caNet : Int
  jointNet : Int
  deriving Repr, DecidableEq, ToJson

def positionReturn (income : Four Entry) (result : Personal.Output) : TaxedPositions :=
  let us := result.federal.line
  let ca := result.california
  ⟨income,us.taxableIncome,ca.source.taxable,us.netTax,ca.netTax,result.netTax⟩

def passivePositions (base : Personal.Input) (income : Four Entry) : Option TaxedPositions :=
  (Markets.passive base income).toOption.map (positionReturn income)

def priceFour {α β : Type} (facts : Four α) (price : α → Option β) : Option (Four β) := do
  return ⟨← price facts.federal,← price facts.form6251,← price facts.california,← price facts.scheduleP⟩

end TaxLaw.BusinessCreditsLaw
