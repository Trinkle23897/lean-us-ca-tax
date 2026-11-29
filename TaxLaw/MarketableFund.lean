import TaxLaw.ElectingFund
namespace TaxLaw.Markets
open Lean SourceReading
open California (Date)

-- Actual disposal and year-end valuation have different loss results.
structure PFMark where
  federalBasis : Nat
  stateBasis : Nat
  unreversed : Nat
  deriving DecidableEq, Repr, ToJson
structure MarkResult where
  closing : Option PFMark
  us : Entry
  ca : Entry
  deriving DecidableEq, Repr, ToJson
def deductMark (b : PFMark) (value : Nat) := min (b.federalBasis-value) b.unreversed
def moveBasis (b : PFMark) (v : Nat) : PFMark :=
  let a := v-b.federalBasis
  let t := deductMark b v
  ⟨b.federalBasis+a-t,b.stateBasis,b.unreversed+a-t⟩
def markEntry (b : PFMark) (value : Nat) (sold longTerm : Bool) : MarkResult :=
  let held := moveBasis b value
  let ordinary := (held.federalBasis:Int)-b.federalBasis
  if sold then
    ⟨none, {categorized longTerm ((value:Int)-held.federalBasis) with ordinary},
           categorized longTerm ((value:Int)-b.stateBasis)⟩
  else ⟨some held,{ordinary},{}⟩
structure TradedQ where
  usHolderEffectiveElectionEligibleMarket : Bool
  firstNeeds1291 : Bool
  mark : PFMark
  proceedsOrMarket : Nat
  sold : Bool
  longTerm : Bool
def resultQ (p : TradedQ) := markEntry p.mark p.proceedsOrMarket p.sold p.longTerm
def marketableElection : Article "US:1296" :=
  ⟨checked TradedQ.usHolderEffectiveElectionEligibleMarket TradedQ.firstNeeds1291
      (fun q => some (resultQ q)) (fun _ => none)
      (fun q => if q.firstNeeds1291 then none else some (resultQ q)) (by intros; rfl)⟩
theorem mark_spread (b : PFMark) (v : Nat) :
    (moveBasis b v).stateBasis = b.stateBasis ∧
    ((moveBasis b v).federalBasis:Int)-(moveBasis b v).unreversed = (b.federalBasis:Int)-b.unreversed := by
  refine ⟨rfl,?_⟩
  simp only [moveBasis,deductMark]; omega
theorem sold_once (b : PFMark) (v : Nat) (lt : Bool) :
    (markEntry b v true lt).us.net = (v:Int)-b.federalBasis ∧
    (markEntry b v true lt).ca.net = (v:Int)-b.stateBasis := by
  cases lt <;> simp [markEntry,Entry.net,categorized] <;> omega
def throughMarks (original : Nat) (values : List Nat) :=
  values.foldl moveBasis ⟨original,original,0⟩
theorem spread_history (b : PFMark) (vs : List Nat) (e : b.federalBasis = b.stateBasis+b.unreversed) :
    let f := vs.foldl moveBasis b
    f.federalBasis = f.stateBasis+f.unreversed := by
  induction vs generalizing b with
  | nil => exact e
  | cons v rest ih =>
    apply ih (moveBasis b v)
    have := mark_spread b v; omega

structure FundTrade where
  person : Personal.Input
  tests : FundHistory
  bought : Date
  cost : Nat
  yearEndMarksSincePurchase : List Nat
  soldOn : Option Date
  closingValueOrPrice : Nat
  eligibleMarketEffectiveFirstYearElectionNoOtherAdjustments : Bool
  deriving Repr, ToJson, FromJson
structure TradeTax where
  opening : PFMark
  recognized : MarkResult
  owner : Personal.Output
  deriving Repr, ToJson
def electMark (m : FundTrade) : Except String TradeTax := do
  let last := m.soldOn.getD ⟨2025,12,31⟩
  if !m.eligibleMarketEffectiveFirstYearElectionNoOtherAdjustments || !last.valid2025 ||
      !possible m.bought last || !m.tests.current.publiclyTraded ||
      m.tests.current.controlled || fundNow m.tests != some true ||
      m.yearEndMarksSincePurchase.length != 2025-m.bought.year then
    throw "One direct lot under an effective first-year §1296 election. Verify continuous PFIC and market status, all prior valuations, common AMT, no other sale, dividend, FTC or transfer."
  let start := throughMarks m.cost m.yearEndMarksSincePurchase
  let p := markEntry start m.closingValueOrPrice m.soldOn.isSome (laterYear m.bought last)
  return ⟨start,p,← passive m.person (dual p.us p.ca)⟩

def worldFund (price : Nat) (sold := true) : FundTrade :=
  ⟨pay 204000,ordinaryTest 70 50,⟨2023,8,4⟩,100000,[155000,134000],
    if sold then some ⟨2025,10,6⟩ else none,price,true⟩
theorem opposite_signs :
    let e := markEntry (throughMarks 100000 [155000,134000]) 114000 true true
    e.ca.capital.long = 14000 ∧ e.us.ordinary = -20000 := by decide +kernel
end TaxLaw.Markets
