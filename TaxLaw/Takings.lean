import TaxLaw.AffordableHousing

namespace TaxLaw.Disposition
open Lean

/-! One 2025 taking of a California resident's long-held investment
    land. There is no expense, debt, §1231 lookback, other positive
    conversion gain, disaster election, or special basis layer. -/
structure Taking where
  before : Personal.Input
  acquired : Date
  disposed : Date
  replacement : Date
  relatedSeller : Bool
  obtainedFromUnrelated : Option Date
  elected : Bool
  gross : Nat
  basis : Nat
  cost : Nat
  verifiedCashTakingLikeLandInvestmentLongGainBothReturnsAndOnlyTransaction : Bool
  deriving ToJson, FromJson, Repr

structure Replaced where
  deadline : Nat
  relatedBar : Bool
  trace : ReplacementResult
  replacementBasis : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def taken (x : Taking) : Except String Replaced := do
  let b := x.before.base
  if !x.verifiedCashTakingLikeLandInvestmentLongGainBothReturnsAndOnlyTransaction ||
      b.california.residence.source?.isSome || x.before.child.isSome ||
      b.household.longTermGains != 0 || b.california.adjustments.otherAdditions != 0 ||
      x.before.rollover?.isSome || !x.acquired.valid || !(ISO.afterMonths x.acquired 12).valid ||
      (ISO.afterMonths x.acquired 12).stamp ≥ x.disposed.stamp || x.basis > x.gross ||
      !x.disposed.valid2025 || !x.replacement.valid || x.replacement.stamp < x.disposed.stamp ||
      x.obtainedFromUnrelated.any (fun d => !x.relatedSeller || !d.valid || d.stamp > x.replacement.stamp) then
    throw "Need a positive-gain 2025 taking of investment land, no other conversions or adjustments and verified dates"
  let cv : Conversion := ⟨.seizedOrRequisitionOrCondemnationIncludingThreat,x.disposed,none,
    ⟨2025,12,31⟩,none,false,false,true⟩
  let interval := conversionWindow false cv
  let gain := x.gross-x.basis
  let k : Kin := ⟨false,0,gain,x.relatedSeller,x.obtainedFromUnrelated.any
    (fun d => interval.1 ≤ d.stamp && d.stamp ≤ interval.2)⟩
  let purchase : Bought := ⟨x.replacement,x.cost,true,false,false,false,0,0,true,false,none,false,k⟩
  let y := moneyTerms false ⟨cv,x.gross,gain,x.elected,[purchase]⟩
  let h := {b.household with longTermGains := y.recognized}
  let u ← Personal.calculate {x.before with base := {b with household := h}}
  return ⟨interval.2,forbidden k,y,x.cost-y.deferred,u⟩

def takingCase (i : Nat) : Taking :=
  ⟨Cases.baseline,⟨2012,7,31⟩,⟨2025,1,2⟩,⟨2025,6,2⟩,true,
    if i == 2 then some ⟨2025,2,13⟩ else none,true,300000,if i == 0 then 200000 else 199999,300000,true⟩

end TaxLaw.Disposition
