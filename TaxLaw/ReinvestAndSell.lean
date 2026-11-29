import TaxLaw.ReplacementGain
import TaxLaw.GainsLedger
namespace TaxLaw.Norms
open Lean
open Markets
/-- One direct purchase. Actual holding of the original exceeded a
    year. Even adding the two intervals stays below five years.
    The replacement, a capital asset, is resold later in 2025.
    Its issuer and purchase meet §1045 for the first six months.
    The second sale does not itself elect a deferral. -/
structure CashRound where
  original : QSBS.Stock
  proceeds : Nat
  replacement : Roll.Replacement
  dateClosed : Date
  saleNet : Nat
  elected : Bool
  wages : Nat
  unadjustedCostAndAllClocksVerified : Bool
  deriving ToJson,FromJson,Repr

def turnover (o : Roll.Result) (b : Roll.LotBasis) (value : Nat) :=
  let tack := inheritedTime b.deferred .capitalTerm == .includePeriod
  let us := (categorized true o.federalGain).plus (categorized tack ((value:Int)-b.federalBasis))
  let ca := (categorized true o.californiaGain).plus (categorized false ((value:Int)-b.stateBasis))
  dual us ca

theorem same_gain_new_character (o : Roll.Result) (b : Roll.LotBasis) (price : Nat)
    (all : o.federalGain+b.deferred=o.californiaGain) (reduced : b.federalBasis+b.deferred=b.stateBasis) :
    let t := turnover o b price
    t.federal.net = t.california.net ∧
    t.california.capital.short = (price:Int)-b.stateBasis ∧
    (0 < b.deferred → t.federal.capital.short = 0) := by
  have p := property_clock b.deferred .capitalTerm
  simp [turnover,categorized,dual,Entry.plus,Entry.net];grind

structure RoundResult where
  first : Roll.Result
  replacementFederalBasis : Nat
  replacementStateBasis : Nat
  replacementIncludesFormerPeriod : Bool
  recognized : Four Entry
  personal : Personal.Output
  deriving ToJson,Repr

def roundTrip (x : CashRound) : Except String RoundResult := do
  let o := x.original
  let d := x.replacement.date
  if !x.unadjustedCostAndAllClocksVerified || o.acquisition != .money ||
      o.issueBasisForLimit + o.gain != x.proceeds ||
      !d.valid2025 || d.stamp ≤ o.sold.stamp || d.stamp > 20250704 ||
      !x.dateClosed.valid2025 || !(ISO.afterMonths d 6).valid ||
      x.dateClosed.stamp ≤ (ISO.afterMonths d 6).stamp ||
      x.dateClosed.stamp ≥ o.issued.stamp+50000 || x.saleNet < x.replacement.cost then
    throw "Verify the actual periods, direct capital sales and cost with no basis changes, additional exclusions or rollovers"
  let q ← Roll.calculate ⟨o,x.proceeds,x.elected,true,[x.replacement]⟩
  if !q.longTerm then throw "Establish original holding over one year"
  let [b] := q.bases | throw "A single replacement is required"
  let z := turnover q b x.saleNet
  return ⟨q,b.federalBasis,b.stateBasis,inheritedTime b.deferred .capitalTerm == .includePeriod,
          z,← passive (pay x.wages) z⟩
def soldAgain (d : Nat) (elect := true) : CashRound :=
  let stock := {Cases.startup ⟨2021,5,3⟩ with
    sold := ⟨2025,2,3⟩,gain := 60000,
    issueBasisForLimit := 40000,groupImmediatelyAfter := 1040000}
  ⟨stock,100000,⟨⟨2025,4,d⟩,100000,0,some true⟩,⟨2025,12,15⟩,125000,elect,170000,true⟩
end TaxLaw.Norms
