import TaxLaw.TraderReturn

namespace TaxLaw.Markets
open Lean SourceReading
open California (Date)

inductive Offset where
  | shortIdentical | oppositeSwap | fixedDeliver | acquireAgainstShortOrOffset | prescribedEquivalent | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson

structure Protection where
  opened : Date
  closed : Option Date
  continuousHoldingThrough : Date
  otherRiskReduction60Days : Bool
  deriving Repr, ToJson, FromJson

-- §1259(c)(3). The day of closing is day one of the 60 days.
def kept (p : Protection) :=
  p.closed.any (fun c =>
     c.stamp ≤ 20260130 && p.continuousHoldingThrough.stamp ≥ (California.Statute.plusDays 59 c).stamp) &&
   !p.otherRiskReduction60Days
def validProtection (p : Protection) :=
  p.opened.valid2025 && p.continuousHoldingThrough.valid &&
    p.continuousHoldingThrough.stamp ≥ p.opened.stamp &&
    p.closed.all (fun t => t.valid && t.stamp ≥ p.opened.stamp)

structure Hedge where
  stockDebtOrPartnership : Bool
  qualifiedStraightDebtOrHedge : Bool
  markedToMarket : Bool
  samePersonOrAttributed : Bool
  offsetKind : Offset
  protection : Protection
  unmarketableSoleSaleContractSettled : Option Date
  spot : Nat
  acquired : Date
  deriving Repr, ToJson, FromJson

def usuallySale (q : Hedge) :=
  q.stockDebtOrPartnership && !q.qualifiedStraightDebtOrHedge && !q.markedToMarket &&
    q.samePersonOrAttributed && q.offsetKind != .unrelated
def exceptSale (q : Hedge) :=
  kept q.protection || q.unmarketableSoleSaleContractSettled.any (ISO.within q.protection.opened 12)
def triggered (q : Hedge) := usuallySale q && !exceptSale q
structure SaleEffect where
  constructiveGain : Nat
  newCost : Nat
  beginPeriod : Date
  income : Entry
  deriving DecidableEq, Repr, ToJson

def protectLot (x : Hedge) (basis : Nat) : SaleEffect :=
  let gains := if triggered x then x.spot-basis else 0
  let day := x.protection.opened
  ⟨gains,basis+gains,if gains > 0 then day else x.acquired,
    categorized (laterYear x.acquired day) gains⟩
def constructed : Article "US:1259" :=
  ⟨direct (fun x : Hedge × Nat => usuallySale x.1 && x.1.spot > x.2)
    (fun x => protectLot x.1 x.2)⟩
theorem future_gain (x : Hedge) (b received : Nat) :
    let y := protectLot x b
    (y.constructiveGain:Int) + ((received:Int)-y.newCost) = received-(b:Int) ∧
    (exceptSale x → y.newCost = b ∧ y.beginPeriod = x.acquired) := by
  simp only [protectLot,triggered]; grind

structure ProtectedLot where
  before : Personal.Input
  stock : Hedge
  prior : Four Nat
  pastAllRelevantDatesOneCapitalLotAndAllOffsetEffectsAccounted : Bool
  deriving Repr, ToJson, FromJson
structure Held where
  qualifiesClosedTransaction : Bool
  endOfRiskPeriod : Option Date
  sets : Four SaleEffect
  owner : Personal.Output
  deriving Repr, ToJson
def hedged (x : ProtectedLot) : Except String Held := do
  let h := x.stock
  let p := h.protection
  if !x.pastAllRelevantDatesOneCapitalLotAndAllOffsetEffectsAccounted ||
      !validProtection p || !possible h.acquired p.opened ||
      !h.unmarketableSoleSaleContractSettled.all (fun d => possible p.opened d && h.offsetKind == .fixedDeliver) ||
      !usuallySale h then
    throw "Establish one appreciated stock position, counterparty, substantially identical security and all 60-day risk facts. Resolve replacement hedges, actual offset P&L and other transactions first."
  let sets := x.prior.map (protectLot h)
  let r ← passive x.before (sets.map SaleEffect.income)
  return ⟨kept p,p.closed.map (California.Statute.plusDays 59),sets,r⟩

def lockShares (day : Nat) (otherRisk := false) : ProtectedLot :=
  let hold := Protection.mk ⟨2025,12,4⟩ (some ⟨2026,1,day⟩) ⟨2026,4,1⟩ otherRisk
  let h := Hedge.mk true false false true .shortIdentical hold none 230000 ⟨2021,3,9⟩
  ⟨pay 120000,h,⟨40000,140000,50000,140000⟩,true⟩
end TaxLaw.Markets
