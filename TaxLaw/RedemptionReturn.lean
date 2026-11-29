import TaxLaw.StockAttribution

namespace TaxLaw.Payout
open Lean

structure Constructive where
  otherShares : Nat
  path : List Link
  deriving Repr, ToJson, FromJson

def quantity (k : Constructive) : Nat :=
  let t := walk .direct k.path
  k.otherShares*t.1/t.2

def precise (k : Constructive) :=
  let t := walk .direct k.path
  k.path.all linkOK && !k.path.isEmpty && t.2 > 0 && k.otherShares*t.1%t.2 == 0

def omittable (k : Constructive) :=
  k.path.any (fun x => direction x == .relative)

structure Buyback where
  before : Holding
  redeemed : Nat
  attributionUnchanged : List Constructive
  votePlanFailure : Bool
  independentlyDissimilar : Option Bool
  waiver : Waiver
  proceeds : Nat
  redeemedLotBasis : Nat
  earningsAvailable : Nat
  holding : Taxable.Holding
  wages : Nat
  /-- Single common stock, only this holder redeemed. All paths
      supplied, no duplications or changing attribution, option
      priority and waivable family paths separately confirmed.
      No §303, §304, §306, §267 loss, contraction or special status.
      Same state basis and treatment, regular domestic issuer. -/
  allOwnershipAndIndependentStatusReviewed : Bool
  deriving Repr, ToJson, FromJson

def aggregate (x : Buyback) (skipKin : Bool) :=
  ((x.attributionUnchanged.filter (fun k => !(skipKin && omittable k))).map quantity).sum

def redemption (x : Buyback) : Redemption :=
  let first := {x.before with owned := x.before.owned+aggregate x false}
  let last := Holding.mk (first.owned-x.redeemed) (first.outstanding-x.redeemed)
  ⟨x.independentlyDissimilar.getD false,⟨first,last,first,last,x.votePlanFailure⟩,
   x.before.owned == x.redeemed && aggregate x true == 0, aggregate x false != 0,
   x.waiver,true,false,false,false,false⟩

structure RedemptionResult where
  before : Nat × Nat
  after : Nat × Nat
  disproportionate : Bool
  reliesOnWaiver : Bool
  reopenedAfterAcquisition : Bool
  sold : Bool
  gain : Nat
  dividend : Nat
  preferential : Nat
  basisToReassign : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def reacquire (x : Buyback) : Except String RedemptionResult := do
  let r := redemption x
  let c := r.control
  let p := x.holding
  if !x.allOwnershipAndIndependentStatusReviewed || x.redeemed == 0 || x.redeemed > x.before.owned ||
      x.redeemed ≥ x.before.outstanding || !x.attributionUnchanged.all precise ||
      x.before.owned+(x.attributionUnchanged.map Constructive.otherShares).sum > x.before.outstanding ||
      x.proceeds < x.redeemedLotBasis || x.wages < 60000 ||
      (!exchange r && x.earningsAvailable < x.proceeds) ||
      (x.independentlyDissimilar.isNone && (!exchange r || relyOnWaiver r)) ||
      !p.soldOrHeldThrough.valid2025 || !(ISO.afterMonths p.bought 12).valid ||
      !p.riskReduced.isEmpty || p.preferredPeriodDays.isSome then
    throw "Review ownership after redemption, §§301–303, basis, waiver, related-party and dividend characterization"
  let gain := if exchange r then x.proceeds-x.redeemedLotBasis else 0
  let div := if exchange r then 0 else x.proceeds
  let y := ordinaryOwner x.wages ((ISO.afterMonths p.bought 12).stamp < p.soldOrHeldThrough.stamp) gain 0
  let item : Taxable.Dividend := ⟨⟨true,false,false,false,false,false⟩,p,div,div,false,0⟩
  let t ← Taxable.dividendReturn ⟨y,item,true⟩
  return ⟨(c.voteBefore.owned,c.voteBefore.outstanding),(c.voteAfter.owned,c.voteAfter.outstanding),
    disproportionate c,relyOnWaiver r,reopened r,exchange r,gain,div,t.qualifiedDividend,
    if exchange r then 0 else x.redeemedLotBasis,t.owner⟩

def redemptionTest (kin : Relation) (notice : Bool := false) (reacquired : Bool := false) : Buyback :=
  ⟨⟨30,100⟩,30,[⟨70,[.byRelative kin]⟩],false,some false,
   ⟨true,notice,false,false,reacquired,true⟩,90000,45000,100000,
   ⟨⟨2023,1,1⟩,⟨2025,7,1⟩,⟨2025,7,1⟩,none,[]⟩,120000,true⟩

theorem three_events :
    exchange (redemption (redemptionTest .parent)) = false ∧
    exchange (redemption (redemptionTest .parent true)) = true ∧
    reopened (redemption (redemptionTest .parent true true)) = true ∧
    exchange (redemption (redemptionTest .other)) = true := by decide +kernel

end TaxLaw.Payout
