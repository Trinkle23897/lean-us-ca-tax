import TaxLaw.Incorporator

namespace TaxLaw.Reorg
open Lean

structure CapitalInput where
  taken : Incorporator
  obligations : Assumed
  usCost : Nat
  stateCost : Nat
  marketValue : Nat
  jointElection : Bool
  wages : Nat
  company : Corp.Corporation2025
  laterSoldFor : Option Nat
  /-- Fully priced transfer of one domestic long-term investment
      asset. All loan amounts reduce basis. Both parties taxed;
      other parties confer no shifting of value, no planned sale
      defeating control and no different general nonrecognition. -/
  assetControlBothElectionsAndOutsideRecognizedConfirmed : Bool
  deriving Repr, FromJson, ToJson

structure Consequence where
  applies351 : Bool
  bootTaxed : Nat
  excessDebt : Nat
  recognized : Nat
  cost : Result
  saleGain : Nat
  deriving DecidableEq, Repr, ToJson

def formation (x : CapitalInput) (basis : Nat) : Consequence :=
  let k := x.taken
  let accepted := reaches k
  let extra := boot k
  let debt := liability x.obligations
  let nonLoss := x.marketValue-basis
  let (asCash,over) := excessDebt x.obligations basis
  let part := if accepted then min nonLoss (extra+asCash) else 0
  let excess := if accepted then over else 0
  let use := if accepted then part+excess else nonLoss
  let stock := goodStock k
  let costs := if accepted then
      limitLoss ⟨replacementCost basis extra debt use 0 0 stock false,stock,
         basis+min part extra,part-min part extra+excess,x.marketValue,false,x.jointElection⟩
    else Result.mk stock x.marketValue
  ⟨accepted,part,excess,use,costs,(x.laterSoldFor.map (·-costs.asset)).getD 0⟩

structure Two where
  moneyLike : Nat
  badPreferredBasis : Nat
  federal : Consequence
  state : Consequence
  owner : Personal.Output
  company : Corp.Both
  deriving Repr, ToJson

def exchange (x : CapitalInput) : Except String Two := do
  let k := x.taken
  let l := x.obligations
  let total := goodStock k+boot k+liability l
  if !x.assetControlBothElectionsAndOutsideRecognizedConfirmed ||
      !Payout.commonC x.company || !k.contributionRecognizedAsProperty ||
      k.investmentCompanyDiversificationOrBankruptcyException ||
      total != x.marketValue || total == 0 || k.allTransferorsVoteAfter > 10000 ||
      k.shareFractionEachOtherClass.any (· > 10000) ||
      l.paymentDeductibleOr736a != 0 || l.deductibleThatCreatedBasis != 0 ||
      x.wages < 60000 || (!reaches k && max x.usCost x.stateCost > total) then
    throw "Review control, costs, debt assumption, investment, loss, transfers, valuations, elections and sale"
  let a := formation x x.usCost
  let b := formation x x.stateCost
  if x.laterSoldFor.any (· < max a.cost.asset b.cost.asset) then
    throw "Recompute net capital losses and prior-year carrybacks"
  let owner ← Personal.calculate (Payout.ordinaryOwner x.wages true a.recognized
    ((b.recognized:Int)-a.recognized))
  let company ← Corp.calculate (Payout.gainCompany x.company a.saleGain b.saleGain)
  return ⟨boot k,badStock k,a,b,owner,company⟩

def founder (control : Nat) (debt := 0) (cash := 0) (cost := 100000) (elect := false) : CapitalInput :=
  ⟨⟨control,[],true,false,250000-debt-cash,none,cash⟩,⟨debt,0,0,0,0,0,false⟩,cost,cost,
     250000,elect,120000,Cases.company,some 320000,true⟩

theorem dual_loss :
    (formation (founder 8000 0 0 300000) 300000).cost = ⟨300000,250000⟩ ∧
    (formation (founder 8000 0 0 300000 true) 300000).cost = ⟨250000,300000⟩ := by decide +kernel

theorem liability_and_cash :
    (formation (founder 8000 130000 20000) 100000) =
      ⟨true,20000,30000,50000,⟨0,150000⟩,170000⟩ := by decide +kernel

end TaxLaw.Reorg
