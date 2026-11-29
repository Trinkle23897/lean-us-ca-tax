import TaxLaw.PartnerAssets

namespace TaxLaw.FirmPartner
open Lean SourceReading
open California (Date)

structure Securities where
  marketed : Bool
  contributedNonmarketAtAcquisitionOrInvestmentException : Bool
  saleShareBefore : Nat
  saleShareAfter : Nat
  deriving Repr, ToJson, FromJson

def deemedCash (value : Nat) (s : Securities) :=
  if !s.marketed || s.contributedNonmarketAtAcquisitionOrInvestmentException then 0
  else value - (s.saleShareBefore-s.saleShareAfter)

inductive TypeHeld where | receivable | inventory | none | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Delivery where
  kind : TypeHeld
  security : Option Securities
  cashIncludingNet752 : Nat
  insideAfter732d : Nat
  outsideCost : Nat
  fmv : Nat
  currentPrecontributionGain : Nat
  returnOfOwnPropertyIncludingTraceTest : Bool
  completeLiquidation : Bool
  untaxedLowerTierInterest : Bool
  election754 : Bool
  securitization : Bool
  /-- One asset after §736 and §751 exchanges, no basis
      exceptions, prior gains and §737 values established. -/
  classificationExemptionsAndTierChecked : Bool
  deriving Repr, ToJson, FromJson

def preGain (x : Delivery) :=
  if x.returnOfOwnPropertyIncludingTraceTest then 0
  else min x.currentPrecontributionGain (x.fmv-(x.outsideCost-x.cashIncludingNet752))

def retainedGain : Article "US:737" := ⟨direct (fun x : Delivery => x.security.isNone &&
  x.classificationExemptionsAndTierChecked) preGain⟩

def allotted (x : Delivery) (available : Nat) :=
  if x.kind == .none then 0
  else if x.completeLiquidation && x.kind == .other then available
  else min available x.insideAfter732d

structure ReturnOfCapital where
  cashGain : Nat
  marketableTreatedAsCash : Nat
  extraSecuritiesGain : Nat
  securitiesOrdinary : Nat
  separate737Gain : Nat
  liquidationLoss : Nat
  basisIgnoringSecuritiesRule : Nat
  distributedCost : Nat
  interestLeft : Nat
  deriving Repr, DecidableEq, ToJson

def release (x : Delivery) :=
  let gain := x.cashIncludingNet752-x.outsideCost
  let amount := (x.security.map (deemedCash x.fmv)).getD 0
  let extra := amount-(x.outsideCost-x.cashIncludingNet752)
  let pre := preGain x
  let after := x.outsideCost-x.cashIncludingNet752+pre
  let cost := allotted x after
  let last := after-cost
  ReturnOfCapital.mk gain amount extra (if x.kind == .other then 0 else extra) pre
    (if x.completeLiquidation then last else 0) cost (cost+extra)
    (if x.completeLiquidation then 0 else last)

def validDelivery (x : Delivery) := x.classificationExemptionsAndTierChecked &&
    (x.kind != .none || (x.security.isNone && x.fmv+x.insideAfter732d == 0)) &&
    (x.security.isNone || (x.currentPrecontributionGain == 0 && x.kind == .other)) &&
    (x.currentPrecontributionGain == 0 || x.kind == .other)

def withdrawal : Article "US:731" := ⟨direct validDelivery release⟩
def delivered : Article "US:732" := ⟨direct validDelivery (fun x => (release x).distributedCost)⟩
def remaining : Article "US:733" := ⟨direct (fun x => validDelivery x && !x.completeLiquidation)
  (fun x => (release x).interestLeft)⟩

theorem partition (x : Delivery) :
    let r := release x
    x.outsideCost+r.cashGain+r.extraSecuritiesGain+r.separate737Gain =
      x.cashIncludingNet752+r.distributedCost+r.interestLeft+r.liquidationLoss ∧
    (x.kind = .other → r.liquidationLoss = 0) := by
  simp only [release,allotted]; grind

def election754 (previous newAuthorized revokedWithConsent : Bool) :=
  newAuthorized || (previous && !revokedWithConsent)

def bothEvents : Article "US:754" := ⟨direct (fun _ => true)
  (fun e : Bool × Bool × Bool => election754 e.1 e.2.1 e.2.2)⟩

structure Adjustment where
  requiredAbsentElection : Bool
  increasesCommonBasis : Nat
  reducesCommonBasis : Nat
  deriving DecidableEq, Repr, ToJson

def adjustAfter (x : Delivery) :=
  let q := release x
  let basis := q.basisIgnoringSecuritiesRule
  let increase := q.cashGain + (if x.untaxedLowerTierInterest then 0 else x.insideAfter732d-basis)
  let reduction := q.liquidationLoss+(if x.completeLiquidation then basis-x.insideAfter732d else 0)
  let mandatory := !x.securitization && reduction > 250000
  if x.election754 || mandatory then Adjustment.mk mandatory increase reduction
  else Adjustment.mk false 0 0

def commonCost : Article "US:734" := ⟨direct validDelivery adjustAfter⟩

theorem securities_special (x : Delivery) :
    (release x).interestLeft = (release {x with security := none}).interestLeft ∧
    adjustAfter x = adjustAfter {x with security := none} := by constructor <;> rfl

structure Effects where
  investor : ReturnOfCapital
  partnership : Adjustment
  retainedContributionStepUp : Nat
  deriving DecidableEq, Repr, ToJson

def cashOut (x : Delivery) : Except String Effects := do
  if !validDelivery x then
    throw "Exclude overlapping securities and preferred distribution rules, §751, more than one asset and unsupported elections"
  return ⟨release x,adjustAfter x,preGain x⟩

def withdrawalCase (large : Bool) (liquidate := false) : Delivery :=
  ⟨.other,none,4000,if large then 20000 else 8000,if large then 30000 else 10000,
    30000,0,false,liquidate,false,true,false,true⟩

def expensive (one : Nat) : Delivery :=
  {withdrawalCase true true with outsideCost := 274000+one,election754 := false}
def market (exception : Bool) : Delivery :=
  {withdrawalCase false with security := some ⟨true,exception,5200,1000⟩}

theorem two_distributions :
    (release (withdrawalCase true)).distributedCost = 20000 ∧
    (release (withdrawalCase false)).distributedCost = 6000 ∧
    adjustAfter (expensive 0) = ⟨false,0,0⟩ ∧ adjustAfter (expensive 1) = ⟨true,0,250001⟩ := by
  decide +kernel

end TaxLaw.FirmPartner
