import TaxLaw.AgentLiability
namespace TaxLaw.Withheld
open Lean SourceReading

structure EffectivelyConnected where
  ordinaryAfterReductions : Nat
  gains28 : Nat
  unrecaptured25 : Nat
  gains20 : Nat
  documentationAndUseCapitalRates : Bool
  caNetSource : Nat
  deriving Repr, ToJson, FromJson
inductive Partner where | individual | corporation | bank
  deriving DecidableEq, Repr, ToJson, FromJson
def cashECI (q : EffectivelyConnected) :=
  q.ordinaryAfterReductions+q.gains28+q.unrecaptured25+q.gains20
def partnerRate (p : Partner) (otherRateApplies : Bool) : Nat :=
  match p with
  | .individual => if otherRateApplies then 1330 else 1230
  | .corporation => 884
  | .bank => 1084
def owing (p : Partner) (e : EffectivelyConnected) :=
  if p != .individual then 21*cashECI e
  else if e.documentationAndUseCapitalRates
    then 37*e.ordinaryAfterReductions+28*e.gains28+25*e.unrecaptured25+20*e.gains20
    else 37*cashECI e
structure SalePart where
  gain864c8 : Bool
  validExemption : Bool
  amountRealized : Nat
  approvedSmallerCents : Option Nat
  transfereePreviouslyWithheldCents : Nat
  interestUntilNowCents : Nat
  nextDistributionCents : Nat
  deriving Repr, ToJson, FromJson
def transferDue (q : SalePart) :=
  if !q.gain864c8 || q.validExemption then 0 else
    let amount := q.amountRealized*10
    min amount (q.approvedSmallerCents.getD amount)
inductive PartnerItem where
  | ecti (income : EffectivelyConnected)
  | transfer (sale : SalePart)
  deriving Repr, ToJson, FromJson
structure HeldBoth where
  usRequiredCents : Nat
  californiaRequiredCents : Nat
  withheldOnNextDistributionCents : Nat
  balanceAfterDistributionCents : Nat
  combinedRequiredCents : Nat
  deriving DecidableEq, Repr, ToJson
def holding (p : Partner) (item : PartnerItem) (applies17043 : Bool) : HeldBoth :=
  match item with
  | .ecti q =>
    let a := owing p q
    let b := cents q.caNetSource (partnerRate p applies17043)
    ⟨a,b,0,0,a+b⟩
  | .transfer q =>
    let u := transferDue q
    let missing := u-q.transfereePreviouslyWithheldCents
    let debt := if missing > 0 then missing+q.interestUntilNowCents else 0
    let take := min q.nextDistributionCents debt
    ⟨u,0,take,debt-take,u⟩
def allocableAndTransfer : Article "US:1446" :=
  ⟨direct (fun x : Bool × Partner × PartnerItem => x.1)
     (fun x => let q := holding x.2.1 x.2.2 false
       (q.usRequiredCents,q.withheldOnNextDistributionCents,q.balanceAfterDistributionCents))⟩
def foreignShares : Article "CA:18666" :=
  ⟨direct (fun x : Bool × Partner × PartnerItem × Bool => x.1)
      (fun x => (holding x.2.1 x.2.2.1 x.2.2.2).californiaRequiredCents)⟩
theorem california_excludes_transfer (p : Partner) (q : SalePart) (b : Bool) :
    (holding p (.transfer q) b).californiaRequiredCents = 0 ∧
    (holding p (.transfer q) b).withheldOnNextDistributionCents ≤ q.nextDistributionCents := by
  exact ⟨rfl,Nat.min_le_left ..⟩
theorem category_saves (e : EffectivelyConnected) :
    owing .individual e ≤ 37*cashECI e := by
  simp [owing,cashECI]; split <;> omega

structure Participation where
  nonpublicForeignPartnerNoUnresolvedExemptionOrDebtLimits : Bool
  kind : Partner
  taxable : PartnerItem
  stateRate17043DoesNotApply : Bool
  deriving Repr, ToJson, FromJson
def partnership (p : Participation) : Except String HeldBoth := do
  if !p.nonpublicForeignPartnerNoUnresolvedExemptionOrDebtLimits then
    throw "Verify non-public status, certificates, elapsed notice periods, §864(c)(8), maximum consideration, partner-specific reductions, interest and other federal or state withholding."
  match p.taxable with
  | .ecti _ =>
    if p.kind == .individual && !p.stateRate17043DoesNotApply then
      throw "Reconcile RTC §18666 and Form 592-B rates for this high-income individual."
  | .transfer s =>
    if transferDue s < s.transfereePreviouslyWithheldCents then throw "Review possible overwithholding."
  return holding p.kind p.taxable false
def distributedShare (low : Bool) (corporate := false) : Participation :=
  ⟨true,if corporate then .corporation else .individual,.ecti ⟨6000,1000,1000,2000,low,5000⟩,true⟩
def transferredShare (exempt : Bool) : Participation :=
  ⟨true,.individual,.transfer ⟨true,exempt,150000,none,0,3800,250000⟩,true⟩
end TaxLaw.Withheld
