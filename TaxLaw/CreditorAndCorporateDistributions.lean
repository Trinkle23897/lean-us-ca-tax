import TaxLaw.ShareholderReorganization

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (clause)

inductive PlanAsset where
  | ownStockRightOrDebt | receivedPartyStockRightOrDebt | other
  deriving Repr, FromJson, ToJson, DecidableEq
structure DeliveredAsset where
  kind : PlanAsset
  controlledStockDisqualified355 : Bool
  toCreditor : Bool
  market : Nat
  basis : Nat
  liabilitiesAgainstAndAssumed : Nat
  deriving Repr, FromJson, ToJson
def qualified361 (a : DeliveredAsset) :=
  a.kind != .other && !a.controlledStockDisqualified355
def subjectDistribution (a : DeliveredAsset) := !a.toCreditor || qualified361 a
def deemedSale361 (a : DeliveredAsset) :=
  if subjectDistribution a && !qualified361 a then
    max a.market a.liabilitiesAgainstAndAssumed-a.basis else 0

-- The boot and debt totals cover the entire exchange. The distribution
-- ledger records property on its own distribution date and basis.
-- Liability gain under §357(c), if any, is a separate adjustment.
structure ReorganizingIssuer where
  partyExchangesUnderPlan : Bool
  receivesOtherPartyStockOrSecurities : Bool
  positiveExchangeGain : Nat
  moneyAndOther : Nat
  distributedInPlan : Nat
  bootToCreditors : Nat
  divisiveDWith355 : Bool
  transferredBasis : Nat
  liabilities357c : Nat
  distributions : List DeliveredAsset
  membershipAndAntiAbuseRulesSettled : Bool
  deriving Repr, FromJson, ToJson
def countedCreditorBoot (x : ReorganizingIssuer) :=
  if x.divisiveDWith355 then min x.bootToCreditors (x.transferredBasis-x.liabilities357c) else x.bootToCreditors
def retainedBoot (x : ReorganizingIssuer) := x.moneyAndOther-x.distributedInPlan-countedCreditorBoot x
def corporateExchangePart (x : ReorganizingIssuer) := min x.positiveExchangeGain (retainedBoot x)
def distributionGain361 (x : ReorganizingIssuer) := (x.distributions.map deemedSale361).sum
def corporateParts (x : ReorganizingIssuer) : Reorg.CorporateExchange :=
  ⟨x.partyExchangesUnderPlan,x.positiveExchangeGain,x.moneyAndOther,x.distributedInPlan,
    x.bootToCreditors,x.divisiveDWith355,x.transferredBasis-x.liabilities357c,distributionGain361 x⟩
def corporatePlanValid (x : ReorganizingIssuer) :=
  x.membershipAndAntiAbuseRulesSettled && x.partyExchangesUnderPlan &&
    x.bootToCreditors+x.distributedInPlan ≤ x.moneyAndOther
theorem exchange_then_distribution (x : ReorganizingIssuer) :
    Reorg.corporateReorg (corporateParts x) = corporateExchangePart x + distributionGain361 x := rfl
theorem creditor_ceiling (x : ReorganizingIssuer) (d : x.divisiveDWith355) :
    countedCreditorBoot x ≤ x.transferredBasis-x.liabilities357c ∧
    corporateExchangePart x ≤ retainedBoot x := by
  simp [corporateExchangePart,countedCreditorBoot,d]
  omega

def planCreditors : ReorganizingIssuer :=
  ⟨true,true,300,220,40,180,true,200,90,
   [⟨.other,false,false,60,100,130⟩,⟨.receivedPartyStockRightOrDebt,false,true,100,40,0⟩],true⟩
theorem excess_to_creditors :
    countedCreditorBoot planCreditors = 110 ∧
    distributionGain361 planCreditors = 30 ∧
    Reorg.corporateReorg (corporateParts planCreditors) = 100 ∧
    Reorg.corporateReorg (corporateParts {planCreditors with divisiveDWith355 := false}) = 30 :=
  by decide +kernel

def corporationRows361 (x : ReorganizingIssuer) : List Finding :=
  let valid := corporatePlanValid x
  let exchange := valid && x.receivesOtherPartyStockOrSecurities
  let boot := exchange && x.moneyAndOther > 0
  let pos : Bool := retainedBoot x > 0
  let assets := x.distributions.filter subjectDistribution
  let distributed := valid && !assets.isEmpty
  let taxable := assets.filter (fun a => !qualified361 a)
  let exempt := assets.filter qualified361
  let out := distributionGain361 x
  let amt := fun (ls : List DeliveredAsset) => amountIf distributed ((ls.map (·.market)).sum)
  [[clause exchange boot (.dollars 0),
    clause (¬valid) False (.review "Verify plan, parties, creditor transfers and anti-abuse regulations.")],
   amountIf boot x.moneyAndOther,amountIf (boot && !pos) 0,
   amountIf (boot && pos) (corporateExchangePart x),amountIf boot (retainedBoot x),
   instructionIf boot "No exchange loss is recognized.",
   [clause boot False (.dollars (countedCreditorBoot x)),
    clause (boot ∧ x.divisiveDWith355) False (.dollars (x.transferredBasis-x.liabilities357c))],
   [clause distributed (out > 0) (.dollars 0)],
   instructionIf (distributed && out > 0) "Recognize appreciated distributions separately.",
   amt taxable,amountIf distributed out,
   [clause distributed False (.dollars out),clause exchange False (.dollars (Reorg.corporateReorg (corporateParts x)))],
   amt exempt,amt (exempt.filter (fun a => a.kind == .ownStockRightOrDebt)),
   amt (exempt.filter (fun a => a.kind == .receivedPartyStockRightOrDebt)),
   amountIf distributed ((taxable.map (fun a => max a.market a.liabilitiesAgainstAndAssumed)).sum),
   [clause distributed False (.dollars (((exempt.filter (·.toCreditor)).map (·.market)).sum)),
    clause (valid ∧ x.distributions.any (fun a => !subjectDistribution a)) False
      (.review "Determine the treatment of nonqualified property transferred to creditors separately.")],
   instructionIf distributed "Displace §311 and part II, subpart B.",
   amountIf distributed (((assets.filter (·.controlledStockDisqualified355)).map deemedSale361).sum)]
end TaxLaw.CorporateEarningsLaw
