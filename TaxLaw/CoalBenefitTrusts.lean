import TaxLaw.ExemptEventClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace CoalTrustInstances
deriving instance Repr, ToJson, FromJson for CharityDuty.CoalContributions
end CoalTrustInstances

def coalTrustFamily : CharityDuty.Relationship → Bool
  | .spouse | .ancestor => true
  | .descendant n | .theirSpouse n => n>0
  | .other => false

structure CoalParty where
  contributor : Bool := false
  trustee : Bool := false
  ownsContributorBP : Nat := 0
  affiliatedStaffOfContributor : Bool := false
  linkToAbove : CharityDuty.Relationship := .other
  heldByAboveBP : Nat := 0
  interest : InterestType := .votes
  deriving Repr, ToJson, FromJson

def CoalParty.barred (x : CoalParty) :=
  x.contributor || x.trustee || x.ownsContributorBP>1000 || x.affiliatedStaffOfContributor ||
    coalTrustFamily x.linkToAbove || x.heldByAboveBP>3500

inductive TrustTransaction where
  | none | sale | credit | goods (freeToTrustAndUsedExclusively : Bool)
  | personalServices (reasonableNecessary : Bool) (excess : Nat)
  | assetUse | transferPersonalProperty (encumbered : Bool)
  deriving Repr, ToJson, FromJson

def coalSelfRow : TrustTransaction → Nat
  | .sale | .transferPersonalProperty true => 6
  | .credit => 7 | .goods false => 8 | .assetUse => 10
  | .personalServices reasonable over => if reasonable && over==0 then 0 else 9
  | _ => 0

structure LungTrust where
  contributions : CharityDuty.CoalContributions
  kind501c21 : Bool
  counterparty : CoalParty
  action : TrustTransaction
  participatedOtherThanOnlyAsTrustee : Bool
  given : Nat
  received : Nat
  peak : Nat
  purposeIOrIV : Bool
  itemIsEligibleRefundOfOverpayment : Bool
  spentOutsideSpecifiedPurposes : Nat
  restoredDealToHighestFiduciaryStandard : Bool
  restoredByCollectionOrRequiredContributions : Bool
  clock : EventClock
  deriving Repr, ToJson, FromJson

structure LungTaxes where
  excess : Nat
  excessLevyCents : Nat
  refundExcepted : Bool
  selfDealing : Bool
  currentBase : Nat
  peakBase : Nat
  onDeal : Option CharityDuty.Charges
  onSpending : Option CharityDuty.Charges
  deriving Repr, DecidableEq, ToJson

def lungReturn (q : LungTrust) : Option LungTaxes := do
  let c := q.contributions
  guard (q.kind501c21 && c.allowable≤min c.current c.maximum && c.priorReturned≤c.priorExcess &&
    q.peak≥max q.given q.received && q.spentOutsideSpecifiedPurposes≤q.given &&
    !(q.purposeIOrIV && q.spentOutsideSpecifiedPurposes>0))
  let excess := CharityDuty.excessCoal c
  let refund := q.itemIsEligibleRefundOfOverpayment && q.counterparty.contributor &&
    q.given≤c.priorReturned+(c.current-c.allowable)
  let selfDeal := q.counterparty.barred && coalSelfRow q.action != 0 && !q.purposeIOrIV && !refund
  let moneyBase := fun n => match q.action with
    | .personalServices true over => over
    | _ => n
  let now := moneyBase (max q.given q.received)
  let highest := moneyBase q.peak
  let trade ← q.clock.facts .lungDeal now highest q.restoredDealToHighestFiduciaryStandard
  let spent ← q.clock.facts .lungSpent q.spentOutsideSpecifiedPurposes q.spentOutsideSpecifiedPurposes
    q.restoredByCollectionOrRequiredContributions
  let first := if selfDeal && q.participatedOtherThanOnlyAsTrustee then (CharityDuty.collect trade).toOption else none
  let second := if q.spentOutsideSpecifiedPurposes>0 && !refund then (CharityDuty.collect spent).toOption else none
  return ⟨excess,5*excess,refund,selfDeal,now,highest,first,second⟩

def blackLungDealRows (q : LungTrust) : TradeRows :=
  let x := q.counterparty
  let t := lungReturn q
  let r := t.bind (·.onDeal)
  let hit := t.any (·.selfDealing)
  let due := chargeRow r (·.principalRemainingCents)
  let row := fun n => traceIf (hit && coalSelfRow q.action==n) "Disqualified transaction"
  let transfer := match q.action with | .transferPersonalProperty true => true | _ => false
  let goods := match q.action with | .goods true => true | _ => false
  let services := match q.action with | .personalServices true 0 => true | _ => false
  let owner := fun k => ratioIf (x.ownsContributorBP>1000 && x.interest==k) x.ownsContributorBP 10000
  let held := fun k => ratioIf (x.heldByAboveBP>3500 && x.interest==k) x.heldByAboveBP 10000
  let cure := eventDateRow (if q.restoredDealToHighestFiduciaryStandard then q.clock.observed q.clock.cure else none)
  let first := valueIf hit ((t.map (·.currentBase)).getD 0 : Nat)
  let second := valueIf hit ((t.map (·.peakBase)).getD 0 : Nat)
  twoTierRows r ++
    [[traceIf r.isSome "Joint and several within class"],[due],[row 6],[row 7],[row 8],[row 9],[row 10],
     [traceIf (goods || services) "Permitted transaction"],[traceIf transfer "Deemed sale"],
     [traceIf goods "Free use"],[traceIf services "Reasonable services"],[due]] ++
    taxablePeriodRows q.clock q.restoredDealToHighestFiduciaryStandard ++
    [[cure],[first,second],[first],[second],[cure],[traceIf x.barred "Disqualified"],
     [traceIf x.contributor "Contributor"],[traceIf x.trustee "Trustee"],[owner x.interest],
     [owner .votes],[owner .profits],[owner .beneficial],[owner x.interest],
     [traceIf x.affiliatedStaffOfContributor "Contributor staff"],[traceIf (coalTrustFamily x.linkToAbove) "Family"],
     [held .votes],[held .profits],[held .beneficial],[checkIf x.barred "Indirect holdings under 267(c)"],
     [traceIf q.purposeIOrIV "Authorized payment"]]

def lungSpentRows (x : LungTrust) : TradeRows :=
  let r := (lungReturn x).bind (·.onSpending)
  twoTierRows r ++
   [[traceIf r.isSome "Trustees jointly and severally liable"],[valueIf r.isSome x.spentOutsideSpecifiedPurposes],
    [eventDateRow (if x.restoredByCollectionOrRequiredContributions then x.clock.observed x.clock.cure else none)]] ++
   taxablePeriodRows x.clock false

def coalExcessRows (x : LungTrust) : TradeRows :=
  let t := lungReturn x
  let c := x.contributions
  let n := fun v : Nat => valueIf t.isSome v
  let excess := n ((t.map (·.excess)).getD 0)
  let refund := valueIf (t.any (·.refundExcepted)) x.given
  [[ratioIf t.isSome ((t.map (·.excessLevyCents)).getD 0 : Nat) 100],[excess],[n (c.current-c.allowable)],
   [n (c.priorExcess-(c.maximum-c.current)-c.priorReturned)],[n (c.maximum-c.current)],
   [n c.priorReturned],[refund],[refund],[refund],[refund]]

def coalTransfer (bp : Nat) : LungTrust :=
  ⟨⟨80000,80000,100000,50000,10000⟩,true,{ownsContributorBP := bp},.assetUse,true,4000,0,4000,
   false,false,4000,false,false,foundationClock⟩

theorem later_generation_still_barred :
    coalTrustFamily (.descendant 4) && !CharityDuty.family (.descendant 4) := by decide +kernel

theorem coal_ownership_and_prior_excess :
    (lungReturn (coalTransfer 1000)).map (·.selfDealing) = some false ∧
    (lungReturn (coalTransfer 1001)).map (fun x => (x.selfDealing,x.excessLevyCents)) = some (true,100000) :=
      by decide +kernel

def coalSettlementRule (k : String) (x : LungTrust) : Option (Resolution LungTaxes) := do
  guard (["US:4951","US:4952","US:4953"].contains k)
  let r ← lungReturn x
  return .onlyWhen true r r

theorem coalSettlement_exact (k : String) (x : LungTrust) (r : LungTaxes) :
    resolve (coalSettlementRule k) x = some r ↔ permits (coalSettlementRule k) x r :=
  prescribed_effect _ _ _

inductive CoalTrustQuestions where
  | deal (facts : LungTrust)
  | spent (facts : LungTrust)
  | excess (facts : LungTrust)
  deriving Repr, ToJson, FromJson

def benefitCoalPlan : CoalTrustQuestions → Plan TradeEffect
  | .deal x => ⟨"US:4951",blackLungDealRows x⟩
  | .spent x => ⟨"US:4952",lungSpentRows x⟩
  | .excess x => ⟨"US:4953",coalExcessRows x⟩

abbrev benefitCoalRule := readPlan benefitCoalPlan
theorem benefitCoal_cases (k : String) (x : CoalTrustQuestions) (v : Judgments TradeEffect) :
    resolve (benefitCoalRule k) x = some v ↔ permits (benefitCoalRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
