import TaxLaw.FamilyValuation
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive Kin2701 where
  | donor | spouse | childLine | childSpouse | ancestor | ancestorSpouse
  | sibling | siblingSpouse | otherParentDescendant | unrelated
  deriving DecidableEq, Repr, ToJson, FromJson

def family2704 : Kin2701 → Succession.Relative
  | .spouse => .spouse
  | .childLine | .childSpouse => .descendantOfEitherOrSpouse
  | .ancestor | .ancestorSpouse => .ancestorOfEitherOrSpouse
  | .sibling | .siblingSpouse => .ownSiblingOrSpouse
  | _ => .none

def holder2701 (x : Kin2701) :=
  x == .donor || x == .spouse || x == .ancestor || x == .ancestorSpouse

def controllingFamily (x : Kin2701) :=
  holder2701 x || x == .childLine || x == .sibling || x == .otherParentDescendant

structure VotingInterest where
  owner : Kin2701
  indirect : Bool
  votesOrCapitalBP : Nat
  valueOrProfitsBP : Nat
  generalInLimited : Bool
  deriving Repr, ToJson, FromJson

def equityControl (partnership : Bool) (family : Kin2701 → Bool) (holders : List VotingInterest) :=
  let included := holders.filter (fun v => family v.owner)
  Succession.controlsBusiness (included.map (·.votesOrCapitalBP)).sum (included.map (·.valueOrProfitsBP)).sum
    (partnership && included.any (·.generalInLimited))

inductive EquityTransaction where
  | ordinary | contribution | changeInStructure | unchangedInterests
  deriving DecidableEq, Repr, ToJson, FromJson

structure RetainedEquity where
  transferredTo : Kin2701
  heldBy : Kin2701
  partnership : Bool
  votes : List VotingInterest
  transaction : EquityTransaction := .ordinary
  acquiredInRestructuring : Bool := false
  retainedAfterByRegulation : Bool := false
  adoption : Bool := false
  listedTransferred : Bool := false
  listedRetained : Bool := false
  sameClass : Bool := false
  proportionalIgnoringNonlapsingDifferences : Bool := false
  canAlterPartnerLiability : Bool := false
  receivesDistribution : Bool
  distributionJunior : Bool := false
  fixedGuaranteed707c : Bool := false
  periodicCumulative : Bool := false
  fixedRate : Bool := false
  fixedRelationToMarket : Bool := false
  qualifiedPaymentElection : Option Bool := none
  specifiedTimesAndAmountsConsistent : Bool := false
  exceptionalExerciseAffectsValue : Bool := false
  mandatoryTimeAndAmount : Bool := false
  fixedSameClassConversion : Bool := false
  nonlapsingConversion : Bool := false
  adjustedForSplits : Bool := false
  adjustsArrears : Bool := false
  ordinaryDistributionValue : Nat
  lowestTotalExerciseValue : Nat
  juniorTransferred : Bool
  equity : Nat
  eligibleDebt : Nat := 0
  laterTransferOrInclusion : Bool := false
  splitRightsRequired : Bool := false
  deriving Repr, ToJson, FromJson

def qualifiedPeriodic (x : RetainedEquity) :=
  x.periodicCumulative && (x.fixedRate || x.fixedRelationToMarket)

def fixedConversion (x : RetainedEquity) :=
  x.fixedSameClassConversion && x.nonlapsingConversion && x.adjustedForSplits && x.adjustsArrears

def familyCapitalEvent (x : RetainedEquity) :=
  (x.transaction==.contribution || x.transaction==.changeInStructure) &&
     (x.acquiredInRestructuring || x.retainedAfterByRegulation)

def preferredAssessment (x : RetainedEquity) : Succession.Preferred :=
  let standard := qualifiedPeriodic x
  let representsPayment := x.qualifiedPaymentElection.getD (standard && x.heldBy == .donor)
  let qualified := representsPayment && (standard || x.specifiedTimesAndAmountsConsistent)
  let distribution := x.receivesDistribution && !x.distributionJunior && !(x.partnership && x.fixedGuaranteed707c)
  let extraordinary := x.exceptionalExerciseAffectsValue && !x.mandatoryTimeAndAmount && !fixedConversion x
  let same := x.sameClass || (x.proportionalIgnoringNonlapsingDifferences &&
    !(x.partnership && x.canAlterPartnerLiability))
  ⟨family2704 x.transferredTo,
    holder2701 x.heldBy && (x.transaction==.ordinary || familyCapitalEvent x),
    x.listedTransferred || x.listedRetained,same,equityControl x.partnership controllingFamily x.votes,
    distribution,qualified,extraordinary,x.ordinaryDistributionValue,x.lowestTotalExerciseValue,x.equity,x.eligibleDebt⟩

structure Arrear2701 where
  due : Date
  paid : Option Date
  -- Values at the event, assuming reinvestment at the original valuation yield.
  dueWithReinvestment : Nat
  paidAndReinvestedIfOnTime : Nat
  paidWithActualReinvestment : Nat
  deriving Repr, ToJson, FromJson

def timely2701 (p : Arrear2701) :=
  p.paid.any (fun d => d.stamp≥p.due.stamp && d.stamp<(ISO.afterMonths p.due 48).stamp)

def credit2701 (p : Arrear2701) :=
  if p.paid.isNone then 0 else
  if timely2701 p then p.paidAndReinvestedIfOnTime else p.paidWithActualReinvestment

inductive QualifiedEvent where
  | death | transfer | termination | electLatePayment
  deriving Repr, DecidableEq, ToJson, FromJson

structure Subsequent2701 where
  kind : QualifiedEvent
  firstTransfer : Date
  occurred : Date
  payments : List Arrear2701
  initialJuniorValue : Nat
  endingJuniorValue : Nat
  heldOfClass : Nat
  totalClass : Nat
  includedInEstate : Bool := false
  estateMarital : Bool := false
  subsequentOwner : Kin2701 := .unrelated
  giftSpouseDeductionOrExclusion : Bool := false
  coveredBySpouseConsideration : Bool := false
  deriving Repr, ToJson, FromJson

def maritalException2701 (e : Subsequent2701) :=
  if e.kind==.death then e.includedInEstate && e.estateMarital
  else (e.kind==.transfer || e.kind==.termination) && e.subsequentOwner==.spouse &&
    (e.giftSpouseDeductionOrExclusion || e.coveredBySpouseConsideration)

def increaseDue (e : Subsequent2701) : Option Nat := do
  guard (e.totalClass>0 && e.heldOfClass≤e.totalClass && e.firstTransfer.valid && e.occurred.valid &&
    e.firstTransfer.stamp≤e.occurred.stamp && e.payments.all (fun p =>
      p.due.valid && p.due.stamp≥e.firstTransfer.stamp && p.due.stamp≤e.occurred.stamp &&
      (p.paid.isNone || p.paid.any (fun a => a.valid && a.stamp≥e.firstTransfer.stamp && a.stamp≤e.occurred.stamp))))
  if maritalException2701 e || (e.kind==.death && !e.includedInEstate) then return 0
  if e.kind==.electLatePayment then
    guard (e.payments.any (fun p => p.paid==some e.occurred && (ISO.afterMonths p.due 48).stamp≤e.occurred.stamp))
  let delinquent := (e.payments.map (·.dueWithReinvestment)).sum - (e.payments.map credit2701).sum
  let cap := DRD.ratio e.heldOfClass e.totalClass (e.endingJuniorValue-e.initialJuniorValue)
  return min delinquent cap

structure EquityCase where
  rights : RetainedEquity
  subsequent : Option Subsequent2701 := none
  deriving Repr, ToJson, FromJson

def rightValueRows (x : RetainedEquity) : TradeRows :=
  let p := preferredAssessment x
  let special := Succession.specialRetained p
  let v := Succession.specialValue p
  let extraordinary := p.liquidationPutCallOrConversion
  let distributions := p.distributionRight
  let qualified := special && distributions && p.qualifiedPayment
  let applyMinimum := special && x.juniorTransferred
  let control := p.expandedControlBefore
  let c := x.votes.filter (fun u => controllingFamily u.owner)
  let shares := max (c.map (·.votesOrCapitalBP)).sum (c.map (·.valueOrProfitsBP)).sum
  [[valueIf special v],[traceIf special "Covered right"],[traceIf p.transferorOrApplicableFamilyHoldsAfter "Retained"],
   [traceIf x.listedTransferred "Listed transfer exception"],
   [traceIf (x.listedRetained || p.sameClassOrProportionalWithoutLiabilityPower) "Retained exception"],
   [traceIf x.listedRetained "Established market"],[traceIf x.sameClass "Same class"],
   [traceIf (x.proportionalIgnoringNonlapsingDifferences && p.sameClassOrProportionalWithoutLiabilityPower) "Proportional"],
   [traceIf (x.partnership && x.canAlterPartnerLiability) "Liability power defeats proportional exception"],
   [valueIf (special && !qualified) 0],[traceIf (qualified && extraordinary) "Minimize combined value"],
   [traceIf qualified "Qualified distribution"],[traceIf extraordinary "Additional right"],
   [valueIf (qualified && extraordinary) v],[valueIf (qualified && !extraordinary) v],
   [valueIf applyMinimum (Succession.juniorFloor p)],[valueIf applyMinimum x.equity],
   [valueIf applyMinimum x.eligibleDebt],[traceIf applyMinimum "Pro rata minimum"],
   [traceIf x.juniorTransferred "Junior class"],[traceIf true "Stock or partnership interest"],
   [traceIf special "Retained interest"],[traceIf ((distributions && control) || extraordinary) "Applicable retained right"],
   [traceIf (distributions && control) "Distribution under family control"],[traceIf extraordinary "Exercise right"],
   [traceIf control "Control before transfer"],[ratioIf (!x.partnership && control) shares 10000],
   [traceIf (x.partnership && control) "Partnership control"],[ratioIf (x.partnership && shares≥5000) shares 10000],
   [traceIf (x.partnership && c.any (·.generalInLimited)) "Limited partnership general partner"],
   [countIf control c.length],
   [traceIf special "Value covered rights"],[traceIf distributions "Distribution right"],
   [traceIf (distributions && !x.partnership) "Stock"],[traceIf (distributions && x.partnership) "Partnership"],
   [traceIf (!distributions) "Excluded from distribution rights"],[traceIf x.distributionJunior "Junior"],
   [traceIf extraordinary "Separate extraordinary right"],[traceIf (x.partnership && x.fixedGuaranteed707c) "Fixed §707(c)"],
   [traceIf extraordinary "Exercise affects transferred interest"],[traceIf x.mandatoryTimeAndAmount "Mandatory exercise excluded"],
   [traceIf (qualified && extraordinary) "Treat exercise as assumed"],[traceIf (fixedConversion x) "Conversion exception"],
   [traceIf x.fixedSameClassConversion "Fixed share conversion"],[traceIf x.nonlapsingConversion "Nonlapsing"],
   [traceIf x.adjustedForSplits "Proportionate changes"],[traceIf x.adjustsArrears "Arrears adjustment"],
   [traceIf (x.partnership && fixedConversion x) "Partnership equivalent"],
   [traceIf (qualifiedPeriodic x) "Fixed rate cumulative"],[traceIf x.fixedRelationToMarket "Specified market link"],
   [traceIf (qualifiedPeriodic x && qualified) "Payment treatment allowed"],
   [traceIf (!qualifiedPeriodic x && qualified) "Consistent elected schedule"],
   [traceIf x.qualifiedPaymentElection.isSome "Irrevocable election"]]

def arrearRows (q : EquityCase) : TradeRows :=
  let p := preferredAssessment q.rights
  let event := q.subsequent.filter (fun _ => Succession.specialRetained p && p.distributionRight && p.qualifiedPayment)
  let tax := event.bind increaseDue
  let exempt := event.any maritalException2701
  let kind := event.map (·.kind)
  let estate := kind==some .death
  let active := tax.isSome && !exempt && (!estate || event.any (·.includedInEstate))
  let n := tax.getD 0
  let payments := (event.map (·.payments)).getD []
  let val := fun (f : Subsequent2701 → Nat) => (event.map f).getD 0
  let due := (payments.map (·.dueWithReinvestment)).sum
  let paid := (payments.map credit2701).sum
  let held := val (·.heldOfClass)
  let d := val (·.totalClass)
  let ending := val (·.endingJuniorValue)
  let initial := val (·.initialJuniorValue)
  let transferred := kind==some .transfer || kind==some .termination
  let holder := event.map (·.subsequentOwner)
  [[valueIf active n,checkIf (event.isSome && tax.isNone) "Check event, payment dates and shares"],
   [valueIf (active && estate) n],[valueIf (active && !estate) n],[valueIf active (Int.ofNat (due-paid))],
   [valueIf active due],[traceIf active "Due dates"],[traceIf active "Reinvest at initial valuation yield"],
   [valueIf active paid],[valueIf active (DRD.ratio held d (ending-initial))],
   [valueIf active ending],[valueIf active initial],[ratioIf active held d],
   [countIf active held],[countIf active d],[ratioIf (active && q.rights.partnership) held d],
   [traceIf active "Junior equity interests"],[countIf active (payments.filter timely2701).length],
   [traceIf event.isSome "Review event"],[traceIf active "Taxable event"],
   [traceIf (active && estate) "Includible at death"],[traceIf (active && transferred) "Transferred"],
   [traceIf (active && kind==some .electLatePayment) "Election on late payment"],
   [traceIf (estate && exempt) "Marital estate deduction"],[traceIf (!estate && exempt) "Spousal transfer exception"],
   [traceIf (!estate && exempt && event.any (·.giftSpouseDeductionOrExclusion)) "Exclusion or deduction"],
   [traceIf (!estate && exempt && event.any (·.coveredBySpouseConsideration)) "Spousal consideration"],
   [traceIf exempt "Spouse succeeds to position"],[traceIf (holder2701 q.rights.heldBy) "Applicable family treatment"],
   [traceIf (active && transferred && holder.any holder2701 && holder != some .donor && holder != some .spouse)
      "Applicable family member succeeds for later accumulation"],
   [traceIf (active && transferred && holder==some .donor) "Resume with original transferor"],
   [traceIf (kind==some .termination) "Treat as transfer"]]

def familyEquityRows (x : RetainedEquity) : TradeRows :=
  let a := x.transferredTo
  let b := x.heldBy
  let capital := familyCapitalEvent x
  [[traceIf true "Transfer and family rules"],[traceIf (Succession.closeFamily (family2704 a)) "Family recipient"],
   [traceIf (a==.spouse) "Spouse"],[traceIf (a==.childLine) "Lineal descendant"],
   [traceIf (a==.childSpouse) "Spouse of descendant"],
   [traceIf (holder2701 b && b != .donor) "Applicable family member"],
   [traceIf (b==.spouse) "Spouse"],[traceIf (b==.ancestor) "Ancestor"],[traceIf (b==.ancestorSpouse) "Ancestor spouse"],
   [countIf true (x.votes.filter (·.indirect)).length],[traceIf x.adoption "Treat as blood"],
   [traceIf capital "Deemed transfer"],[traceIf (capital && x.acquiredInRestructuring) "Received in restructuring"],
   [traceIf (capital && x.retainedAfterByRegulation) "Held immediately after"],
   [traceIf (x.transaction==.unchangedInterests) "Substantially identical interests, no contribution"],
   [checkIf x.laterTransferOrInclusion "Adjust for double taxation"],[checkIf x.splitRightsRequired "Split retained rights"]]

def preferredRows2701 (x : EquityCase) :=
  rightValueRows x.rights ++ arrearRows x ++ familyEquityRows x.rights

end TaxLaw.BusinessCreditsLaw
