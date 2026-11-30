import TaxLaw.ProjectCreditTerms
import TaxLaw.OpeningBusiness

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive BusinessRight where
  | goodwill | goingConcern | workforce | records | knowHow
  | market | share | customerRelations | depositBase | supplier | otherSimilar
  | governmentLicense | acquisitionCovenant | franchiseOrMark
  | entityInterest | financialContract | land
  | software (publicNonexclusiveUnmodified : Bool) | nonincidentalDatabase
  | production | deliveryRight | patentOrCopyright
  | otherContract (regulatoryExclusion : Bool) (fixedMonths : Option Nat) (unitRecovery : Bool)
  | tangibleLeaseOrSublease | debt | residentialServicing | nonrecognitionFees
  deriving Repr, DecidableEq, ToJson, FromJson

def described197 : BusinessRight → Nat
  | .goodwill => 13 | .goingConcern => 14 | .workforce => 16
  | .records | .nonincidentalDatabase => 17
  | .knowHow | .software _ | .patentOrCopyright | .production => 18
  | .market | .share | .customerRelations | .depositBase | .residentialServicing => 19
  | .supplier | .deliveryRight => 20 | .otherSimilar | .otherContract .. => 21
  | .governmentLicense => 22 | .acquisitionCovenant => 23 | .franchiseOrMark => 24
  | _ => 0

def exclusion197 (buyBusiness : Bool) (r : BusinessRight) : Nat :=
  match r with
  | .entityInterest => 33 | .financialContract => 34 | .land => 35
  | .software ordinary => if ordinary then 37 else if buyBusiness then 0 else 38
  | .production => if buyBusiness then 0 else 41
  | .deliveryRight => if buyBusiness then 0 else 42
  | .patentOrCopyright => if buyBusiness then 0 else 43
  | .otherContract regulated months unit =>
    if !regulated || buyBusiness then 0 else if months.any (· < 180) then 45 else if unit then 46 else 0
  | .tangibleLeaseOrSublease => 48 | .debt => 49
  | .residentialServicing => if buyBusiness then 0 else 50
  | .nonrecognitionFees => 51
  | _ => 0

/-- Historical facts reflect the applicable transition window and
    the immediate before-or-after and partner-level attribution tests.
    Gain relief is available only if the 20% substitution caused the bar. -/
structure Churning where
  otherwiseNondepreciable : Bool := false
  taxpayerOrRelatedUsed : Bool := false
  boughtFromHolderSameUser : Bool := false
  useGrantedToEarlierHolderOrRelated : Bool := false
  relatedUnder267or707 : Bool := false
  commonControl41 : Bool := false
  appliesOnlyWith20Percent : Bool := false
  electedRecognizedGain : Option Nat := none
  highestApplicableBps : Nat := 0
  existingIncomeTaxOnGain : Nat := 0
  electedAdditionalTax : Nat := 0
  inherited1014 : Bool := false
  partnerBasisAdjustment : Bool := false
  principalPurposeAvoidance : Bool := false
  deriving Repr, ToJson, FromJson

def churns (k : BusinessRight) (c : Churning) :=
  !c.inherited1014 && (k == .goodwill || k == .goingConcern || c.otherwiseNondepreciable) &&
    (c.taxpayerOrRelatedUsed || c.boughtFromHolderSameUser || c.useGrantedToEarlierHolderOrRelated)

def electedGainLimit (c : Churning) : Option Nat := do
  let gain ← c.electedRecognizedGain
  guard (c.appliesOnlyWith20Percent && !c.boughtFromHolderSameUser && !c.relatedUnder267or707 && !c.commonControl41 &&
    c.highestApplicableBps > 0 && c.highestApplicableBps ≤ 10000 &&
    c.existingIncomeTaxOnGain+c.electedAdditionalTax == DRD.ratio c.highestApplicableBps 10000 gain)
  return gain

theorem continuity_of_user_blocks_election :
    let c : Churning := {
      taxpayerOrRelatedUsed := true, appliesOnlyWith20Percent := true,
      electedRecognizedGain := some 10000, highestApplicableBps := 3700, electedAdditionalTax := 3700}
    electedGainLimit c = some 10000 ∧
      electedGainLimit {c with boughtFromHolderSameUser := true} = none := by decide +kernel

structure PredecessorBasis where
  nonrecognitionSection : Nat
  consolidatedTransfer : Bool
  adjustedBasis : Nat
  wasAmortizable : Bool
  monthsLeftAtTransfer : Nat
  deriving Repr, ToJson, FromJson

def preservesBasisSchedule (p : PredecessorBasis) :=
  p.consolidatedTransfer || [332,351,361,721,731,1031,1033].contains p.nonrecognitionSection

structure RetiredIntangible where
  date : Date
  entireAssociatedInterestDisposed : Bool
  proceeds : Nat
  retainedGroupAssets : Bool
  retainedByTaxpayerBasis : List Nat
  groupFullyDisposedByYearEnd : Bool := false
  deriving Repr, ToJson, FromJson

structure IntangibleLot where
  right : BusinessRight
  acquired : Date
  activityBegan : Option Date
  /-- Gain basis, or acquirer's cost for assumption reinsurance.
      Renewal lots include renewal costs alone. -/
  basis : Nat
  capitalized848 : Nat := 0
  current1253d1 : Nat := 0
  costOfOtherProperty : Nat := 0
  acquiredBusinessAssets : Bool := false
  createdByTaxpayer : Bool := false
  renewalOnly : Bool := false
  retroactive1991Election : Bool := false
  taxExemptUseLeaseMonths : Nat := 0
  predecessor : Option PredecessorBasis := none
  laterBasis : List (Date × Nat) := []
  churning : Churning := {}
  dispositionOrWorthlessness : Option RetiredIntangible := none
  basisCharacterAndGroupHistoryVerified : Bool
  deriving Repr, ToJson, FromJson

def coveredRight (q : IntangibleLot) :=
  described197 q.right > 0 && exclusion197 q.acquiredBusinessAssets q.right == 0
def timely197 (q : IntangibleLot) : Bool :=
  q.acquired.stamp > (if q.retroactive1991Election then 19910725 else 19930810)
def selfCreatedBar (q : IntangibleLot) :=
  q.createdByTaxpayer && !q.acquiredBusinessAssets && !(22 ≤ described197 q.right && described197 q.right ≤ 24)
def remainingCapital (q : IntangibleLot) :=
  q.basis-q.capitalized848-q.current1253d1-q.costOfOtherProperty
def new197Basis (q : IntangibleLot) (amount : Nat) :=
  if !coveredRight q || !timely197 q || selfCreatedBar q || q.churning.principalPurposeAvoidance then 0
  else if churns q.right q.churning then min amount ((electedGainLimit q.churning).getD 0)
  else amount

/-- Quarter-month units preserve the statutory 125% lease minimum.
    Monthly accrual under §1.197-2(f) begins at the later of
    acquisition and activity. The disposition month is excluded. -/
def intangibleTerm (q : IntangibleLot) := max (4*180) (5*q.taxExemptUseLeaseMonths)
def basisMonth (d : Date) := d.year*12+(d.month-1)

def businessRetirement (q : IntangibleLot) :=
  q.dispositionOrWorthlessness.filter (fun x =>
    q.right != .acquisitionCovenant || x.entireAssociatedInterestDisposed)

structure AmortizationBalance where
  newEligible : Nat
  carriedEligible : Nat
  excludedFrom197 : Nat
  regular2025 : Nat
  unrecoveredAtStop : Nat
  realizedGain : Nat
  lossReleased : Nat
  deferredLoss : Nat
  retainedBasisIncreases : List Nat
  relatedOnlyRecovery : Nat
  deriving Repr, DecidableEq, ToJson

/-- Differences in rounded cumulative amounts allocate the whole
    dollar total without rounding each share up independently. -/
def basisShares (loss all prior : Nat) : List Nat → List Nat
  | [] => []
  | part::other =>
      (DRD.ratio (prior+part) all loss-DRD.ratio prior all loss) ::
        basisShares loss all (prior+part) other

def amountThroughMonth (amount start duration endMonth : Nat) :=
  if endMonth ≤ start then 0 else Research.recognized amount duration (4*(endMonth-start))

def basisRecovered (q : IntangibleLot) (start carry ordinary stop : Nat) :=
  let term := intangibleTerm q
  let predecessorMonths := (q.predecessor.map (·.monthsLeftAtTransfer)).getD 0
  let additions := q.laterBasis.map fun (day,n) =>
    let first := max start (basisMonth day)
    amountThroughMonth n first (term-4*(first-start)) stop
  amountThroughMonth ordinary start term stop +
    amountThroughMonth carry start (4*predecessorMonths) stop + additions.sum

def amortizeBusinessRight (q : IntangibleLot) : Option AmortizationBalance := do
  let disposed := businessRetirement q
  guard (q.basisCharacterAndGroupHistoryVerified && q.acquired.valid && q.acquired.year ≤ 2025 &&
    q.activityBegan.all Date.valid && q.current1253d1+q.costOfOtherProperty ≤ q.basis &&
    (!q.renewalOnly || q.right == .governmentLicense || q.right == .franchiseOrMark) &&
    q.laterBasis.all (fun z => z.1.valid && z.1.year ≤ 2025 && q.acquired.stamp ≤ z.1.stamp &&
      disposed.all (fun t => z.1.stamp ≤ t.date.stamp)) &&
    q.dispositionOrWorthlessness.all (fun d => d.date.valid && d.date.year == 2025 &&
      q.acquired.stamp ≤ d.date.stamp) &&
    q.predecessor.all (fun p => preservesBasisSchedule p && (!p.wasAmortizable ||
      (p.monthsLeftAtTransfer > 0 && q.activityBegan.any (·.stamp ≤ q.acquired.stamp)))))
  let active := q.activityBegan.any (·.year ≤ 2025)
  let cost := remainingCapital q
  let carry := min cost ((q.predecessor.map (·.adjustedBasis)).getD 0)
  let inherited := if active && q.predecessor.any (·.wasAmortizable) then carry else 0
  let fresh := if active then new197Basis q (cost-carry) else 0
  let blocked := cost-(inherited+fresh)
  let total := inherited+fresh+(q.laterBasis.map Prod.snd).sum
  guard (q.laterBasis.isEmpty || (active && q.predecessor.isNone && !churns q.right q.churning &&
    new197Basis q 1 == 1))
  let start := max (basisMonth q.acquired) (basisMonth (q.activityBegan.getD q.acquired))
  let endYear := 2026*12
  let stop := (disposed.map (fun d => basisMonth d.date)).getD endYear
  let before := basisRecovered q start inherited fresh (2025*12)
  let deducted := basisRecovered q start inherited fresh stop
  let left := total-deducted
  let result := AmortizationBalance.mk fresh inherited blocked (deducted-before) left 0 0 0 [] 0
  let some d := disposed | return result
  -- Mixed personal and ordinary tax bases require separate character
  -- and loss calculations. No §197 sale result for an excluded lot.
  if total == 0 then return result
  guard (blocked == 0 && q.activityBegan.any (·.stamp ≤ d.date.stamp))
  let loss := left-d.proceeds
  let kept := d.retainedByTaxpayerBasis
  let retained := d.retainedGroupAssets || !kept.isEmpty
  let facts := Improvement.Intangible.mk true false false false 0 0 loss retained
  let (recognized,deferred) := (Improvement.goodwill facts).2.2
  let relatedOnly := d.retainedGroupAssets && kept.isEmpty
  guard ((kept.isEmpty || kept.sum > 0 || loss == 0) &&
    (!relatedOnly || inherited == 0 || fresh == 0))
  let lifetime := if inherited > 0 then 4*((q.predecessor.map (·.monthsLeftAtTransfer)).getD 0)
    else intangibleTerm q
  let partialLoss := if !relatedOnly then 0 else if d.groupFullyDisposedByYearEnd then deferred else
    amountThroughMonth deferred stop (lifetime-4*(stop-start)) endYear
  return {result with
    realizedGain := d.proceeds-left,lossReleased := recognized,deferredLoss := deferred,
    retainedBasisIncreases := basisShares deferred kept.sum 0 kept,relatedOnlyRecovery := partialLoss}

def rightsPurchase (sale : Bool) : IntangibleLot :=
  {right := .goodwill,acquired := ⟨2024,12,1⟩,activityBegan := some ⟨2025,2,15⟩,
   basis := 180000,acquiredBusinessAssets := true,basisCharacterAndGroupHistoryVerified := true,
   dispositionOrWorthlessness :=
     if sale then some ⟨⟨2025,6,30⟩,true,76000,true,[30000,10000],false⟩ else none}

theorem loss_follows_retained_intangibles :
    (amortizeBusinessRight (rightsPurchase true)).map
      (fun a => (a.regular2025,a.lossReleased,a.deferredLoss,a.retainedBasisIncreases)) =
        some (4000,0,100000,[75000,25000]) ∧
    (amortizeBusinessRight (rightsPurchase false)).map (·.regular2025) = some 11000 ∧
    (amortizeBusinessRight {rightsPurchase false with taxExemptUseLeaseMonths := 288}).map
      (·.regular2025) = some 5500 :=
  by decide +kernel

def rightsStepUp (elect : Bool) : IntangibleLot :=
  {rightsPurchase false with
    acquired := ⟨2025,2,15⟩,
    predecessor := some ⟨351,false,60000,true,60⟩,
    churning :=
      {taxpayerOrRelatedUsed := true, appliesOnlyWith20Percent := true,highestApplicableBps := 3700,
       electedRecognizedGain := if elect then some 36000 else none,
       existingIncomeTaxOnGain := 7000,electedAdditionalTax := 6320}}

theorem anti_churning_follows_step_up :
    (amortizeBusinessRight (rightsStepUp true)).map
      (fun v => (v.carriedEligible,v.newEligible,v.regular2025)) = some (60000,36000,13200) ∧
    (amortizeBusinessRight (rightsStepUp false)).map (·.newEligible) = some 0 ∧
    exclusion197 false (.otherContract true (some 180) false) = 0 ∧
    exclusion197 false (.otherContract true (some 179) false) = 45 ∧
    exclusion197 true (.software true) = 37 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
