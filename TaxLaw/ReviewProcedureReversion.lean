import TaxLaw.ReviewProcedureCommon
import TaxLaw.PensionAssetCharges
import TaxLaw.PensionAndChurchAdditions
import TaxLaw.PensionSpinAndLeasedStaff

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw CorporateEarningsLaw
open California (Date)

inductive ReleaseTime where
  | transferYear | lastSuspenseYear | replacementTerminates
  deriving Repr, DecidableEq, ToJson, FromJson

structure ReplacementRelease where
  time : ReleaseTime
  principal : Nat
  allocableIncome : Nat
  recipient : AdditionInputs
  otherEligibleParticipants : List AdditionInputs
  deriving Repr, ToJson, FromJson

-- Dollar amounts. All the participants' other 2025 annual additions are
-- included first. Capacity is a ceiling, subject separately to §401(a)(4).
def available415 (x : AdditionInputs) : Option Nat := do
  let current ← measuredAnnualAdditions x
  guard (current.excessContributions == 0 && current.excessGratuitous == 0)
  let limit := min (70000 - x.separateMedical) (annualSupplement x x.difficultyCare).2
  return limit - subjectAnnualAmount x

def releaseAmounts (x : ReplacementRelease) : Option (Nat × Nat × Nat) := do
  let own ← available415 x.recipient
  let pool := x.principal+x.allocableIncome
  let first := min pool own
  if x.time == .transferYear then return (first,0,pool-first)
  let others ← x.otherEligibleParticipants.mapM available415
  let second := min (pool-first) others.sum
  return (first,second,pool-first-second)

def releaseTerms (x : ReplacementRelease) : Findings :=
  match releaseAmounts x with
  | none => [showIf true (.missing "Reconcile §415 additions and compensation before this allocation")]
  | some (first,others,left) =>
    [showIf true (.units "room for the original allocation in dollars" first),
     showIf (x.time == .transferYear) (.duty "Allocate in the transfer year or credit a suspense account with at least ratable allocation over seven plan years"),
     showIf (x.time != .transferYear) (.units "reallocate to other eligible participants in dollars" others),
     showIf (x.time == .lastSuspenseYear) (.units "leave for the original participant under §415 in dollars" left),
     showIf (x.time == .replacementTerminates) (.units "unallocable employer reversion in dollars" left),
     showIf (x.time == .transferYear && left > 0) (.barred "Immediate allocation of the excess to this participant"),
     showIf true (.reference "US:4980/d/4/A")]

def recipientYear (prior : Nat) : AdditionInputs :=
  {employer := prior, employee := 0, forfeitures := 0, compensationIncludingDeferred := 95000,
   exclusionsAndAggregationVerified := true}

def terminationRelease : ReplacementRelease :=
  ⟨.transferYear,20000,0,recipientYear 50000,[recipientYear 66500]⟩
def releaseRule : ReviewEvidence.Rule := ReviewEvidence.rule releaseTerms terminationRelease

theorem no_suspense_and_other_accounts_first :
    releaseAmounts terminationRelease = some (20000,0,0) ∧
    releaseAmounts {terminationRelease with
      time := .lastSuspenseYear, allocableIncome := 100, recipient := recipientYear 55000} =
        some (15000,3500,1600) ∧
    releaseAmounts {terminationRelease with recipient := recipientYear 70001} = none := by decide +kernel

-- Common units throughout each rate column. Include all nonexcludable
-- employees in the testing group, even those who receive no benefit.
structure RateClass where
  count : Nat
  ownershipBP : Nat
  priorCompensation : Nat
  inTopPaidGroup : Bool
  benefits : Bool
  normalAccrualOrAllocation : Nat
  mostValuableAccrual : Nat
  deriving Repr, ToJson, FromJson

def ratePasses (db topElection : Bool) (classes : List RateClass) :=
  let high (r : RateClass) := EmployeePlan.highPay r.ownershipBP r.priorCompensation topElection r.inTopPaidGroup
  let count (p : RateClass → Bool) := ((classes.filter p).map (·.count)).sum
  !classes.isEmpty && count (·.benefits) > 0 && classes.all (fun h =>
    if !high h || !h.benefits || h.count == 0 then true else
      let group (p : RateClass) := p.benefits && p.normalAccrualOrAllocation ≥ h.normalAccrualOrAllocation &&
        (!db || p.mostValuableAccrual ≥ h.mostValuableAccrual)
      EmployeePlan.broadCoverage ⟨count high,count (fun p => high p && group p),
        count (fun p => !high p),count (fun p => !high p && group p),false,0,0⟩)

inductive AnnualReversionChange where
  | benefit (before : BenefitCeiling) (straightLifeIncrease payoutIncrease : Nat)
  | addition (before : AdditionInputs) (principal income : Nat)
  deriving Repr, ToJson, FromJson

structure RevisedParticipant where
  change : AnnualReversionChange
  ratesAfterChange : List RateClass
  topPaidElection : Bool
  -- Factual scope of the current-employee rate test below.
  currentEmployeesIdenticalRightsTermsAndTiming : Bool
  specialSeparateParticipationRulePrescribed : Bool
  deriving Repr, ToJson, FromJson

def annualExcess : AnnualReversionChange → Option Nat
  | .benefit b annuity payout =>
    annualBenefitFailure {b with
      straightLifeAnnual := b.straightLifeAnnual + annuity
      actualRetirementPayout := b.actualRetirementPayout + payout}
  | .addition a principal income =>
    (measuredAnnualAdditions {a with employer := a.employer + principal + income}).map
      (fun v => v.excessContributions + v.excessGratuitous)

def changeTerms (x : RevisedParticipant) : Findings :=
  let db := match x.change with | .benefit .. => true | _ => false
  let ratios := ratePasses db x.topPaidElection x.ratesAfterChange
  let standard := ratios && x.currentEmployeesIdenticalRightsTermsAndTiming
  let separate := x.specialSeparateParticipationRulePrescribed
  [showIf true (.finding "Every HCE rate group meets the §410(b) percentage test" ratios),
   showIf (!standard) (.missing "Alternative §410(b) test or separate evidence of nondiscriminatory benefit rights, features and timing"),
   showIf (db && standard && !separate) (.right "Do not apply a new §415(b)(5)(D) participation period to this increase"),
   showIf (db && separate) (.duty "Apply the prescribed participation period to the benefit change")] ++
  match annualExcess x.change with
  | none => [showIf true (.missing "Participant's combined annual additions or adjusted annual benefit limits")]
  | some n => [showIf true (.units "excess over aggregate 2025 §415 limits in dollars" n),
               showIf (n > 0) (.barred "Increase or allocation resulting in a §415 failure")]

def replacementRates : List RateClass :=
  [⟨10,0,155001,false,true,5,6⟩,⟨63,0,155000,false,true,5,6⟩,⟨27,0,85000,false,true,4,6⟩]

def changeRule : ReviewEvidence.Rule := ReviewEvidence.rule changeTerms
  ⟨.addition (recipientYear 50000) 20000 0,replacementRates,false,true,false⟩

theorem income_counts_and_seventy_percent :
    annualExcess (.addition (recipientYear 50000) 20000 1) = some 1 ∧
    ratePasses true false replacementRates ∧
    !ratePasses true false (replacementRates ++ [⟨1,0,85000,false,true,5,5⟩]) ∧
    ratePasses false false (replacementRates ++ [⟨1,0,85000,false,true,5,5⟩]) := by decide +kernel

structure BenefitCashflow where
  amountDollars : Nat
  -- Present-value factors, including mortality, from the plan's
  -- termination liability schedule for this stream of benefits.
  liabilityFactorNumerator : Nat
  liabilityFactorDenominator : Nat
  deriving Repr, ToJson, FromJson

structure TerminationValues where
  endOfPlan : Date
  liabilityValuationDate : Date
  accruedIncreases : List BenefitCashflow
  maximumReversion : Nat
  actualTransfer : Nat
  amendmentAdopted : Date
  amendmentEffective : Date
  deriving Repr, ToJson, FromJson

def discountedTransfer (x : TerminationValues) : Option (Rat × Rat) := do
  guard (x.endOfPlan.valid && x.liabilityValuationDate == x.endOfPlan &&
    x.amendmentAdopted.valid && x.amendmentEffective.valid &&
    x.accruedIncreases.all (fun p => p.liabilityFactorDenominator > 0))
  let pv := (x.accruedIncreases.map fun p =>
    Rat.divInt (p.amountDollars * p.liabilityFactorNumerator) p.liabilityFactorDenominator).sum
  let timely := x.amendmentAdopted.stamp ≤ x.endOfPlan.stamp &&
    x.endOfPlan.stamp ≤ (California.Statute.plusDays 59 x.amendmentAdopted).stamp &&
    x.amendmentEffective == x.endOfPlan
  return (pv,max 0 (Rat.divInt x.maximumReversion 4 - (if timely then pv else 0)))

def valuationTerms (x : TerminationValues) : Findings :=
  match discountedTransfer x with
  | none => [showIf true (.missing "Termination-date liability factors and amendment dates")]
  | some (pv,required) =>
    [showIf true (.ratio pv.num pv.den), showIf true (.ratio required.num required.den),
     showIf true (.finding "Direct transfer meets the §4980(d)(2)(B) amount test" (x.actualTransfer ≥ required)),
     showIf true (.finding "Aggregate value reaches the separate 20% pro rata amount test" (5*pv ≥ x.maximumReversion))]

def terminationBasis : TerminationValues :=
  ⟨⟨2025,1,3⟩,⟨2025,1,3⟩,[⟨6000,5,6⟩],100000,20000,⟨2024,11,5⟩,⟨2025,1,3⟩⟩
def valuationRule : ReviewEvidence.Rule := ReviewEvidence.rule valuationTerms terminationBasis

theorem discounted_amendment_requires_same_day :
    discountedTransfer terminationBasis = some (5000,20000) ∧
    discountedTransfer {terminationBasis with amendmentAdopted := ⟨2024,11,4⟩} = some (5000,25000) ∧
    discountedTransfer {terminationBasis with liabilityValuationDate := ⟨2025,1,2⟩} = none := by decide +kernel

structure RelatedEmployer where
  relation : EmployerRelationships
  services : Option BenefitWorkforce
  parentVotingOrValueBP : Nat
  aggregationOrder414o : Bool
  activeInTerminatedStillEmployed : Nat
  activeInBothStillEmployed : Nat
  deriving Repr, ToJson, FromJson

def RelatedEmployer.joined (x : RelatedEmployer) :=
  x.parentVotingOrValueBP ≥ 8000 || x.relation.corporate1563 ||
  aggregateChurch414 x.relation x.relation.commonControl ||
  x.services.any (affiliatedEmployer414 x.relation) || x.aggregationOrder414o

structure RetainedWorkers where
  employer : ReturnedAssets
  otherEmployers : List RelatedEmployer
  deriving Repr, ToJson, FromJson

def jointReplacement (x : RetainedWorkers) : Option ReturnedAssets := do
  let base := x.employer.retirement
  guard (base.alsoActiveInReplacement ≤ base.employedActive && x.otherEmployers.all (fun p =>
    p.activeInBothStillEmployed ≤ p.activeInTerminatedStillEmployed && p.parentVotingOrValueBP ≤ 10000))
  let joined := x.otherEmployers.filter RelatedEmployer.joined
  let employed := base.employedActive + (joined.map (·.activeInTerminatedStillEmployed)).sum
  let active := base.alsoActiveInReplacement + (joined.map (·.activeInBothStillEmployed)).sum
  return {x.employer with retirement := {base with employedActive := employed, alsoActiveInReplacement := active}}

def participationTerms (x : RetainedWorkers) : Findings :=
  match jointReplacement x with
  | none => [showIf true (.missing "Consistent single-counted participants and parent ownership after §1563 attribution")]
  | some assets =>
    let r := assets.retirement
    [showIf true (.units "formerly active and still employed in group" r.employedActive),
     showIf true (.units "active in replacement plan" r.alsoActiveInReplacement),
     showIf true (.finding "95% group participation test" (100*r.alsoActiveInReplacement ≥ 95*r.employedActive)),
     showIf true (.cents (employerReversionTax assets))]

def twoPlans (parentBP : Nat) : RetainedWorkers :=
  let original := offsetBenefits 59
  ⟨{original with retirement := {original.retirement with employedActive := 99, alsoActiveInReplacement := 94}},
   [⟨{},none,parentBP,false,1,1⟩]⟩

def participationRule : ReviewEvidence.Rule := ReviewEvidence.rule participationTerms (twoPlans 8000)

theorem corporate_group_crosses_ninety_five :
    (jointReplacement (twoPlans 8000)).map employerReversionTax = some 1500000 ∧
    (jointReplacement (twoPlans 7999)).map employerReversionTax = some 3750000 := by decide +kernel

end TaxLaw.ReviewProcedure
