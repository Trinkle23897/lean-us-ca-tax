import TaxLaw.Residency

/-! Nonresident intervals on Schedule CA (540NR). These are tests
    about *sourcing*. Worldwide income may still set the rate. -/
namespace TaxLaw.Situs
open Lean SourceReading

/-- §17951(b). The classification means that this income is protected
    under the cited federal law, not merely that the payee has this job. -/
inductive Protection where
  | notProtected | seaman11108 | rail11502 | motor14503 | air40116 | military571
  deriving DecidableEq, Repr, ToJson, FromJson

structure Gross where
  nonresident : Bool
  fromCalifornia : Int
  protection : Protection

def gross (x : Gross) :=
  if x.protection == .notProtected then x.fromCalifornia else 0

theorem federal_protection (x : Gross) :
    gross x = if x.protection != .notProtected then 0 else x.fromCalifornia := by
  unfold gross; grind

def grossRule : Article "CA:17951" :=
  ⟨checked (·.nonresident) (fun x => x.protection != .notProtected)
    (·.fromCalifornia) (fun _ => 0) gross (fun x _ => federal_protection x)⟩

structure Intangible where
  businessSitus : Bool
  localTradesOrBrokerOrders : Bool
  regularSystematicContinuousBusiness : Bool
  profitOrGainFromThatActivity : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def trading (i : Intangible) :=
  i.localTradesOrBrokerOrders && i.regularSystematicContinuousBusiness && i.profitOrGainFromThatActivity

def inState (i : Intangible) := i.businessSitus || trading i

theorem irrespective_of_situs (i : Intangible) :
    inState i = true ↔ i.businessSitus = true ∨
      (i.localTradesOrBrokerOrders = true ∧ i.regularSystematicContinuousBusiness = true ∧
        i.profitOrGainFromThatActivity = true) := by simp [inState,trading,and_assoc]

def intangibleRule : Article "CA:17952" :=
  ⟨checked (fun _ => true) trading (·.businessSitus) (fun _ => true) inState (by
    intro x _; unfold inState; cases trading x <;> simp)⟩

structure Ratios where
  qualifiedSecurityCost : Nat
  financialDeposits : Nat
  necessaryOfficeAndEquipmentCost : Nat
  allAssetCost : Nat
  interestDividendsAndQualifyingGains : Nat
  grossIncome : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def eligibleCost (r : Ratios) := r.qualifiedSecurityCost + r.financialDeposits + r.necessaryOfficeAndEquipmentCost
def consistent (r : Ratios) :=
  0 < r.allAssetCost && 0 < r.grossIncome && eligibleCost r ≤ r.allAssetCost &&
  r.interestDividendsAndQualifyingGains ≤ r.grossIncome

def investmentEntity (r : Ratios) :=
  9*r.allAssetCost ≤ 10*eligibleCost r && 9*r.grossIncome ≤ 10*r.interestDividendsAndQualifyingGains

theorem two_tests (r : Ratios) : investmentEntity r = true ↔
    90*r.allAssetCost ≤ 100*eligibleCost r ∧
    90*r.grossIncome ≤ 100*r.interestDividendsAndQualifyingGains := by
  simp only [investmentEntity,Bool.and_eq_true,decide_eq_true_eq]; omega

inductive Instrument where
  | stockOrConvertible | bondOrDebt | currencyOrConvertibleForeign
  | agencySecuredMortgageOrAssetBacked | repoOrLoanParticipation
  | currencyContract | indexOrSimilarSecurityOrFuture
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Asset where
  | listed (instrument : Instrument)
  | optionOn (instrument : Instrument)
  | regulatedFuture
  | partnershipInterest (underlying : Ratios)
  | other (statusIndependentlyEstablished : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

def qualifying : Asset → Bool
  | .partnershipInterest u => investmentEntity u
  | .other b => b
  | _ => true

inductive Owner where
  | direct (onlyLocalContactIsBrokerDealerOrAdviser : Bool)
  | partner (distributing : Ratios)
  | beneficiary (estateOrTrust : Ratios) (onlyThroughCorporateFiduciaryAccount : Bool)
  | unitHolder851
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Receipt where
  | interest | ordinaryDividend | qualifiedDividend | short | long | other
  deriving Repr, DecidableEq, ToJson, FromJson

def passes (receipt : Receipt) : Owner → Bool
  | .direct b => b
  | .partner r => investmentEntity r
  | .beneficiary r b => investmentEntity r && b
  | .unitHolder851 => receipt == .ordinaryDividend || receipt == .qualifiedDividend

structure Investment where
  asset : Asset
  owner : Owner
  receipt : Receipt
  linksToDistinctLocalBusinessWithInterest : Bool
  acquiredWithLocalBusinessWorkingCapital : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def valid (i : Investment) :=
  let asset := match i.asset with | .partnershipInterest r => consistent r | _ => true
  let owner := match i.owner with | .partner r | .beneficiary r _ => consistent r | _ => true
  asset && owner

def eligible (i : Investment) :=
  qualifying i.asset && i.receipt != .other && passes i.receipt i.owner

def business (i : Investment) :=
  i.linksToDistinctLocalBusinessWithInterest || i.acquiredWithLocalBusinessWorkingCapital

def excluded (i : Investment) := eligible i && !business i

theorem investment_override (i : Investment) :
    Rules.Clauses (eligible i) (business i) false true false (excluded i) := by
  unfold Rules.Clauses excluded; grind

def investmentRule : Article "CA:17955" :=
  ⟨checked eligible business (fun _ => true) (fun _ => false) excluded
    (by intro i h; simp [excluded,h])⟩

def share (a : Int) (here : Bool) (p : Intangible) (i : Investment) :=
  California.Sourcing.intangible a here p.businessSitus (trading p) (excluded i)

theorem investor_priority (a : Int) (here : Bool) (p : Intangible) (i : Investment) :
    share a here p i = if here then a else if excluded i then 0 else if inState p then a else 0 := by
  unfold share California.Sourcing.intangible inState; grind

-- §17953. For intangible income use the *beneficiary's* situs test.
-- For other kinds pass only income traced to an in-state source.
structure Distribution where
  nonresidentBeneficiary : Bool
  distributedOrDistributable : Bool
  tracedCA : Int
  intangible : Option (Int × Intangible)

def traced (d : Distribution) : Int :=
  match d.intangible with | some (a,p) => if inState p then a else 0 | none => d.tracedCA

def trustRule : Article "CA:17953" :=
  ⟨checked (fun d => d.nonresidentBeneficiary && d.distributedOrDistributable)
      (fun d => d.intangible.isSome) (·.tracedCA) traced traced
      (by intro d _; cases h : d.intangible <;> simp [traced,h])⟩

theorem distributed_investment (a : Int) (p : Intangible) (i : Investment) (n : Int) :
    (if excluded i then 0 else traced ⟨true,true,n,some (a,p)⟩) = share a false p i := by
  rw [investor_priority]; rfl

-- §17952.5(b)(9). Periodicity ignores permissible predetermined
-- limitations and cost-of-living (or similar) adjustments.
structure Benefits where
  equalIgnoringPermittedAdjustments : Bool
  atLeastAnnual : Bool
  lifeOrJointLifeOrExpectancies : Bool
  periodYears : Nat
  afterRelevantEmploymentEnds : Bool
  solelyExcessOverListedPlanLimits : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def pattern (b : Benefits) :=
  (b.equalIgnoringPermittedAdjustments && b.atLeastAnnual &&
    (b.lifeOrJointLifeOrExpectancies || 10 ≤ b.periodYears)) ||
  (b.afterRelevantEmploymentEnds && b.solelyExcessOverListedPlanLimits)

inductive Plan where
  | exempt401a | simplified408k | annuity403a | contract403b | individual7701a37
  | eligible457 | governmental414d | trust501c18 | uniformed1401
  | nonqualified3121v2c (payment : Benefits)
  | partner7701a2 (retiredUnderAgreement written priorService inEffectImmediatelyBefore : Bool)
      (payment : Benefits)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

def qualified : Plan → Bool
  | .other => false
  | .nonqualified3121v2c b => pattern b
  | .partner7701a2 r w p e b => r && w && p && e && pattern b
  | _ => true

structure Retirement where
  nonresidentAtReceipt : Bool
  received : Nat
  title4s114Effective : Bool
  plan : Plan

def canExclude (q : Retirement) :=
  q.nonresidentAtReceipt && q.received ≥ 19960101 && q.title4s114Effective && qualified q.plan

theorem retirement_period (b : Benefits) (e : b.equalIgnoringPermittedAdjustments)
    (a : b.atLeastAnnual) (life : b.lifeOrJointLifeOrExpectancies = false)
    (excess : b.solelyExcessOverListedPlanLimits = false) :
    qualified (.nonqualified3121v2c b) = true ↔ 10 ≤ b.periodYears := by
  simp [qualified,pattern,e,a,life,excess]

def retirementRule : Article "CA:17952.5" :=
  ⟨direct (fun q : Retirement => q.nonresidentAtReceipt && q.title4s114Effective && q.received ≥ 19960101)
     canExclude⟩

end TaxLaw.Situs
