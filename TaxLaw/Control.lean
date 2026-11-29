import TaxLaw.Title
namespace TaxLaw.Title
open California Lean SourceReading

-- Voting control for corporations. For partnerships and LLCs
-- California Property Tax Rule 462.180(d)(1) requires both
-- capital and profit majorities. Include indirect attribution.
inductive Entity where | corporation | partnership | llc | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Interests where
  voteCapitalOrOtherBps : Nat
  profitsBps : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def majority (e : Entity) (p : Interests) :=
  p.voteCapitalOrOtherBps > 5000 &&
    ((e != .llc && e != .partnership) || p.profitsBps > 5000)

def plus (a b : Interests) : Interests :=
  ⟨a.voteCapitalOrOtherBps+b.voteCapitalOrOtherBps,a.profitsBps+b.profitsBps⟩

theorem both_interests (s : Interests) :
    majority .llc s = true ↔ s.voteCapitalOrOtherBps > 5000 ∧ s.profitsBps > 5000 := by
  simp [majority]

structure Affiliation where
  chainOfCorporationsOneParent : Bool
  allNonparents100PctVotingOwnedByGroupExceptDirectors : Bool
  parentDirect100PctInAtLeastOneExceptDirectors : Bool
  realPropertyBetweenMembers : Bool
  groupReorganization368AndCaliforniaNontaxable : Bool
  farmCreditAct1971 : Bool
  proofUnderPerjuryToAssessor : Bool

def sanctioned (x : Affiliation) :=
  x.farmCreditAct1971 || (x.chainOfCorporationsOneParent &&
    x.allNonparents100PctVotingOwnedByGroupExceptDirectors &&
    x.parentDirect100PctInAtLeastOneExceptDirectors &&
    (x.realPropertyBetweenMembers || x.groupReorganization368AndCaliforniaNontaxable))

structure Solar where
  active73 : Bool
  partnershipOrLLC : Bool
  beforePlacedInService : Bool
  developerAndUnrelatedContributors : Bool
  majorityTaxAttributes : Bool
  cumulativeCapitalOrProfitsMajority : Bool
  reductionAtAgreedYieldOrTerm : Bool
  developerObtainsBothMajorities : Bool
  initialInterestOrSubsequentAllocationNotSeparateSale : Bool
  priorFlipOnThisPortion : Bool
  deriving ToJson, FromJson, Repr

def flipped (x : Solar) :=
  x.active73 && x.partnershipOrLLC && x.beforePlacedInService &&
    x.developerAndUnrelatedContributors && x.majorityTaxAttributes && x.cumulativeCapitalOrProfitsMajority &&
    x.reductionAtAgreedYieldOrTerm && x.developerObtainsBothMajorities &&
    x.initialInterestOrSubsequentAllocationNotSeparateSale && !x.priorFlipOnThisPortion

def solarRule : Article "CA:64.1" :=
  ⟨direct flipped (fun _ => "Disregard §64(c)(1) control event on this system only. Other property remains subject to §64(c).")⟩

theorem only_one_flip (x : Solar) : flipped {x with priorFlipOnThisPortion := true} = false := by simp [flipped]

inductive Carveout where
  | none | spouse63 | partner62p | trust62d | proportional62a2 | affiliated64bOrFarmCredit
  deriving DecidableEq, Repr, ToJson, FromJson

def excludedFromCount (x : Carveout) :=
  x == .spouse63 || x == .partner62p || x == .trust62d || x == .proportional62a2

-- One assessed original-coowner cohort. A cumulative transfer
-- is NOT the acquirer's resulting ownership percentage.
structure Takeover where
  day : Date
  kind : Entity
  buyerBefore : Interests
  buyerAfter : Interests
  cohortInitial62a2Transfer : Option Date
  previousCountableFromOriginals : Interests
  thisTransferFromOriginals : Interests
  establishedExclusion : Carveout
  deriving ToJson, FromJson, Repr

def cumulative (p : Takeover) :=
  if excludedFromCount p.establishedExclusion then p.previousCountableFromOriginals
  else plus p.previousCountableFromOriginals p.thisTransferFromOriginals

def control (p : Takeover) := !majority p.kind p.buyerBefore && majority p.kind p.buyerAfter

def originals (p : Takeover) :=
  p.cohortInitial62a2Transfer.any (fun d => d.stamp ≥ 19750301 && d.stamp ≤ p.day.stamp) &&
    !majority p.kind p.previousCountableFromOriginals && majority p.kind (cumulative p)

def majorityToSole (p : Takeover) :=
  p.day.stamp ≥ 19960101 && p.kind == .partnership && majority p.kind p.buyerBefore &&
    p.buyerAfter == ⟨10000,10000⟩

inductive Report where
  | none | acquirer480_1 | entity480_2
  deriving Repr, DecidableEq, ToJson

def toReport (p : Takeover) :=
  if control p then Report.acquirer480_1 else if originals p then .entity480_2 else .none

structure Asset where
  belongsToExcludedCohort : Bool
  solar : Option Solar
  oldValueFactored : Nat
  market : Nat
  deriving ToJson, FromJson, Repr

def resets (p : Takeover) (asset : Asset) :=
  p.establishedExclusion == .none &&
   (if control p && !asset.solar.any flipped then true
    else originals p && asset.belongsToExcludedCohort)

theorem acquired_has_priority (p : Takeover) (parcel : Asset) (yes : control p)
    (ordinary : p.establishedExclusion = .none) (other : parcel.solar.any flipped = false) :
    toReport p = .acquirer480_1 ∧ resets p parcel = true := by
  simp [toReport,resets,yes,ordinary,other]

theorem previously_excluded_only (p : Takeover) (parcel : Asset)
    (no : control p = false) (old : originals p) (ordinary : p.establishedExclusion = .none) :
    resets p parcel = parcel.belongsToExcludedCohort ∧ toReport p = .entity480_2 := by
  simp [resets,toReport,no,old,ordinary]

theorem file_even_if_excluded (p : Takeover) (a : Asset) (yes : control p) (spouse : p.establishedExclusion = .spouse63) :
    resets p a = false ∧ toReport p = .acquirer480_1 ∧
    cumulative p = p.previousCountableFromOriginals := by
  simp [resets,toReport,yes,spouse,cumulative,excludedFromCount]

theorem sole_is_not_new_control (p : Takeover) (old : majorityToSole p) : control p = false := by
  unfold control majorityToSole at *; grind

inductive OwnershipQuestion where
  | shares (t : Takeover) (a : Asset)
  | cooperative (is61i : Bool)
  | affiliation (a : Affiliation)
  | information (partnershipBankCorporationNotExempt ownsInCA since1975OrAcquiredThisYearAboveHalf : Bool)

inductive OwnershipResult where
  | classified (report : Report) (day : Date) (resetParcel solePartner : Bool)
  | coOpInterest (under61i : Bool)
  | affiliate (qualifies proofSubmitted : Bool)
  | ftb (ask sendNamesAndAddressesToBOE : Bool)

def own : OwnershipQuestion → OwnershipResult
  | .shares t a => .classified (toReport t) t.day (resets t a) (majorityToSole t)
  | .cooperative yes => .coOpInterest yes
  | .affiliation a => .affiliate (sanctioned a) a.proofUnderPerjuryToAssessor
  | .information r own above => .ftb r (r && own && above)

def corporations : Article "CA:64" :=
  ⟨direct (fun _ => true) (fun t =>
    (own t,"Apply step-transaction doctrine. Continuity or dissolution immaterial. Holders immediately after qualifying §62(a)(2) transfer are original coowners."))⟩

end TaxLaw.Title
