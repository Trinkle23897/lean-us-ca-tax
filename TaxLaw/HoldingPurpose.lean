import TaxLaw.HeldDividends

namespace TaxLaw.HeldCompany
open SourceReading Lean

def purpose (pficOrExempt : Bool) (x : Retained.Facts) : Option Bool :=
  if pficOrExempt || Retained.holding x then some false else Retained.avoidance x
def earningsReach : Article "US:532" :=
  ⟨direct (fun _ => true) (fun q : Bool × Retained.Facts => purpose q.1 q.2)⟩
def inference : Article "US:533" :=
  ⟨direct (fun _ => true) (fun z : Retained.Facts => (Retained.avoidance z,z.merelyHolding))⟩

structure Burden where
  taxCourtExcessNeedsDeficiency : Bool
  notifiedByRegisteredOrCertifiedMailBeforeNotice : Bool
  priorJeopardyAndDeficiencyWarning : Bool
  prescribedResponseDays : Nat
  daysToResponse : Option Nat
  inPetition : Bool
  supportedGroundStated : Bool

def governmentBears (s : Burden) :=
  !(s.notifiedByRegisteredOrCertifiedMailBeforeNotice || s.priorJeopardyAndDeficiencyWarning) ||
    (s.supportedGroundStated && (s.daysToResponse.any (· ≤ max 30 s.prescribedResponseDays) ||
      (s.priorJeopardyAndDeficiencyWarning && s.inPetition)))
def burdenOfProof : Article "US:534" :=
  ⟨direct Burden.taxCourtExcessNeedsDeficiency governmentBears⟩
theorem ground_specific (s : Burden) (n : s.notifiedByRegisteredOrCertifiedMailBeforeNotice)
    (g : !s.supportedGroundStated) : !governmentBears s := by simp_all [governmentBears]

structure Needs where
  reasonableIncludingAnticipated : Nat
  deathYearOrLater : Bool
  section303Maximum : Nat
  approvedRedemptionNeed : Nat
  legacyExcessHoldingsQualifiedRedemption : Nat
  anticipatedReasonableProductLoss : Nat
def reasonable (x : Needs) :=
  x.reasonableIncludingAnticipated + x.legacyExcessHoldingsQualifiedRedemption +
    x.anticipatedReasonableProductLoss +
    if x.deathYearOrLater then min x.section303Maximum x.approvedRedemptionNeed else 0
def redemptionNeed : Article "US:537" := ⟨direct (fun _ => true) reasonable⟩

structure Retention where
  facts : Retained.Facts
  beforeNOL : Int
  accruedTax : Nat
def retainedBase (q : Retention) := Retained.compute q.facts q.beforeNOL q.accruedTax
def cumulativeBase : Article "US:535" :=
  ⟨direct (fun q => (retainedBase q).levy == .accumulated) retainedBase⟩
def undistributedPHC : Article "US:545" :=
  ⟨direct (fun q => (retainedBase q).levy == .holding) retainedBase⟩
def thresholdsPHC : Article "US:542" :=
  ⟨direct Retained.Facts.verifiedIndependentCompanyAdjustmentsAttributionAndAccruals Retained.holding⟩

inductive Origin where
  | actual | throughEntity | optionRight | familyOrPartner
  deriving DecidableEq
def attributableByRelationship (via : Origin) := via != .familyOrPartner
def acquiredAs (adverseEffect family option : Bool) : Option Origin :=
  if !adverseEffect then none else if option then some .optionRight
  else if family then some .familyOrPartner else none
def traceStock : Article "US:544" :=
  ⟨direct (fun _ => true) (fun q : Bool × Bool × Bool × Origin =>
    acquiredAs q.1 (q.2.1 && attributableByRelationship q.2.2.2) q.2.2.1)⟩
theorem option_priority (p : Bool) :
    acquiredAs true p true = some .optionRight ∧
    !attributableByRelationship .familyOrPartner := by simp [acquiredAs,attributableByRelationship]

structure RentBook where
  ordinaryGross : Nat
  rentReceipts : Nat
  allocatedAllowableRentCosts : Nat
  passiveApartFromRentsServices : Nat
  contractOrDispositionReceiptsWithNamedOrDesignableProvider : Nat
  maximumValueBPPerformer : Nat
  deriving Repr, ToJson, FromJson

def adjustedRents (b : RentBook) := b.rentReceipts-b.allocatedAllowableRentCosts
def beforeRents (b : RentBook) :=
  b.passiveApartFromRentsServices + if b.maximumValueBPPerformer ≥ 2500
     then b.contractOrDispositionReceiptsWithNamedOrDesignableProvider else 0
def adjustedGross (b : RentBook) := b.ordinaryGross-b.rentReceipts+adjustedRents b
def excludeRent (b : RentBook) (dividends : Nat) :=
  2*adjustedRents b ≥ adjustedGross b && 10*dividends+b.ordinaryGross ≥ 10*beforeRents b
def classifiedIncome (b : RentBook) (dividends : Nat) :=
  beforeRents b + if excludeRent b dividends then 0 else adjustedRents b
def validBook (b : RentBook) :=
  b.maximumValueBPPerformer ≤ 10000 &&
    b.rentReceipts+b.passiveApartFromRentsServices+b.contractOrDispositionReceiptsWithNamedOrDesignableProvider
      ≤ b.ordinaryGross
def gross543 : Article "US:543" :=
  ⟨direct (fun q : RentBook × Nat => validBook q.1)
    (fun q => (adjustedGross q.1,classifiedIncome q.1 q.2))⟩

theorem no_more_holding_income (b : RentBook) (s t : Nat) (h : s ≤ t) :
    classifiedIncome b t ≤ classifiedIncome b s := by
  simp [classifiedIncome,excludeRent]; grind

end TaxLaw.HeldCompany
