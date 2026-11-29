import TaxLaw.DistributionReturn

namespace TaxLaw.Payout
open Lean SourceReading

inductive Relation where
  | partnerInMarriage | separatedByDecree | child | adopted | grandchild | parent | other
  deriving BEq, Repr, ToJson, FromJson

def family : Relation → Bool
  | .separatedByDecree | .other => false
  | _ => true

inductive Link where
  | byRelative (kin : Relation)
  | option
  | fromPartnershipEstateOrS (part whole : Nat)
  | fromNonexemptTrustToBeneficiary (actuarial total : Nat)
  | fromGrantorPortion
  | fromCorporation (interest allValue : Nat)
  | toPartnershipEstateOrS
  | toNonexemptTrust (contingent : Bool) (most trustValue : Nat)
  | toGrantorTrust
  | toCorporation (interest allValue : Nat)
  deriving Repr, ToJson, FromJson

inductive Mode where
  | direct | relative | option | fromEntity | toEntity
  deriving DecidableEq, Repr, ToJson

def direction : Link → Mode
  | .byRelative _ => .relative
  | .option => .option
  | .fromPartnershipEstateOrS .. | .fromNonexemptTrustToBeneficiary .. |
    .fromGrantorPortion | .fromCorporation .. => .fromEntity
  | _ => .toEntity

/-- A single non-overlapping path from the legal holder to the
    taxpayer. Exact fraction; options override kin for same interest.
    Ordinary §318 thresholds only, not a §304 override. -/
def fraction : Link → Nat × Nat
  | .byRelative k => if family k then (1,1) else (0,1)
  | .fromPartnershipEstateOrS u all | .fromNonexemptTrustToBeneficiary u all => (u,all)
  | .fromCorporation u all => if 2*u ≥ all then (u,all) else (0,1)
  | .toCorporation u all => if 2*u ≥ all then (1,1) else (0,1)
  | .toNonexemptTrust conditional v all => if conditional && 20*v ≤ all then (0,1) else (1,1)
  | _ => (1,1)

def linkOK : Link → Bool
  | .fromPartnershipEstateOrS u a | .fromNonexemptTrustToBeneficiary u a |
    .fromCorporation u a | .toCorporation u a | .toNonexemptTrust _ u a => a > 0 && u ≤ a
  | _ => true

def canContinue (a b : Mode) :=
  !(a == .relative && b == .relative) && !(a == .toEntity && b == .fromEntity)

def walk (fromMode : Mode) : List Link → Nat × Nat
  | [] => (1,1)
  | k::tail =>
    let m := direction k
    if canContinue fromMode m then
      let p := walk m tail
      let q := fraction k
      (p.1*q.1,p.2*q.2)
    else (0,1)

def deemed : Article "US:318" := ⟨direct (fun p : List Link => p.all linkOK) (walk .direct)⟩

theorem no_family_chain (a b : Relation) (tail : List Link) :
    (walk .direct (.byRelative a :: .byRelative b :: tail)).1 = 0 := by
  simp [walk,direction,canContinue]

theorem not_through_partnership (p w : Nat) :
    (walk .direct [.toPartnershipEstateOrS,.fromPartnershipEstateOrS p w]).1 = 0 := by rfl

theorem contingent_five (x : Nat) :
    fraction (.toNonexemptTrust true x (20*x)) = (0,1) := by simp [fraction]

structure Holding where
  owned : Nat
  outstanding : Nat
  deriving Repr, ToJson, FromJson

def falls (before after : Holding) :=
  decide (5*after.owned*before.outstanding < 4*before.owned*after.outstanding)

structure Control where
  voteBefore : Holding
  voteAfter : Holding
  commonBefore : Holding
  commonAfter : Holding
  partOfProhibitedPlan : Bool

def disproportionate (c : Control) :=
  2*c.voteAfter.owned < c.voteAfter.outstanding && falls c.voteBefore c.voteAfter &&
    falls c.commonBefore c.commonAfter && !c.partOfProhibitedPlan

theorem exactly_eighty (a b : Holding) (h : 5*b.owned*a.outstanding = 4*a.owned*b.outstanding) :
    falls a b = false := by simp [falls,h]

structure Waiver where
  noInterestExceptCreditor : Bool
  agreementNoticeAndRecords : Bool
  disallowedTransferInPriorTenYears : Bool
  notPrincipalTaxAvoidancePurpose : Bool
  subsequentAcquisitionWithinTenYearsNotInherited : Bool
  entityConditionsIfAny : Bool
  deriving Repr, ToJson, FromJson

def canWaive (x : Waiver) := x.noInterestExceptCreditor && x.agreementNoticeAndRecords &&
  (!x.disallowedTransferInPriorTenYears || x.notPrincipalTaxAvoidancePurpose) && x.entityConditionsIfAny

structure Redemption where
  notEssentiallyEquivalent : Bool
  control : Control
  allStockTerminatedIgnoringFamily : Bool
  familyRequired : Bool
  waiver : Waiver
  noncorporate : Bool
  withinYearOfPlanOrNext : Bool
  corporateContractionProved : Bool
  terminatesQualifiedBusinessAndMaintainsAnother : Bool
  demandRedemptionOpenPublicRIC : Bool

def independent (r : Redemption) := r.notEssentiallyEquivalent || disproportionate r.control ||
  (r.noncorporate && r.withinYearOfPlanOrNext &&
    (r.corporateContractionProved || r.terminatesQualifiedBusinessAndMaintainsAnother))

def relyOnWaiver (r : Redemption) :=
  r.allStockTerminatedIgnoringFamily && r.familyRequired && canWaive r.waiver && !independent r

def reopened (r : Redemption) := relyOnWaiver r && r.waiver.subsequentAcquisitionWithinTenYearsNotInherited

def exchange (r : Redemption) :=
  independent r || r.demandRedemptionOpenPublicRIC ||
    (r.allStockTerminatedIgnoringFamily && (!r.familyRequired || (canWaive r.waiver && !reopened r)))

def classify : Article "US:302" := ⟨direct (fun _ => true)
  (fun r => (exchange r,relyOnWaiver r,reopened r))⟩

def extended (corporate : Bool) :=
  direct (fun i : Redemption × California.Date => reopened i.1 && i.2.valid && (ISO.afterMonths i.2 12).valid)
    (fun i => (if corporate then "Chapter4Part10.2" else "19057And19371", ISO.afterMonths i.2 12))

def period : Article "CA:17322" := ⟨extended false⟩
def periodCorporate : Article "CA:24453" := ⟨extended true⟩

theorem independent_ground (r : Redemption) (alt : independent r = true) :
    exchange r = true ∧ reopened r = false := by simp [exchange,reopened,relyOnWaiver,alt]

end TaxLaw.Payout
