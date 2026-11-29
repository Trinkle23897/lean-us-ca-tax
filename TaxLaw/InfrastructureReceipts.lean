import TaxLaw.RuralLending

namespace TaxLaw.Lender
open SourceReading

/-- The separate lease terms include only renewal periods counted
    under the respective depreciation rules. -/
structure Buildout where
  federalTermMonths168 : Nat
  stateTermMonths24349 : Nat
  inRetailSpaceServingGeneralPublic : Bool
  fromLessorForBusinessNonresidentialWork : Bool
  revertsAtTermination : Bool
  amountOrRentReduction : Nat
  qualifyingSpent : Nat

structure Allowance where
  exempt : Nat
  nonresidentialLessorProperty : Bool
  lesseeAndLessorReport : Bool
  depreciationRule : String

def lease (ca : Bool) (x : Buildout) :=
  let n := if ca then x.stateTermMonths24349 else x.federalTermMonths168
  n > 0 && n ≤ 180 && x.inRetailSpaceServingGeneralPublic &&
  x.fromLessorForBusinessNonresidentialWork && x.revertsAtTermination

def allowance (ca : Bool) (x : Buildout) : Allowance :=
  let amt := min x.amountOrRentReduction x.qualifyingSpent
  ⟨amt,amt != 0,true,if ca then "CA:24349(e)(2)" else "US:168(i)(8)(B)"⟩

theorem lease_equivalence (x : Buildout) (e : x.stateTermMonths24349 = x.federalTermMonths168) :
    lease true x = lease false x ∧ (allowance false x).exempt ≤ x.qualifyingSpent := by
  simp [lease,e,allowance]; omega

def tenant : Article "US:110" := ⟨direct (lease false) (allowance false)⟩
def businessTenant : Article "CA:24309.5" := ⟨direct (lease true) (allowance true)⟩

structure PublicIncome where
  publicUtilityOrEssentialFunction : Bool
  accruesToStateSubdivisionOrDC : Bool
  accruesToPossessionGovernmentOrSubdivision : Bool
  amount : Nat

def government : Article "US:115" := ⟨direct
  (fun x => x.accruesToPossessionGovernmentOrSubdivision ||
    (x.publicUtilityOrEssentialFunction && x.accruesToStateSubdivisionOrDC)) PublicIncome.amount⟩

structure Capital where
  corporation : Bool
  capitalApartFromStatutoryBar : Bool
  governmentalOrCivicOtherThanAsShareholder : Bool
  fromCustomerOrPotentialCustomerAsSuch : Bool
  aidInConstructionExcludingStartOrStopCharges : Bool
  regulatedUtilityRequiredToServePublicWaterOrSewer : Bool
  claimedAsConstructionAid118c1Ai : Bool
  excludedFromRateBase : Bool
  protectiveGovernmentCapital : Bool
  waterOrSewerFacilities : Bool
  received : Nat
  properlyAllocatedTangible1231SameOrLikePropertySpent : Nat
  useBps : Nat
  spentByEndOfSecondFollowingTaxYearWithRecords : Bool

def spent (x : Capital) :=
  x.received ≤ x.properlyAllocatedTangible1231SameOrLikePropertySpent && 8000 ≤ x.useBps &&
    x.useBps ≤ 10000 && x.spentByEndOfSecondFollowingTaxYearWithRecords
def utility (x : Capital) :=
  x.regulatedUtilityRequiredToServePublicWaterOrSewer && x.excludedFromRateBase &&
  (if x.aidInConstructionExcludingStartOrStopCharges then x.waterOrSewerFacilities || spent x
   else x.protectiveGovernmentCapital)
def commonCapital (x : Capital) :=
  x.capitalApartFromStatutoryBar && !x.governmentalOrCivicOtherThanAsShareholder &&
  !x.fromCustomerOrPotentialCustomerAsSuch && !x.aidInConstructionExcludingStartOrStopCharges

structure Treatment where
  exclude : Nat
  propertyBasisZeroAndNoDeductionOrCredit : Bool
  minYearsFromNotificationForClaimedConstructionAid : Option Nat
  deriving DecidableEq

def exemptCapital (x : Capital) : Treatment :=
  let aid := x.aidInConstructionExcludingStartOrStopCharges
  ⟨if utility x || commonCapital x then x.received else 0, utility x && aid,
   if x.claimedAsConstructionAid118c1Ai then some 3 else none⟩

theorem missing_spending (x : Capital) (a : x.aidInConstructionExcludingStartOrStopCharges = true)
    (claim : x.claimedAsConstructionAid118c1Ai = true) (w : x.waterOrSewerFacilities = false) (s : spent x = false) :
    exemptCapital x = ⟨0,false,some 3⟩ := by simp [exemptCapital,commonCapital,utility,a,claim,w,s]

def companyCapital : Article "US:118" := ⟨direct Capital.corporation exemptCapital⟩

/-- One dollar range of one corporate receipt, with overlapping
    qualifying amounts reconciled first under the controlling article.
    A reference alone conveys no amount. -/
structure Reconciled where
  provisionOfArticle2AndAmountVerified : Bool
  receipt : Nat
  exemptPortion : Nat

def remaining (x : Reconciled) := x.receipt-x.exemptPortion

theorem reconciliation (x : Reconciled) (e : x.exemptPortion ≤ x.receipt) :
    remaining x + x.exemptPortion = x.receipt := by unfold remaining; omega

def corporateExclusions : Article "CA:24301" :=
  ⟨direct (fun x => x.provisionOfArticle2AndAmountVerified && x.exemptPortion ≤ x.receipt) remaining⟩

end TaxLaw.Lender
