import TaxLaw.TrustReturn

namespace TaxLaw.TrustIncome
open Lean SourceReading

structure Adverse where
  beneficialAndSubstantial : Bool
  harmedByActOrFailure : Bool
  statutoryRelatedOrSubordinate : Bool
  rebutsWithPreponderance : Bool

def adverse (s : Adverse) := s.beneficialAndSubstantial && s.harmedByActOrFailure
def subordinate (s : Adverse) := !adverse s && s.statutoryRelatedOrSubordinate &&
  !s.rebutsWithPreponderance

def affected : Article "US:672" := ⟨direct (fun _ => true) (fun s => (adverse s,subordinate s))⟩

/-- One relevant power over one defined portion per record.
    §672(e) spousal attribution and timing precede these tests. -/
structure Reversion where
  valueAtInception : Nat
  portionAtInception : Nat
  solelyBeforeAge21DeathLinealDescendantOwnsAllPresent : Bool
  deriving Repr, ToJson, FromJson

def reversion (x : Reversion) :=
  !x.solelyBeforeAge21DeathLinealDescendantOwnsAllPresent &&
    20*x.valueAtInception > x.portionAtInception

def reverts : Article "US:673" := ⟨direct (fun x => x.portionAtInception > 0) reversion⟩

inductive Exception674 where
  | none | unusedSupport | remoteUntilEvent | qualifyingWill | irrevocableCharity
  | corpusByStandardOrCurrentIncomeShare | distributeOrAccumulateForCurrentPerson
  | qualifyingMinorOrDisabled | principalAccounting
  deriving DecidableEq, Repr, FromJson, ToJson

structure Power where
  beneficialEnjoymentControlledWithoutAdverseParty : Bool
  listedException : Exception674
  canAddBeneficiariesBeyondAfterbornException : Bool
  trusteesOnlyPermittedPowers : Bool
  numberOfTrustees : Nat
  relatedAndSubservient : Nat
  grantorOrImputedExercises : Bool
  spouseLivingWithGrantor : Bool
  onlyIncomeWithAscertainableExternalStandard : Bool
  deriving Repr, FromJson, ToJson

def limited (x : Power) :=
  match x.listedException with
  | .none => false
  | .corpusByStandardOrCurrentIncomeShare | .distributeOrAccumulateForCurrentPerson |
    .qualifyingMinorOrDisabled => !x.canAddBeneficiariesBeyondAfterbornException
  | _ => true

def allowedTrustees (x : Power) :=
  x.trusteesOnlyPermittedPowers && x.numberOfTrustees > 0 && !x.grantorOrImputedExercises &&
   !x.canAddBeneficiariesBeyondAfterbornException &&
    (2*x.relatedAndSubservient ≤ x.numberOfTrustees ||
      (!x.spouseLivingWithGrantor && x.onlyIncomeWithAscertainableExternalStandard))

def enjoyment (x : Power) :=
  x.beneficialEnjoymentControlledWithoutAdverseParty && !limited x && !allowedTrustees x

def control : Article "US:674" := ⟨direct (fun x => x.relatedAndSubservient ≤ x.numberOfTrustees) enjoyment⟩

structure Administration where
  underpricedWithoutAdverseConsent : Bool
  canBorrowOnInadequateInterestOrSecurity : Bool
  lendingAnyPersonByAnotherTrustee : Bool
  grantorOrSpouseLoanOutstandingAtYearStart : Bool
  adequateInterestAndSecurityIndependentLender : Bool
  nonfiduciaryNoFiduciaryApproval : Bool
  significantVotingOrInvestmentControlOrSubstitution : Bool
  deriving Repr, FromJson, ToJson

def managerial (x : Administration) :=
  x.underpricedWithoutAdverseConsent ||
  (x.canBorrowOnInadequateInterestOrSecurity && !x.lendingAnyPersonByAnotherTrustee) ||
  (x.grantorOrSpouseLoanOutstandingAtYearStart && !x.adequateInterestAndSecurityIndependentLender) ||
  (x.nonfiduciaryNoFiduciaryApproval && x.significantVotingOrInvestmentControlOrSubstitution)

def administer : Article "US:675" := ⟨direct (fun _ => true) managerial⟩

structure Powers where
  revertsToGrantor : Reversion
  dispose : Power
  admin : Administration
  revestByGrantorOrNonadverse : Bool
  revestOnlyAfterExemptRemoteEventStillFuture : Bool
  benefitsGrantorOrSpouseWithoutAdverseConsent : Bool
  eligiblePolicyPremiumWithoutAdverseConsent : Bool
  incomeOnlyAfterExemptRemoteEventStillFuture : Bool
  currentSupportOfAnotherActuallyPaid : Nat
  otherCanVestAloneOrRetainsAfterRelease : Bool
  otherDisclaimedPromptlyOrOnlyUnexercisedSupport : Bool
  foreignTransferor679 : Bool
  currentInclusionOr672fException : Bool
  interest : Nat
  allOtherPowersAndOverridesReviewed : Bool
  deriving Repr, FromJson, ToJson

def revest (x : Powers) := x.revestByGrantorOrNonadverse && !x.revestOnlyAfterExemptRemoteEventStillFuture
def benefit (x : Powers) :=
  (x.benefitsGrantorOrSpouseWithoutAdverseConsent || x.eligiblePolicyPremiumWithoutAdverseConsent) &&
   !x.incomeOnlyAfterExemptRemoteEventStillFuture
def revocable : Article "US:676" := ⟨direct (fun _ => true) revest⟩
def paidGrantor : Article "US:677" := ⟨direct (fun _ => true) (fun x =>
  if benefit x then x.interest else min x.interest x.currentSupportOfAnotherActuallyPaid)⟩

def personalInterest (x : Powers) :=
  if x.foreignTransferor679 || reversion x.revertsToGrantor || enjoyment x.dispose ||
      managerial x.admin || revest x || benefit x then x.interest
  else min x.currentSupportOfAnotherActuallyPaid x.interest

structure OwnerSplit where
  byReversion : Bool
  byDisposal : Bool
  byManagement : Bool
  byRevocation : Bool
  byBenefits : Bool
  grantorOrTransferor : Nat
  otherIncomePower : Nat
  separateTrust : Nat
  deriving Repr, ToJson, DecidableEq

def incidence (x : Powers) :=
  let personal := personalInterest x
  let remainder := x.interest-personal
  let other := if x.otherCanVestAloneOrRetainsAfterRelease &&
    !x.otherDisclaimedPromptlyOrOnlyUnexercisedSupport then remainder else 0
  OwnerSplit.mk (reversion x.revertsToGrantor) (enjoyment x.dispose)
    (managerial x.admin) (revest x) (benefit x) personal other (remainder-other)

def covered (x : Powers) := x.allOtherPowersAndOverridesReviewed && x.currentInclusionOr672fException &&
  x.currentSupportOfAnotherActuallyPaid ≤ x.interest &&
  x.revertsToGrantor.portionAtInception > 0 && x.revertsToGrantor.valueAtInception ≤ x.revertsToGrantor.portionAtInception &&
  x.dispose.relatedAndSubservient ≤ x.dispose.numberOfTrustees

def otherOwner : Article "US:678" := ⟨direct covered (fun x => (incidence x).otherIncomePower)⟩
def attribution : Article "US:671" := ⟨direct covered incidence⟩

theorem single_owner (x : Powers) :
    let r := incidence x
    r.grantorOrTransferor+r.otherIncomePower+r.separateTrust = x.interest ∧
    (revest x = true → r.otherIncomePower = 0) := by
  simp only [incidence,personalInterest]; grind

def assignPowers (x : Powers) : Except String OwnerSplit := do
  if !covered x then throw "Review trust instrument, attribution, third-party approval, powers and the applicable portion"
  return incidence x

def interested (value : Nat) (persons := 2) : Powers :=
  ⟨⟨value,100000,false⟩,⟨true,.none,false,true,4,persons,false,false,false⟩,
   ⟨false,false,false,false,false,false,false⟩,false,false,false,false,false,0,true,false,false,true,40000,true⟩

theorem both_boundaries :
    (incidence (interested 5000)).otherIncomePower = 40000 ∧
    (incidence (interested 5001)).grantorOrTransferor = 40000 ∧
    (incidence (interested 5000 3)).grantorOrTransferor = 40000 := by decide +kernel

end TaxLaw.TrustIncome
