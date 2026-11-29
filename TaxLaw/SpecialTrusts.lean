import TaxLaw.EstateTerm

namespace TaxLaw.TrustIncome
open Lean SourceReading

/-- One transfer. Residence, consideration disregarded under
    §679(a)(3), excluded compensation trusts, five-year lookback
    and presumptions are resolved before applying these rules. -/
structure Foreign where
  treatedUSTransferToForeign : Bool
  trustNotEstate : Bool
  propertyCost : Nat
  propertyValue : Nat
  excludedCompensationTrust : Bool
  transferAtDeath : Bool
  fullConsiderationAfterNoteRestrictions : Bool
  noUSUseOrAccumulationOrTerminationBenefit : Bool
  discretionSideArrangementIndirectOrBorrowedUse : Bool
  unrebuttedAdministrativeFinding : Bool
  usBeneficiaryNewThisYear : Bool
  attributablePriorUNI : Nat
  deemedOwnerOtherGrounds : Bool
  independent684RegulatoryException : Bool
  entirePortionAndExceptionsVerified : Bool
  deriving Repr, FromJson, ToJson

def usBeneficiary (x : Foreign) :=
  !x.noUSUseOrAccumulationOrTerminationBenefit ||
  x.discretionSideArrangementIndirectOrBorrowedUse || x.unrebuttedAdministrativeFinding
def transferor (x : Foreign) :=
  x.treatedUSTransferToForeign && x.trustNotEstate && !x.excludedCompensationTrust &&
    !x.transferAtDeath && !x.fullConsiderationAfterNoteRestrictions && usBeneficiary x

def catchUp (x : Foreign) :=
  if transferor x && x.usBeneficiaryNewThisYear then x.attributablePriorUNI else 0

def outboundGain (x : Foreign) :=
  if !x.treatedUSTransferToForeign || x.independent684RegulatoryException ||
      (x.trustNotEstate && (transferor x || x.deemedOwnerOtherGrounds)) then 0
  else x.propertyValue-x.propertyCost

def overseas : Article "US:679" :=
  ⟨direct Foreign.entirePortionAndExceptionsVerified (fun x => (transferor x,catchUp x))⟩
def departure : Article "US:684" := ⟨direct Foreign.entirePortionAndExceptionsVerified outboundGain⟩
def sharesExchanged : Article "US:683" := ⟨direct
  (fun x : Bool × Bool × Nat × Nat => x.1 && !x.2.1) (fun x => x.2.2.1-x.2.2.2)⟩

theorem owned_portion (q : Foreign) (yes : transferor q) : outboundGain q = 0 := by
  have t : q.trustNotEstate = true := by simp only [transferor,Bool.and_eq_true] at yes; grind
  simp [outboundGain,t,yes]

structure Funeral where
  domestic : Bool
  eligibleBusinessContractAndUseOnly : Bool
  individualBeneficiariesAtDeathOnly : Bool
  contributionsByOrForThosePersons : Bool
  federalElection : Bool
  purchaserOtherwiseOwner : Bool
  purchaserOwnershipFailedByDeathOnlyDaysAgo : Option Nat
  ordinaryInterests : List Nat

def funeral (x : Funeral) :=
  x.domestic && x.eligibleBusinessContractAndUseOnly && x.individualBeneficiariesAtDeathOnly &&
    x.contributionsByOrForThosePersons && x.federalElection &&
    (x.purchaserOtherwiseOwner || x.purchaserOwnershipFailedByDeathOnlyDaysAgo.any (· < 60))

def funeralSchedule (state : Bool) := direct funeral (fun x =>
  x.ordinaryInterests.map (fun (d : Nat) => if state then (California.schedule (California.bands .single) d).toNat
                                   else regular false d 0))
def burial : Article "US:685" := ⟨funeralSchedule false⟩
def burialCA : Article "CA:17760.5" := ⟨funeralSchedule true⟩

structure Four where
  top : Nat
  next : Nat
  third : Nat
  remaining : Nat
  deriving DecidableEq, Repr, ToJson

def classify (n a b c : Nat) := Four.mk (min n a) (min (n-a) b) (min (n-a-b) c) (n-a-b-c)

theorem balances (n a b c : Nat) :
    let v := classify n a b c
    v.top+v.next+v.third+v.remaining = n ∧
      (v.remaining > 0 → v.top = a ∧ v.next = b ∧ v.third = c) := by
  simp only [classify]; omega

/-- §646(e). Net of prior uses and adjusted corporate distributions. -/
structure Settlement where
  electedNativeAndQualified : Bool
  taxable : Nat
  incomeTaxPaid : Nat
  exempt103 : Nat
  priorEligible : Nat
  sponsorEP : Nat
  amount : Nat
def native : Article "US:646" := ⟨direct Settlement.electedNativeAndQualified (fun x =>
  classify x.amount (x.taxable-x.incomeTaxPaid+x.exempt103) x.priorEligible x.sponsorEP)⟩

structure Charity where
  oldTrustOrWillExecute : Nat
  oldTrustEligibleDateSpecificTermsAndSources : Bool
  estate : Bool
  termsAndUseAllow : Bool
  paid : Nat
  setAside : Nat
  deniedOther : Nat
  /-- Reduction after the special maximum allowed against
      unrelated business income per Reg. §1.681(a)-2. -/
  unrelatedExcess : Nat

def granted (ca : Bool) (x : Charity) :=
  let permitted := x.estate || (x.oldTrustEligibleDateSpecificTermsAndSources &&
    x.oldTrustOrWillExecute ≤ (if ca then 19701231 else 19691009))
  x.paid+(if permitted then x.setAside else 0)-x.deniedOther-(if x.estate then 0 else x.unrelatedExcess)

def charitable : Article "US:681" := ⟨direct Charity.termsAndUseAllow (granted false)⟩
def grantCA : Article "CA:17736" := ⟨direct Charity.termsAndUseAllow (granted true)⟩

end TaxLaw.TrustIncome
