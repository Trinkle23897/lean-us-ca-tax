import TaxLaw.StoreRecords
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean
structure PublicRecord where
  eligibleDeterminationOrSelfAssessmentAndRecordedLien : Bool
  eligibleRank : Nat
  outstandingCents : Nat
  delinquentDays : Nat
  litigated : Bool
  complyingWithAgreedArrangement : Bool
  filedForBankruptcy : Bool
  certifiedPreliminaryReturnReceiptRequestedDaysAgo : Option Nat
  paidOrArrangedTimely : Bool
  alreadyListed : Bool
  removedAfterArrangementThenDefaulted : Bool
  contactAndResolutionArranged : Bool
  verifiedActiveOrClosedAssetlessBankruptcy : Bool
  deemedUncollectible : Bool
  paidAndRequestsPublication : Bool
  deriving ToJson, FromJson, Repr
def excluded (q : PublicRecord) := q.litigated || q.complyingWithAgreedArrangement || q.filedForBankruptcy
def initial (q : PublicRecord) :=
  q.eligibleDeterminationOrSelfAssessmentAndRecordedLien && q.eligibleRank > 0 && q.eligibleRank ≤ 500 &&
  q.outstandingCents > 10000000 && q.delinquentDays > 90 && !excluded q
structure ListResult where
  qualifiesForInitialNotice : Bool
  firstListRequired : Bool
  expediteRemovalBusinessDays : Option Nat
  mustRelistWithoutNewNotice : Bool
  disclosePaymentsQuickly : Bool
  deriving ToJson, Repr, DecidableEq
def flags (q : PublicRecord) : ListResult :=
  let remove := q.contactAndResolutionArranged || q.verifiedActiveOrClosedAssetlessBankruptcy || q.deemedUncollectible
  ⟨initial q,initial q && !q.paidOrArrangedTimely &&
    q.certifiedPreliminaryReturnReceiptRequestedDaysAgo.any (· > 30),
   if q.alreadyListed && remove then some 5 else none,
   q.removedAfterArrangementThenDefaulted && !excluded q, q.alreadyListed && q.paidAndRequestsPublication⟩
def delinquencyList : Article "CA:7063" := ⟨onFacts flags⟩
theorem no_new_listing (q : PublicRecord)
    (smallOrProtected : q.outstandingCents ≤ 10000000 ∨ q.delinquentDays ≤ 90 ∨ excluded q) :
    (flags q).firstListRequired = false := by simp only [flags,initial]; grind

structure ListedInfo where
  actualList7063 : Bool
  identificationFieldsOnly : Bool
  licensingAndPurpose494_5 : Bool
  stateAgencyPurpose10295_4 : Bool
def disclose (licensing : Bool) :=
  direct (fun q : ListedInfo => q.actualList7063 && q.identificationFieldsOnly &&
    if licensing then q.licensingAndPurpose494_5 else q.stateAgencyPurpose10295_4)
    (fun _ => "May disclose. Recipient and current and former personnel restricted to same statutory purpose.")
def licensingInfo : Article "CA:7057" := ⟨disclose true⟩
def contractInfo : Article "CA:7057.5" := ⟨disclose false⟩
end TaxLaw.TraderRights
