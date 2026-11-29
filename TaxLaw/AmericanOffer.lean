import TaxLaw.HarrisKatz
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean
structure Closing where
  writtenByProperAuthorityForPersonOrRepresentedEstate : Bool
  approvedBySecretaryOrFTBItselfWithinAgreedTime : Bool
  fraud : Bool
  malfeasance : Bool
  materialFactMisrepresented : Bool
def conclusive (x : Closing) :=
  x.writtenByProperAuthorityForPersonOrRepresentedEstate &&
    x.approvedBySecretaryOrFTBItselfWithinAgreedTime && !x.fraud && !x.malfeasance && !x.materialFactMisrepresented
def irsClosing : Article "US:7121" := ⟨onFacts conclusive⟩
def ftbClosing : Article "CA:19441" := ⟨onFacts conclusive⟩

structure Offer where
  referredToJustice : Bool
  civil : Bool
  unpaidAssessmentAndAdditionsCents : Nat
  offeredCents : Nat
  countOfPayments : Nat
  firstProposedCents : Nat
  individual : Bool
  latestAvailableAGICents : Int
  applicablePovertyLevelCents : Nat
  prescribedFeeCents : Nat
  submitted : Date
  disputedInCourtExcludedDays : Nat
  firstRejectionOrReturnWithdrawalTermination : Option Date
  asOf : Date
  entireOfferDisregardedUnder7122g : Bool
  otherwiseProperPendingNoDiscretionaryOrAlternateWaivers : Bool
  deriving Repr, FromJson, ToJson
def lowIncome (q : Offer) :=
  q.individual && 2*q.latestAvailableAGICents ≤ (5*q.applicablePovertyLevelCents : Nat)
def upfront (q : Offer) :=
  if lowIncome q then 0 else if q.countOfPayments ≤ 5 then nearest q.offeredCents 20 else q.firstProposedCents
def defers (q : Offer) :=
  California.Statute.plusDays q.disputedInCourtExcludedDays (months q.submitted 24)
def writtenOpinion (q : Offer) := !q.civil || q.unpaidAssessmentAndAdditionsCents ≥ 5000000
def timelyPending (q : Offer) :=
  !q.referredToJustice && !q.entireOfferDisregardedUnder7122g && q.submitted.stamp ≥ 20060716 &&
  q.otherwiseProperPendingNoDiscretionaryOrAlternateWaivers &&
  (defers q).stamp ≤ q.asOf.stamp &&
  !q.firstRejectionOrReturnWithdrawalTermination.any (fun d => d.stamp < (defers q).stamp)
structure OfferResult where
  agency : String
  treasuryOpinionIfCompromisedBySecretary : Bool
  individualWaiver : Bool
  feeCents : Nat
  tenderCents : Nat
  subsequentDefaultMayBeWithdrawal : Bool
  nominalExtendedAnniversary : Date
  deemedAcceptedHere : Bool
  deriving Repr, ToJson, DecidableEq
def terms (q : Offer) : OfferResult :=
  let low := lowIncome q
  ⟨if q.referredToJustice then "Attorney General" else "Secretary",writtenOpinion q,low,
    if low then 0 else q.prescribedFeeCents,upfront q,q.countOfPayments > 5 && !low,defers q,timelyPending q⟩
def usOffer : Article "US:7122" := ⟨onFacts terms⟩
def irsOic (x : Offer) : Except String OfferResult := do
  if !x.asOf.valid2025 || !x.submitted.valid || x.submitted.year < 2020 ||
    x.submitted.stamp > x.asOf.stamp || x.disputedInCourtExcludedDays > civilDay x.asOf - civilDay x.submitted ||
    x.referredToJustice || x.entireOfferDisregardedUnder7122g ||
    !x.otherwiseProperPendingNoDiscretionaryOrAlternateWaivers ||
    x.firstRejectionOrReturnWithdrawalTermination.any (fun d => !d.valid ||
       d.stamp > x.asOf.stamp || d.stamp < x.submitted.stamp || d.stamp == (defers x).stamp) ||
    x.countOfPayments == 0 || x.offeredCents == 0 || x.firstProposedCents > x.offeredCents ||
    (x.countOfPayments > 5 && x.firstProposedCents == 0) || x.applicablePovertyLevelCents == 0 then
    throw "Verify IRS receipt, fee and waiver facts, court tolling days, pending status and any stopping event."
  return terms x
def patient (days installments : Nat) : Offer :=
  ⟨false,true,5000000,1800000,installments,150000,true,8400000,1458000,20500,
    ⟨2023,8,8⟩,days,none,⟨2025,8,8⟩,false,true⟩
def less (amount : Nat) : Offer :=
  {patient 0 5 with latestAvailableAGICents := amount}
theorem waived_pair (q : Offer) (low : lowIncome q) :
    (terms q).feeCents = 0 ∧ (terms q).tenderCents = 0 ∧
      (terms q).subsequentDefaultMayBeWithdrawal = false := by simp [terms,upfront,low]
theorem ended_offer (q : Offer) (d : Date)
    (h : q.firstRejectionOrReturnWithdrawalTermination = some d) (e : d.stamp < (defers q).stamp) :
    timelyPending q = false := by simp [timelyPending,h,e]
end TaxLaw.TraderRights
