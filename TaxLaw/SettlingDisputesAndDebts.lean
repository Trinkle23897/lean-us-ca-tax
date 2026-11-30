import TaxLaw.OfficerOffers
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights
deriving instance Repr, ToJson, FromJson for TraderRights.Closing,TraderRights.Review,Dispute

inductive ResolveDebt where
  | writtenAgreement (x : Closing)
  | federalOffer (x : TraderRights.Offer)
  | procedures (x : TraderRights.Review)
  | disputed (x : Dispute)
  | stateOffer (x : StateOffer)
  | scopeOnly (x : StateOffer)
  deriving Repr, ToJson, FromJson

inductive Negotiated where
  | outside
  | barReopeningModificationAndChallenge
  | offer (terms : OfferResult)
  | statuteProvides (referral nonbindingMediation jointPilotRequest exemptionAppeal requestedConference : Bool)
  | disputedResolution (disposition : Action)
      (requireAGWriting : Bool) (publicMonths : Nat) (finalSubjectToExceptions preservesCertainFederalChanges : Bool)
  | stateTerms (terms : Bargain)
  | caseWithinOfferRequirements (eligible : Bool)
  deriving Repr, DecidableEq, ToJson

def offerText (income : Bool) (year : Nat) :=
  if income then "19443" else if year<2028 then "expanded7093.6" else "restricted7093.6"

def compromiseRule (k : String) : ProcedureRule ResolveDebt Negotiated
  | .writtenAgreement q => do
    guard (k=="US:7121" || k=="19441")
    return ⟨q.writtenByProperAuthorityForPersonOrRepresentedEstate &&
      q.approvedBySecretaryOrFTBItselfWithinAgreedTime,!conclusive q,
      .outside,.barReopeningModificationAndChallenge,.outside⟩
  | .federalOffer q => do
    guard (k=="US:7122")
    let terms ← (irsOic q).toOption
    return .onlyWhen true .outside (.offer terms)
  | .procedures x => do
    guard (k=="US:7123")
    let eligible := x.unresolvedAfterAppealOrFailedAgreementOrOffer
    let appeal := x.claims501cAndAdverseExemptionOrFoundationFinding && x.taxpayerRequests
    -- Statutory instruction for the pilot. This result supplies no
    -- factual finding that an arbitration program is active.
    return .onlyWhen true .outside (.statuteProvides
      (x.unresolvedExamOrCollectionIssue && x.taxpayerRequests)
      (eligible && (x.taxpayerRequests || x.appealsRequests))
      (eligible && x.taxpayerRequests && x.appealsRequests) appeal (appeal && x.conferenceRequested))
  | .disputed x => do
    let income := k=="19442"
    guard ((income || k=="7093.5") && x.date.valid2025 && (!income || x.properFtbIndexedThresholdCents>0))
    let (status,ag,months,final,changes) := termsOfSettlement income x
    guard (!x.agreementEntered || granted status)
    return .onlyWhen x.coveredDisputedCivilMatter .outside
      (.disputedResolution status ag months final (changes && x.agreementEntered))
  | .stateOffer q => do
    guard (k==offerText q.income q.year)
    let terms ← (caOic q).toOption
    return .onlyWhen true .outside (.stateTerms terms)
  | .scopeOnly q => do
    guard (["19443","expanded7093.6","restricted7093.6"].contains k && q.year≥2025)
    return .onlyWhen (k==offerText q.income q.year) .outside
      (.caseWithinOfferRequirements (permitted q))

def proposalStillOpen (ftb : Bool) (days : Nat) : ResolveDebt :=
  .disputed ⟨true,15000000,1250000,⟨2025,9,5⟩,true,true,some days,none,false,ftb && days>45,false⟩
def continuingDebt (year : Nat) := ResolveDebt.scopeOnly {salesAwait with year:=year}

theorem separate_approval_clocks :
  resolve (compromiseRule "7093.5") (proposalStillOpen false 45)=
    some (.disputedResolution .pending true 0 false false) ∧
  resolve (compromiseRule "7093.5") (proposalStillOpen false 46)=
    some (.disputedResolution .deemed true 12 false false) ∧
  (bargain salesAwait).approval = .pending ∧
  (bargain (incomeOic (some 46))).approval = .deemed ∧
  (terms (patient 1 5)).deemedAcceptedHere=false ∧
  (terms (patient 0 5)).deemedAcceptedHere=true := by decide +kernel

theorem permitted_business_changes :
  resolve (compromiseRule "expanded7093.6") (continuingDebt 2027)=some (.caseWithinOfferRequirements true) ∧
  resolve (compromiseRule "restricted7093.6") (continuingDebt 2025)=some .outside ∧
  resolve (compromiseRule "restricted7093.6") (continuingDebt 2028)=some (.caseWithinOfferRequirements false) :=
  by decide +kernel

theorem defaulted_plan_and_other_spouse (q : StateOffer) (ok : granted (complete q))
    (broken : q.termsBroken) (spouse : q.otherLiableSpouseOrSalesCoDebtor)
    (bound : q.offeredCents≤q.finalCoveredDebtCents) :
    (bargain q).rescissionAuthorizedHere ∧
    (bargain q).remainingForOthersCents.getD 0+q.offeredCents=q.finalCoveredDebtCents :=
  ⟨by simp [bargain,broken,ok],other_debtor q ok spouse bound⟩

theorem settle_or_close (k : String) (x : ResolveDebt) (v : Negotiated) :
    resolve (compromiseRule k) x=some v ↔ permits (compromiseRule k) x v :=
  prescribed_effect (compromiseRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
