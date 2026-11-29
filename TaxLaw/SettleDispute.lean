import TaxLaw.AmericanOffer
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean
structure Review where
  unresolvedExamOrCollectionIssue : Bool
  unresolvedAfterAppealOrFailedAgreementOrOffer : Bool
  taxpayerRequests : Bool
  appealsRequests : Bool
  claims501cAndAdverseExemptionOrFoundationFinding : Bool
  conferenceRequested : Bool
def administrative : Article "US:7123" :=
  ⟨onFacts (fun x : Review =>
    (x.unresolvedExamOrCollectionIssue && x.taxpayerRequests,
      x.unresolvedAfterAppealOrFailedAgreementOrOffer && (x.taxpayerRequests || x.appealsRequests),
      x.unresolvedAfterAppealOrFailedAgreementOrOffer && x.taxpayerRequests && x.appealsRequests,
      x.claims501cAndAdverseExemptionOrFoundationFinding && x.taxpayerRequests,x.conferenceRequested,
      "Early referral. Nonbinding mediation. Joint binding arbitration pilot. Organization appeal including requested conference."))⟩
def falseRecords : Article "US:7124" :=
  ⟨direct (fun closingCompromiseOrOfferAndConcealmentOrRecordOffense : Bool =>
    closingCompromiseOrOfferAndConcealmentOrRecordOffense) (fun _ => "Refer to §7206")⟩

inductive Vote where
  | approve | reject
  deriving ToJson, FromJson, Repr, DecidableEq
inductive Action where
  | ineligible | pending | approved | rejected | deemed
  deriving ToJson, Repr, DecidableEq
def action (eligible : Bool) (validRecommendationElapsed : Option Nat) (inTime : Option Vote) : Action :=
  if !eligible then .ineligible else
    match inTime with
    | some .approve => .approved
    | some .reject => .rejected
    | none => if validRecommendationElapsed.any (· > 45) then .deemed else .pending
def granted (a : Action) := a == .deemed || a == .approved

structure Dispute where
  coveredDisputedCivilMatter : Bool
  reductionTaxAndPenaltyCents : Nat
  properFtbIndexedThresholdCents : Nat
  date : Date
  submittedViaAuthorizedRoute : Bool
  attorneyGeneralWritingAttached : Bool
  submittedRecommendationToDirectorOrFTBItselfDaysAgo : Option Nat
  validTimelyDecision : Option Vote
  ftbRejectedByMajority : Bool
  agreementEntered : Bool
  fraudOrMaterialMisrepresentation : Bool
def termsOfSettlement (income : Bool) (x : Dispute) :=
  let limit := if income then x.properFtbIndexedThresholdCents else 1150000
  let shortRoute := decide (x.reductionTaxAndPenaltyCents ≤ limit)
  let full := x.submittedRecommendationToDirectorOrFTBItselfDaysAgo
  let ready := x.submittedViaAuthorizedRoute && (shortRoute || full.isSome && x.attorneyGeneralWritingAttached)
  let vote := x.validTimelyDecision.filter (fun d =>
    !(income && full.isSome && d == .reject && !x.ftbRejectedByMajority))
  let status := action ready full vote
  (status,!shortRoute,if granted status && x.reductionTaxAndPenaltyCents > 50000 then 12 else 0,
    x.agreementEntered && !x.fraudOrMaterialMisrepresentation,income)
def settleSales : Article "CA:7093.5" :=
  ⟨direct (fun x : Dispute => x.coveredDisputedCivilMatter && x.date.stamp ≥ 20240101 && x.date.stamp < 20290701)
     (termsOfSettlement false)⟩
def settleIncome : Article "CA:19442" :=
  ⟨direct (fun x : Dispute => x.coveredDisputedCivilMatter && x.properFtbIndexedThresholdCents > 0)
    (termsOfSettlement true)⟩
theorem silence_requires_submission (eligible : Bool) (age : Option Nat) (v : Option Vote)
    (ok : action eligible age v = .deemed) :
    eligible ∧ v = none ∧ ∃ d, age = some d ∧ d > 45 := by
  unfold action at ok
  cases v with
  | some a => cases a <;> grind
  | none => cases age with
    | none => simp at ok; grind
    | some d => refine ⟨?_, rfl,d,rfl,?_⟩ <;> grind
end TaxLaw.TraderRights
