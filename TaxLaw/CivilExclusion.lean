import TaxLaw.SourceReading

namespace TaxLaw.Redress
open SourceReading

inductive Payee
  | victim | estate | heir | beneficiary | other
  deriving DecidableEq, Repr

structure Confinement where
  payee : Payee
  coveredConviction : Bool
  servedAnyOfSentence : Bool
  innocencePardonAmnestyOrClemency : Bool
  reversedOrVacated : Bool
  dismissedOrAcquittedAfterwards : Bool
  awardConnectedToOwnIncarceration : Bool
  amount : Nat

def restored (x : Confinement) :=
  x.coveredConviction && x.servedAnyOfSentence &&
    (x.innocencePardonAmnestyOrClemency || (x.reversedOrVacated && x.dismissedOrAcquittedAfterwards))

def redress (x : Confinement) :=
  restored x && (x.payee == .victim || x.payee == .estate) && x.awardConnectedToOwnIncarceration

theorem reversal_alone (x : Confinement) (p : x.innocencePardonAmnestyOrClemency = false)
    (d : x.dismissedOrAcquittedAfterwards = false) : redress x = false := by
  simp [redress,restored,p,d]

theorem derivative (x : Confinement) (p : x.payee ≠ .victim) (e : x.payee ≠ .estate) :
    redress x = false := by simp [redress,p,e]

def federal : Article "US:139F" := ⟨direct redress Confinement.amount⟩
def state : Article "CA:17156.1" := ⟨federal.rule⟩

inductive Cause
  | race | religion | physicalOrMentalDisability | sexualOrientation | other
  deriving DecidableEq
inductive Regime
  | naziOrAxis | naziControlledOrAllied | ottoman1915to1923 | other
  deriving DecidableEq
inductive Source
  | dueToStatus | wartimeLostAsset | period1915to1923Compensation
  | germanUnresolvedClaims | settledRecovery | other
  deriving DecidableEq
inductive FundInterest
  | litigation964849 | internationalInsuranceAgreement | USRestitution
  | internationalSettlementOrganization | USSettlement | other
  deriving DecidableEq

/-- A payment includes interest payable as part of that payment.
    Interest earned by the listed funds is a separate case. -/
structure Recovery where
  payee : Payee
  persecution : Regime
  basisForPersecution : Cause
  persecutionYear : Nat
  source : Source
  assetOwnedYear : Nat
  withheldSince1945 : Bool
  firstRecoveryYear : Nat
  cashIncludingInterest : Nat
  propertyValueAtReceipt : Nat
  date : Date

inductive Compensation
  | received (x : Recovery)
  | interest (fund : FundInterest) (value : Nat) (date : Date)

inductive Provision
  | restitution | settlement | claims
  deriving DecidableEq

def receivedOn (date : Date) (p : Provision) :=
  date.valid && match p with
    | .restitution => date.year ≥ 2000
    | .settlement => date.year ≥ 2005
    | .claims => true

def restitution (p : Provision) (x : Recovery) : Bool :=
  let recipient := [.victim,.estate,.heir].contains x.payee
  match p with
  | .restitution => recipient && [.naziOrAxis,.naziControlledOrAllied].contains x.persecution &&
      x.basisForPersecution != .other && [.dueToStatus,.wartimeLostAsset].contains x.source
  | .settlement => recipient && x.persecution == .ottoman1915to1923 &&
      [.race,.religion].contains x.basisForPersecution &&
      [.dueToStatus,.period1915to1923Compensation].contains x.source
  | .claims => x.source == .germanUnresolvedClaims ||
      (x.source == .settledRecovery && [.victim,.heir,.beneficiary].contains x.payee &&
       x.persecution == .naziOrAxis && 1933 ≤ x.persecutionYear && x.persecutionYear ≤ 1945 &&
       1920 ≤ x.assetOwnedYear && x.assetOwnedYear ≤ 1945 && x.withheldSince1945 &&
       1995 ≤ x.firstRecoveryYear && x.firstRecoveryYear ≤ x.date.year)

def eligible (p : Provision) : Compensation → Bool
  | .received x => receivedOn x.date p && restitution p x
  | .interest f _ date => receivedOn date p && match p with
    | .restitution => [.litigation964849,.internationalInsuranceAgreement,.USRestitution].contains f
    | .settlement => [.internationalSettlementOrganization,.USSettlement].contains f
    | .claims => false

/-- None means no basis rule determined by this subsection. -/
def relief (p : Provision) : Compensation → Nat × Option Nat
  | .received x => (x.cashIncludingInterest + x.propertyValueAtReceipt,
       if p == .claims && x.source != .germanUnresolvedClaims then none else some x.propertyValueAtReceipt)
  | .interest _ value _ => (value, none)

theorem no_invented_basis (x : Recovery) :
    (relief .claims (.received x)).2 = some x.propertyValueAtReceipt ↔
    x.source = .germanUnresolvedClaims := by simp [relief]

def displaced : Article "CA:17131.1" := ⟨direct (eligible .restitution) (relief .restitution)⟩
def ottoman : Article "CA:17131.2" := ⟨direct (eligible .settlement) (relief .settlement)⟩
def reclaimed : Article "CA:17155" := ⟨direct (eligible .claims) (relief .claims)⟩

structure Hotline where
  authorized : Bool
  directCrimeReportsEstablishedByGovernmentOr23701d : Bool
  employedByFounderOperatorOrContributor : Bool
  reward : Nat

def tip (x : Hotline) :=
  x.authorized && x.directCrimeReportsEstablishedByGovernmentOr23701d &&
    !x.employedByFounderOperatorOrContributor

def hotline : Article "CA:17147.7" := ⟨direct tip Hotline.reward⟩

end TaxLaw.Redress
