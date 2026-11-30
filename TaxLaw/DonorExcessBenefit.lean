import TaxLaw.ExemptEventClocks
import TaxLaw.AdvisedFunds
import TaxLaw.FoundationCashUse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure FamilyOwnership where
  directlyNamed : Bool := false
  relative : CharityDuty.Relationship := .other
  siblingOrSpouse : Bool := false
  heldByGroupBP : Nat := 0
  category : InterestType := .votes
  deriving Repr, ToJson, FromJson

def FamilyOwnership.family (a : FamilyOwnership) := a.siblingOrSpouse || CharityDuty.family a.relative
def FamilyOwnership.disqualified (a : FamilyOwnership) :=
  Charity.adviser a.directlyNamed a.family a.heldByGroupBP

structure DonorPayment where
  grant : Charity.Grant
  clock : EventClock
  outsideDAFButBySponsor : Bool := false
  /-- U.S. nonprofits described by §4958(e). -/
  currentlyEligible : Bool := true
  eligibleDuringPriorFive : Bool := false
  privateFoundation : Bool := false
  politicalTaxImposed : Bool := false
  supporting509a3 : Bool := false
  loan : Bool := false
  grantCompensationOrSimilar : Bool := true
  considerationOtherThanServices : Nat := 0
  services : Nat := 0
  compensationClearlyIndicated : Bool := false
  substantialInfluence : FamilyOwnership := {}
  disqualifiedThroughSupporting : Bool := false
  donorAdvisorGroup : FamilyOwnership := {}
  paidOutsideInvestmentAdvisorGroup : FamilyOwnership := {}
  contributorGroup : FamilyOwnership := {}
  contributionsOfGroupPrincipal : Nat := 0
  totalToOrganizationAtYearEnd : Nat := 0
  principalCreatedTrustOrPreviouslyQualified : Bool := false
  exceptedOrganization509 : Bool := false
  otherSupportedOrganizationException : Bool := false
  recipientSupportingType : SupportType := .other
  donorControls : Bool := false
  donorInappropriateUnderRegulation : Bool := false
  managerByPosition : Bool := false
  fundEmployeeAuthority : Bool := false
  fullFiduciaryRestoration : Bool := false
  deriving Repr, ToJson, FromJson

def DonorPayment.sponsor (x : DonorPayment) :=
  x.outsideDAFButBySponsor || Charity.advisedFund x.grant.fund

def DonorPayment.contributor (x : DonorPayment) :=
  !x.exceptedOrganization509 && !x.otherSupportedOrganizationException &&
    (x.principalCreatedTrustOrPreviouslyQualified || (x.contributionsOfGroupPrincipal>5000 &&
      50*x.contributionsOfGroupPrincipal>x.totalToOrganizationAtYearEnd))

def DonorPayment.disqualified (x : DonorPayment) :=
  x.substantialInfluence.disqualified || x.disqualifiedThroughSupporting ||
    (Charity.advisedFund x.grant.fund && x.donorAdvisorGroup.disqualified) ||
    (x.sponsor && x.paidOutsideInvestmentAdvisorGroup.disqualified)

def DonorPayment.totalCovered (x : DonorPayment) :=
  let payment := x.loan || x.grantCompensationOrSimilar
  let direct := payment && Charity.advisedFund x.grant.fund && x.donorAdvisorGroup.disqualified
  let supporting := x.supporting509a3 && ((payment && x.contributor && x.contributorGroup.disqualified) ||
    (x.loan && x.disqualified && !x.exceptedOrganization509 && !x.otherSupportedOrganizationException))
  direct || supporting

def DonorPayment.supportBar (x : DonorPayment) :=
  Charity.disqualifiedSupport (x.recipientSupportingType==.otherIII)
    (x.recipientSupportingType != .other) x.donorControls x.donorInappropriateUnderRegulation

def DonorPayment.recipient (x : DonorPayment) : Charity.Recipient :=
  match x.grant.recipient with
  | .organization170A disq => .organization170A (disq || x.supportBar)
  | y => y

structure DonorAssessment where
  entirePayment : Bool
  allowableConsideration : Nat
  excess : Nat
  taxes4958 : Option CharityDuty.Charges
  dafTaxes : Charity.FundCharges
  sponsorNetAfter4962 : Charity.Fee
  adviserNetAfter4962 : Charity.Fee
  deriving Repr, DecidableEq, ToJson

def assessDonor (x : DonorPayment) : Option DonorAssessment := do
  let g := x.grant
  guard (x.contributionsOfGroupPrincipal≤x.totalToOrganizationAtYearEnd &&
    !(Charity.advisedFund g.fund && x.privateFoundation))
  let applicable := !x.privateFoundation && !x.politicalTaxImposed &&
    (x.currentlyEligible || x.eligibleDuringPriorFive)
  let full := applicable && x.totalCovered
  let received := x.considerationOtherThanServices+(if x.compensationClearlyIndicated then x.services else 0)
  let excess := if applicable && (x.disqualified || full) then Charity.taxablePayment full full g.amount received else 0
  let event ← x.clock.facts .excessBenefit excess excess x.fullFiduciaryRestoration
  let managers := x.managerByPosition && event.managerKnewAndParticipated
  let assessed ← (CharityDuty.collect {event with managerKnewAndParticipated := managers}).toOption
  let duties := Charity.charges {g with recipient := x.recipient,imposed4958 := excess>0 || g.imposed4958}
  let adjust := fun kind fee => if CharityDuty.dischargeFirst kind event.remedy then Charity.noneOwed else fee
  return ⟨full,received,excess,if excess>0 then some assessed else none,duties,
    adjust .sponsor duties.sponsor4966,adjust .advisory duties.advisersRecipients4967⟩

def paymentToAdviser (recipientIsDonor : Bool) : DonorPayment := {
  grant := Charity.allocationSample false,clock := foundationClock,
  donorAdvisorGroup := {directlyNamed := recipientIsDonor},services := 45000,
  compensationClearlyIndicated := true,managerByPosition := true}

theorem direct_payment_blocks_advice_levy :
    (assessDonor (paymentToAdviser true)).map (fun t =>
      (t.excess,t.dafTaxes.advisersRecipients4967.principalCents)) = some (45000,0) ∧
    (assessDonor (paymentToAdviser false)).map (fun t =>
      (t.excess,t.dafTaxes.advisersRecipients4967.principalCents)) = some (0,625000) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
