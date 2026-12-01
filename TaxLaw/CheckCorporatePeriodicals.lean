import TaxLaw.CheckCorporateRelief
import TaxLaw.PrintedAndDigitalRights

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- Each window contains the advertising and total printed areas
    for every issue in the relevant twelve months. -/
structure PublicationIssue where
  newspaperReg1590 : Bool
  annuallyIssued : Nat
  statedIntervalsAndRequiredContinuityStyleAndInterest : Bool
  printedSalesMessageShoppingGuideOrOtherExcludedForm : Bool
  windows : List (List (Nat × Nat))
  issuedRegularlyAtAverageIntervalsAtMostThreeMonths : Bool
  isIssueOrPhysicallyIncorporatedComponent : Bool
  withoutChargeOrOnlyVoluntaryPayment : Bool
  subscriptionByMailOrCommonCarrier : Bool
  exempt501c3OrEquivalentGovernmentEntity : Bool
  publishedByOrganization : Bool
  purchasedByOrganization : Bool
  qualifyingOrganizationId : Nat
  recipientMembershipOrContributionToId : Nat
  distributedForMembershipFee : Bool
  distributedToContributors : Bool
  commercialAdvertisementsAccepted : Bool
  receivesCommercialAdRevenue : Bool
  nonprofitDistributorId : Option Nat
  costOfPrintingCents : Nat
  periodMembershipFeeCents : Nat
  deriving Repr, ToJson, FromJson

def validAreas (p : PublicationIssue) :=
  p.windows.all fun w => w.all fun (a,t) => 0 < t && a ≤ t

local instance (w : List (Nat × Nat)) : Decidable (Products.excessiveAdvertising w) := by
  unfold Products.excessiveAdvertising
  infer_instance

def printedSeries (p : PublicationIssue) :=
  p.statedIntervalsAndRequiredContinuityStyleAndInterest &&
   !p.printedSalesMessageShoppingGuideOrOtherExcludedForm && !p.windows.any (fun w => decide (Products.excessiveAdvertising w))

def SeriesPublication (p : PublicationIssue) :=
  (∀ w ∈ p.windows, (w.filter (fun a => 100*a.1 > 90*a.2)).length ≤ w.length/2) ∧
    ¬p.printedSalesMessageShoppingGuideOrOtherExcludedForm ∧
    p.statedIntervalsAndRequiredContinuityStyleAndInterest

theorem advertising_in_any_twelve_months (p : PublicationIssue) :
    printedSeries p ↔ SeriesPublication p := by
  have maj (w : List (Nat × Nat)) := SaleExemptionsLaw.ad_area w
  simp only [printedSeries,SeriesPublication,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,maj]
  grind

/-- Under Reg. 1590 a weekly newspaper may itself be a periodical
    sold by subscription. The 60-issue ceiling in §6362.7 is
    specific to that section. -/
def ordinaryCirculation (p : PublicationIssue) :=
  let regular := printedSeries p && 4 ≤ p.annuallyIssued && p.annuallyIssued ≤ 60
  (p.withoutChargeOrOnlyVoluntaryPayment && (p.newspaperReg1590 || regular)) ||
    (p.subscriptionByMailOrCommonCarrier && regular)

def FreeOrSubscribed (p : PublicationIssue) :=
  (p.newspaperReg1590 ∧ p.withoutChargeOrOnlyVoluntaryPayment) ∨
   (3 < p.annuallyIssued ∧ p.annuallyIssued < 61 ∧ SeriesPublication p ∧
    (p.subscriptionByMailOrCommonCarrier ∨ p.withoutChargeOrOnlyVoluntaryPayment))

def organizationCirculation (p : PublicationIssue) :=
  let distribution := (p.purchasedByOrganization || p.publishedByOrganization) &&
                       p.recipientMembershipOrContributionToId == p.qualifyingOrganizationId &&
                       (p.distributedForMembershipFee || p.distributedToContributors)
  let noAds := p.publishedByOrganization && !p.commercialAdvertisementsAccepted && !p.receivesCommercialAdRevenue
  (printedSeries p || p.newspaperReg1590) &&
   ((p.exempt501c3OrEquivalentGovernmentEntity && (distribution || noAds)) ||
    (p.nonprofitDistributorId == some p.recipientMembershipOrContributionToId && p.distributedForMembershipFee &&
     10*p.costOfPrintingCents < p.periodMembershipFeeCents))

def OrganizationPeriodical (p : PublicationIssue) :=
  (p.newspaperReg1590 ∨ SeriesPublication p) ∧
    ((p.exempt501c3OrEquivalentGovernmentEntity ∧
       (p.publishedByOrganization ∨ p.purchasedByOrganization) ∧
       p.qualifyingOrganizationId = p.recipientMembershipOrContributionToId ∧
       (p.distributedToContributors ∨ p.distributedForMembershipFee)) ∨
     (p.publishedByOrganization ∧ p.exempt501c3OrEquivalentGovernmentEntity ∧
        ¬(p.receivesCommercialAdRevenue ∨ p.commercialAdvertisementsAccepted)) ∨
     (p.distributedForMembershipFee ∧ p.nonprofitDistributorId = some p.recipientMembershipOrContributionToId ∧
         100*p.costOfPrintingCents < 10*p.periodMembershipFeeCents))

def coveredIssue (org : Bool) (p : PublicationIssue) :=
  p.issuedRegularlyAtAverageIntervalsAtMostThreeMonths && p.isIssueOrPhysicallyIncorporatedComponent &&
    (if org then organizationCirculation p else ordinaryCirculation p)

def Circulation (org : Bool) (p : PublicationIssue) :=
  p.isIssueOrPhysicallyIncorporatedComponent ∧ p.issuedRegularlyAtAverageIntervalsAtMostThreeMonths ∧
     ((org ∧ OrganizationPeriodical p) ∨ (¬org ∧ FreeOrSubscribed p))

theorem separate_circulation_criteria (org : Bool) (p : PublicationIssue) :
    coveredIssue org p ↔ Circulation org p := by
  cases org <;> simp [coveredIssue,Circulation,organizationCirculation,ordinaryCirculation,
    OrganizationPeriodical,FreeOrSubscribed,←advertising_in_any_twelve_months] <;> grind

def advertisingGap := "Printed area and advertising area for each relevant twelve-month window"

def issueGrant (org : Bool) (p : PublicationIssue) :=
  requireFacts (validAreas p) advertisingGap (granted (coveredIssue org p) .exemptBoth)

def PrintExemption (org : Bool) (p : PublicationIssue) (v : Outcome Products.Effect) :=
  Supported (validAreas p) advertisingGap (ReliefUnder (Circulation org p) .exemptBoth v) v

theorem exempt_issues_and_components (org : Bool) (p : PublicationIssue) (v : Outcome Products.Effect) :
    issueGrant org p = v ↔ PrintExemption org p v := by
  apply supported Iff.rfl
  exact grant_iff_criteria (separate_circulation_criteria org) _ _ _

def weekly : PublicationIssue :=
  ⟨true,52,true,false,[],true,true,false,true,false,false,false,1,2,true,false,false,false,some 2,900,10000⟩

def publicationRule (org : Bool) :=
  rule (PrintExemption org) (issueGrant org) (exempt_issues_and_components org) weekly
def newspaperSubscription := publicationRule false
def organizationNewspaper := publicationRule true

theorem weekly_subscription_and_narrow_cost_limit :
    coveredIssue false weekly ∧ ¬coveredIssue false {weekly with annuallyIssued := 365} ∧
    coveredIssue true weekly ∧ ¬coveredIssue true {weekly with costOfPrintingCents := 1000} ∧
    printedSeries {weekly with windows := [[(90,100),(91,100)]]} ∧
    ¬printedSeries {weekly with windows := [[(90,100),(91,100),(92,100)]]} := by decide +kernel

theorem different_member_organization :
    let ad := {weekly with
      commercialAdvertisementsAccepted := true, exempt501c3OrEquivalentGovernmentEntity := true,
      publishedByOrganization := true, costOfPrintingCents := 2000}
    ¬coveredIssue true ad ∧
    coveredIssue true {ad with recipientMembershipOrContributionToId := 1} := by decide +kernel

end TaxLaw.CheckCorporate
