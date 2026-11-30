import TaxLaw.DonorExcessBenefit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def familyContactRows (g : FamilyOwnership) (yes : Bool) : TradeRows :=
  [[traceIf (yes && g.directlyNamed) "Named person"],[traceIf (yes && g.family) "Family includes siblings and their spouses"],
   [ratioIf (yes && g.heldByGroupBP>3500) g.heldByGroupBP 10000]]

def benefitRows4958 (x : DonorPayment) : TradeRows :=
  let s := assessDonor x
  let r := s.bind (·.taxes4958)
  let a := x.substantialInfluence
  let daf := Charity.advisedFund x.grant.fund
  let whole := s.any (·.entirePayment)
  let amount := valueIf r.isSome ((s.map (·.excess)).getD 0 : Nat)
  let full := fun valid => valueIf (whole && valid) x.grant.amount
  let c := x.supporting509a3
  let contributor := traceIf x.contributor "Substantial contribution or creator"
  let held := fun k => ratioIf (a.category==k && a.heldByGroupBP>3500) a.heldByGroupBP 10000
  let donor := traceIf (daf && x.donorAdvisorGroup.disqualified) "Donor, adviser, family or controlled entity"
  let advisor := traceIf (x.sponsor && x.paidOutsideInvestmentAdvisorGroup.disqualified) "Investment adviser group"
  let disqualified := traceIf x.disqualified "Disqualified person"
  let primary := chargeRow r (·.firstCents)
  [[primary],[chargeRow r (·.firstManagersCents)],[chargeRow r (·.secondCents)],
   [amount],[amount,valueIf r.isSome ((s.map (·.allowableConsideration)).getD 0 : Nat)],[amount],
   [full daf],[full daf],[full daf],[full c],[full c],[full (c && x.contributor)],
   [full (c && x.loan)],[full c],[contributor]] ++ familyContactRows x.contributorGroup x.contributor ++
  [[contributor],[valueIf x.contributor x.contributionsOfGroupPrincipal],
   [traceIf (x.exceptedOrganization509 || x.otherSupportedOrganizationException) "Excluded from contributor test"],
   [traceIf x.exceptedOrganization509 "509(a) excluded organization"],
   [traceIf x.otherSupportedOrganizationException "Other supported organization"],
   [checkIf r.isSome "Evaluate contingent compensation arrangements"]] ++ managerLimitRows r .excessBenefit ++
  [[primary],[traceIf x.currentlyEligible "Applicable exempt entity"],
   [traceIf x.eligibleDuringPriorFive "Prior five years"],[traceIf x.privateFoundation "Private foundation excluded"],
   [disqualified],[disqualified]] ++ familyContactRows a true ++
  [[traceIf x.disqualifiedThroughSupporting "Related supporting organization"],[donor],[advisor],
   [traceIf x.managerByPosition "Officer or equivalent"],[held a.category],[held .votes],[held .profits],
   [held .beneficial],[checkIf (a.heldByGroupBP>0) "Apply constructive ownership"],[traceIf a.family "Covered family"]] ++
    taxablePeriodRows x.clock false ++
    [[eventDateRow (if x.fullFiduciaryRestoration then x.clock.observed x.clock.cure else none)],[donor]] ++
    familyContactRows x.donorAdvisorGroup daf ++ [[advisor],[advisor]] ++
    familyContactRows x.paidOutsideInvestmentAdvisorGroup x.sponsor ++
    [[traceIf x.paidOutsideInvestmentAdvisorGroup.directlyNamed "Compensated nonemployee adviser"]]

def advisedRows (x : DonorPayment) : TradeRows :=
  let r := assessDonor x
  let g := x.grant
  let f := g.fund
  let q := x.recipient
  let fee := (r.map (·.dafTaxes.sponsor4966)).getD Charity.noneOwed
  let yes := Charity.advisedFund f
  let fund := traceIf yes "Donor advised fund"
  let cost := fun t => valueIf (yes && t) g.amount
  let tax := fee.principalCents>0
  let org := q != .naturalPerson
  let exempt := traceIf f.secretaryActuallyExemptedEligibleFund "Secretary exemption"
  let support := x.recipientSupportingType
  let bar := traceIf x.supportBar "Disqualified supporting organization"
  let manager := countIf yes g.distributionKnowingManagers
  let element := fun t => traceIf t "Element met"
  [[ratioIf yes fee.principalCents 100],[ratioIf yes fee.managerCents 100],[manager],
   [traceIf (tax && g.distributionKnowingManagers>1) "Joint and several"],[valueIf tax 10000],
   [cost tax],[cost tax],[cost (!org)],[cost (tax && org)],[cost (tax && org && !g.charitablePurpose)],
   [cost (tax && org && !g.expenditureResponsibility4945h)],[traceIf (yes && !tax) "Nontaxable distribution"],
   [cost (q==.organization170A false)],[cost (q==.sponsor)],[cost (q==.otherFund)],
   [fund],[fund],[element f.sponsor170cNonGovernmentIgnoringDomesticNoPrivateFoundation],
   [element (!x.privateFoundation)],[fund],[fund],[element f.separatelyIdentifiedByDonor],
   [element f.ownedAndControlledBySponsor],[element f.donorOrAppointeeHasOrExpectsAdviceByReasonOfDonation],
   [traceIf (!yes) "Outside definition"],[element f.servesOnlySingleIdentifiedEntity],
   [element f.adviceForIndividualTravelStudyOrSimilar],[element f.onlyAsMemberOfSponsorAppointedCommittee],
   [element f.noDirectOrIndirectControlByDonorsAppointeesOrRelated],[element f.allGrantsObjectivePreapproved4945g],
   [exempt],[exempt],[exempt],[manager],[element x.managerByPosition],[element x.fundEmployeeAuthority],
   [bar],[element (support==.otherIII)],[bar],[element (x.supportBar && x.donorControls)],
   [element (x.supportBar && x.donorInappropriateUnderRegulation)],
   [element (support==.typeI || support==.typeII)],[element (support==.typeI)],
   [element (support==.typeII)],[element (support==.integratedIII)]]

def adviceRows (x : DonorPayment) : TradeRows :=
  let s := assessDonor x
  let f := (s.map (·.dafTaxes.advisersRecipients4967)).getD Charity.noneOwed
  let applies := f.principalCents>0
  let recipient := ratioIf s.isSome f.principalCents 100
  [[recipient],[ratioIf s.isSome f.managerCents 100],
   [traceIf (x.grant.imposed4958 || s.any (fun r => r.excess>0)) "4958 preempts advice tax"],
   [recipient],[traceIf applies "Joint and several by tier"],[valueIf applies 10000],
   [valueIf x.grant.advisedBy4958f7 x.grant.moreThanIncidentalBenefitTo4958f7]]

def adviserToPerson : DonorPayment :=
  let x := paymentToAdviser false
  {x with grant := {x.grant with recipient := .naturalPerson,distributionKnowingManagers := 1}}

theorem natural_person_always_counts :
    (assessDonor adviserToPerson).map (·.dafTaxes.sponsor4966.principalCents) = some 900000 :=
      by decide +kernel

def combinedDonorRule (k : String) (x : DonorPayment) : Option (Resolution DonorAssessment) := do
  guard (["US:4958","US:4966","US:4967"].contains k)
  let r ← assessDonor x
  return .onlyWhen true r r

theorem combinedDonor_exact (k : String) (x : DonorPayment) (r : DonorAssessment) :
    resolve (combinedDonorRule k) x = some r ↔ permits (combinedDonorRule k) x r :=
  prescribed_effect _ _ _

inductive BenefitSanction where
  | transfer (facts : DonorPayment)
  | distribution (facts : DonorPayment)
  | advice (facts : DonorPayment)
  deriving Repr, ToJson, FromJson

def charitableAdvisoryPlan : BenefitSanction → Plan TradeEffect
  | .transfer x => ⟨"US:4958",benefitRows4958 x⟩
  | .distribution x => ⟨"US:4966",advisedRows x⟩
  | .advice x => ⟨"US:4967",adviceRows x⟩

abbrev charitableAdvisoryRule := readPlan charitableAdvisoryPlan
theorem charitableAdvisory_cases (k : String) (x : BenefitSanction) (v : Judgments TradeEffect) :
    resolve (charitableAdvisoryRule k) x = some v ↔ permits (charitableAdvisoryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
