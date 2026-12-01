import TaxLaw.CheckCaliforniaFundDuration
import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff California

/-- Only the program portion of an appropriation, after the specified agencies’ costs. -/
inductive ProgramExpense where
  | hemannProgram | pediatricCauseOrTreatmentResearch | pediatricCommunityEducation
  | seniorLegislatureActivities | whaleTailAward | directProgramExpense
  | wildlifeUnderFishAndGame1773 | alzheimerProgramAward
  | ucBreastCancerResearch | maintainOrRepairCapitolFireMemorial
  | fallenFirefighterCeremony | spouseAndChildSurvivorBenefitGuide
  | buildOrMaintainSacramentoPoliceMemorial | foundationAidToSlainOfficerFamilies
  | directEmergencyFoodServices | namiCrisisInterventionTraining
  | cancerCauseOrTreatmentResearch | cancerCommunityEducation | culturallyTargetedCancerAwareness
  | goldenWestALSNetwork | passesToIndividualTaxpayersWith18900_1PassDesignation
  | passesWithout18900_1PassDesignation | parkProtectionOrPreservation
  | petLoversGrants | other
  deriving Repr, DecidableEq, ToJson, FromJson

def publicPurposes : Fund → List ProgramExpense
  | .parkinson => [.hemannProgram]
  | .pediatric => [.pediatricCauseOrTreatmentResearch,.pediatricCommunityEducation]
  | .advocacy => [.seniorLegislatureActivities]
  | .coast => [.whaleTailAward,.directProgramExpense]
  | .wildlife => [.wildlifeUnderFishAndGame1773]
  | .dementia => [.alzheimerProgramAward,.directProgramExpense]
  | .breast => [.ucBreastCancerResearch]
  | .firefighters =>
    [.maintainOrRepairCapitolFireMemorial,.fallenFirefighterCeremony,.spouseAndChildSurvivorBenefitGuide]
  | .officers => [.buildOrMaintainSacramentoPoliceMemorial,.foundationAidToSlainOfficerFamilies]
  | .food => [.directEmergencyFoodServices]
  | .mental => [.namiCrisisInterventionTraining]
  | .cancer => [.cancerCauseOrTreatmentResearch,.cancerCommunityEducation,.culturallyTargetedCancerAwareness]
  | .als => [.goldenWestALSNetwork]
  | .parks => [.passesToIndividualTaxpayersWith18900_1PassDesignation,.parkProtectionOrPreservation]
  | .animals => [.petLoversGrants]
  | _ => []

inductive AdditionalCosts where
  | none | healthAdministration | publicHealth | highwayPatrol | socialServices
  deriving Repr, DecidableEq, ToJson

def reimbursedAgencies : Fund → AdditionalCosts
  | .dementia => .healthAdministration | .als => .publicHealth
  | .mental => .highwayPatrol | .supplies => .socialServices
  | _ => .none

inductive ReportingMandate where
  | publishProcessAdministrativeSpendingAndAwardsIncludingRecipients
  | legislatureRequestsUCWebsite
  | annualSeniorLegislatureGoalsBillCountsSummariesAndEvents
  | chpPostsNamiProcessAdministrationAndAwards
  | postAnnualPriorYearFoundationDistributionsByPurpose
  | goldenWestToHealthEachJanuaryFirstFrom2025AndDepartmentPosts
  | agriculturePostsProcessAdministrationAndAwardsReportedByGrantees
  | noneInThisSection
  deriving Repr, DecidableEq, ToJson

def fundReporting : Fund → ReportingMandate
  | .advocacy => .annualSeniorLegislatureGoalsBillCountsSummariesAndEvents
  | .pediatric | .cancer | .breast => .legislatureRequestsUCWebsite
  | .mental => .chpPostsNamiProcessAdministrationAndAwards
  | .officers => .postAnnualPriorYearFoundationDistributionsByPurpose
  | .als => .goldenWestToHealthEachJanuaryFirstFrom2025AndDepartmentPosts
  | .animals => .agriculturePostsProcessAdministrationAndAwardsReportedByGrantees
  | .parks | .firefighters => .noneInThisSection
  | _ => .publishProcessAdministrativeSpendingAndAwardsIncludingRecipients

def fundDirections : Fund → String
  | .pediatric => "Regents distribute grants. The requested UC report covers award process, administration, and itemized awards and recipients."
  | .parkinson => "Public Health administers the Richard Paul Hemann program under Health and Safety §§103870 et seq., without regard to fiscal year."
  | .advocacy => "Carryover and later encumbrance of the Senior Legislature balance permitted. Market and promote the fund under Joint Rules Committee oversight and majority-adopted bylaws."
  | .coast => "The Coastal Commission selects under its Whale Tail Grants criteria. Program money may carry over."
  | .dementia => "Public Health selects under Health and Safety §§125275 et seq. Carryover of all allocations permitted. All grant money stays in California."
  | .wildlife => "The remainder goes to Fish and Wildlife under Fish and Game Article 5 beginning at §1773."
  | .breast => "UC may support only breast cancer research under Health and Safety §§104145 et seq. Requested report covers award process, administration, and itemized awards and recipients."
  | .cancer => "Regents fund grants and recover grant administration costs. Prevention and awareness must be culturally appropriate for disproportionately at-risk or affected communities. Requested UC report covers process, administration and awards including recipients."
  | .als => "Public Health disburses to the California tax-exempt ALS Association Golden West Chapter for its California network on prevention, treatment and cure. Report spending including specific grants, projects and events."
  | .officers => "Highway Patrol allocates to the Peace Officers’ Memorial Commission. The Peace Officers Memorial Foundation posts the annual report."
  | .animals => "Develop ongoing deduction awareness and seek continued gifts, e.g., roundtables and literature via reporting-current local animal agencies or shelters, SPCA or humane society affiliates. Remainder funds Vehicle §5168(c),(e) grants, exempt from (d). Never displace General Fund money."
  | .mental => "Highway Patrol disburses to NAMI California to train peace officers in safe assistance and engagement."
  | .food => "Social Services allocates only to direct Emergency Food Assistance Program services."
  | .parks => "Parks and Recreation issues annual day-use passes under §18900.1 and protects and preserves state parks."
  | .firefighters => "Fire Foundation ceremonies honor the fallen and assist loved ones. The guide serves their spouses and children."
  | _ => ""

structure GrantBudget where
  code : Nat
  transfer : Date
  returnFiledYear : Nat
  fundCents : Nat
  appropriatedCents : Nat
  ftbAndControllerAdministrativeCosts : Nat
  ftbAndControllerOtherArticleCosts : Nat
  designatedAdditionalAgencyCosts : Nat
  recipientAdministration : Nat
  recipientPromotion : Nat
  uses : List ProgramExpense
  grantsSpentOutsideCalifornia : Nat
  generalFundMoneyReplaced : Nat
  jointRulesCommitteeSupervised : Bool
  followsMajorityEnactedBylaws : Bool
  deriving Repr, ToJson, FromJson

/-- 2001 Chapter 274 §1 itself appropriated the already transferred officer money. -/
def appropriatedNow (f : Fund) (x : GrantBudget) : Nat :=
  if continuous f || (f == .officers && x.transfer.stamp < 20010908) then x.fundCents
  else min x.fundCents x.appropriatedCents

def reimbursementFor (f : Fund) (x : GrantBudget) :=
  x.ftbAndControllerAdministrativeCosts +
    (if f == .dementia then 0 else x.ftbAndControllerOtherArticleCosts) +
    (if reimbursedAgencies f == .none then 0 else x.designatedAdditionalAgencyCosts)

def expenseBound (f : Fund) (allocation admin promotion : Nat) : Prop :=
  match f with
  | .pediatric | .breast => 100 * (promotion + admin) ≤ 5 * allocation
  | .animals => 100 * promotion ≤ 5 * allocation ∧ 100 * admin ≤ 5 * allocation
  | .advocacy => 10 * allocation ≤ 100 * promotion
  | .mental => 100 * admin ≤ 5 * allocation
  | .food | .als => admin = 0
  | .supplies => promotion + admin = 0
  | _ => True

theorem expenseBound_agrees (f : Fund) (a m p : Nat) :
    expenseMeets f a m p = true ↔ expenseBound f a m p := by
  cases f <;> simp [expenseMeets,expenseBound] <;> omega

def proposedUses (f : Fund) (x : GrantBudget) : Bool :=
  x.uses.all (publicPurposes f).contains &&
  (f != .dementia || x.grantsSpentOutsideCalifornia == 0) &&
  (f != .firefighters || x.returnFiledYear ≥ 2004 ||
      x.uses.all (· == .maintainOrRepairCapitolFireMemorial)) &&
  (f != .animals || x.generalFundMoneyReplaced == 0) &&
  (f != .advocacy || (x.followsMajorityEnactedBylaws && x.jointRulesCommitteeSupervised))

def programUses (f : Fund) (x : GrantBudget) : Prop :=
  (∀ u ∈ x.uses, u ∈ publicPurposes f) ∧
  (f = .advocacy → x.jointRulesCommitteeSupervised ∧ x.followsMajorityEnactedBylaws) ∧
  (f = .dementia → x.grantsSpentOutsideCalifornia = 0) ∧
  (f = .animals → x.generalFundMoneyReplaced = 0) ∧
  (f = .firefighters → x.returnFiledYear < 2004 → ∀ u ∈ x.uses, u = .maintainOrRepairCapitolFireMemorial)

theorem programUses_agrees (f : Fund) (x : GrantBudget) :
    proposedUses f x = true ↔ programUses f x := by
  simp [proposedUses,programUses]
  grind

structure GrantAccounts where
  availableAppropriation : Nat
  articleCostReimbursements : Nat
  allCostsFunded : Bool
  programBalance : Nat
  compliesWithNumericalSpendingLimits : Bool
  listedUsesPermitted : Bool
  balanceAfterProposedAdministrationAndPromotion : Nat
  deriving Repr, DecidableEq, ToJson

def grantAccounts (f : Fund) (x : GrantBudget) : GrantAccounts :=
  let money := appropriatedNow f x
  let expenses := reimbursementFor f x
  let rest := money - expenses
  let spending := x.recipientPromotion + x.recipientAdministration
  ⟨money,expenses,decide (money ≥ expenses),rest,
    spending ≤ rest && expenseMeets f rest x.recipientAdministration x.recipientPromotion,
    proposedUses f x,rest-spending⟩

def accountTerms (f : Fund) (x : GrantBudget) (a : GrantAccounts) : Prop :=
  let budget := continuous f ∨ (f = .officers ∧ x.transfer.stamp < 20010908)
  (budget → a.availableAppropriation = x.fundCents) ∧
  (¬budget → a.availableAppropriation = min x.appropriatedCents x.fundCents) ∧
  a.articleCostReimbursements = reimbursementFor f x ∧
  (a.allCostsFunded ↔ a.articleCostReimbursements ≤ a.availableAppropriation) ∧
  a.programBalance = a.availableAppropriation - a.articleCostReimbursements ∧
  (a.compliesWithNumericalSpendingLimits ↔
     expenseBound f a.programBalance x.recipientAdministration x.recipientPromotion ∧
     x.recipientAdministration + x.recipientPromotion ≤ a.programBalance) ∧
  (a.listedUsesPermitted ↔ programUses f x) ∧
  a.balanceAfterProposedAdministrationAndPromotion = a.programBalance - x.recipientAdministration - x.recipientPromotion

theorem accountTerms_agree (f : Fund) (x : GrantBudget) (a : GrantAccounts) :
    grantAccounts f x = a ↔ accountTerms f x a := by
  rcases a with ⟨money,cost,enough,rest,limit,uses,net⟩
  unfold grantAccounts accountTerms
  simp only []
  rw [GrantAccounts.mk.injEq,bool_equivalence _ enough,bool_equivalence _ limit,bool_equivalence _ uses]
  simp [appropriatedNow,expenseBound_agrees,programUses_agrees,Nat.min_comm x.appropriatedCents]
  grind

structure GrantOrder where
  additionalCostRecipients : AdditionalCosts
  continuingAppropriation : Bool
  programRecipient : String
  websiteReport : ReportingMandate
  directions : String
  amountsCents : GrantAccounts
  deriving Repr, DecidableEq, ToJson

def grantDateFacts := "Provide the actual transfer date and filing year, and document any same-day officer balance already appropriated by Chapter 274."

def earliestGrantYear (f : Fund) : Nat :=
  match f with
  | .pediatric | .parkinson => 2026
  | .animals => 2025
  | _ => firstCheckoff f

def spendingRun (f : Fund) (x : GrantBudget) : Outcome GrantOrder :=
  recordWhen (f.code == x.code && earliestGrantYear f ≤ x.returnFiledYear)
    (x.transfer.valid && x.returnFiledYear ≤ x.transfer.year &&
     (f != .officers || x.transfer.stamp != 20010908 || x.fundCents ≤ x.appropriatedCents))
    grantDateFacts
    ⟨reimbursedAgencies f,continuous f,f.program,fundReporting f,fundDirections f,grantAccounts f x⟩

def spendingLaw (f : Fund) (x : GrantBudget) : Outcome GrantOrder → Prop :=
  recordLaw (x.returnFiledYear ≥ earliestGrantYear f ∧ x.code = f.code)
    (x.returnFiledYear ≤ x.transfer.year ∧ x.transfer.valid ∧
     (f = .officers → x.transfer.stamp = 20010908 → x.fundCents ≤ x.appropriatedCents))
    grantDateFacts fun a =>
      a.additionalCostRecipients = reimbursedAgencies f ∧ a.continuingAppropriation = continuous f ∧
      a.programRecipient = f.program ∧ a.websiteReport = fundReporting f ∧
      a.directions = fundDirections f ∧ accountTerms f x a.amountsCents

theorem spending_agrees (f : Fund) (x : GrantBudget) (y : Outcome GrantOrder) :
    spendingRun f x = y ↔ spendingLaw f x y := by
  apply record_agrees
  · simp; grind
  · simp; grind
  · rintro ⟨a,b,r,w,d,m⟩
    rw [GrantOrder.mk.injEq,accountTerms_agree]
    grind

def sampleBudget (f : Fund) : GrantBudget :=
  ⟨f.code,⟨2026,6,1⟩,2026,12000,12000,2000,0,0,0,if f == .advocacy then 1000 else 0,
    publicPurposes f,0,0,true,true⟩

def programDistribution (f : Fund) : Rule :=
  rule (spendingLaw f) (spendingRun f) (spending_agrees f) (sampleBudget f)

theorem prior_firefighter_receipts :
    proposedUses .firefighters { sampleBudget .firefighters with returnFiledYear := 2003 } = false ∧
    proposedUses .firefighters { sampleBudget .firefighters with returnFiledYear := 2004 } = true ∧
    appropriatedNow .officers { sampleBudget .officers with
      returnFiledYear := 2001, transfer := ⟨2001,9,7⟩, appropriatedCents := 0 } = 12000 := by decide +kernel

theorem pass_designation_required :
    ¬proposedUses .parks {sampleBudget .parks with uses := [.passesWithout18900_1PassDesignation]} :=
    by decide +kernel

end TaxLaw.CheckCalifornia
