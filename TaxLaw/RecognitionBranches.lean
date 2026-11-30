import TaxLaw.FundAndTrustExceptions
namespace TaxLaw.EntityIncomeLaw
open Lean
def charterOutcome (ca : Bool) (x : CharterCase) (required : Bool) : ConditionsOfCharter :=
   let n := x.notices
   ⟨initialStatusBar ca n,required && !n.nonFoundationNoticeInTimeAndManner,
       if ca && required then some (noticeDeadline n) else none,
       n.privateFoundation && !meetsInstrument ca false x,giftDenied ca x,!ca && n.sponsoring4966⟩

def branchesHospital (k : Bool) : LocalCases.Branches (CentralServices) (Bool × Bool) where
   subject := fun x => admitsCoop k x
   overrideRule := fun x => !x.exemptionGrantedThroughThisTreatment
   elsewhere := fun _ => some (false,false)
   normal := fun _ => some (true,true)
   exceptional := fun _ => some (true,false)

theorem decideHospital (k : Bool) (x : CentralServices) :
   some (healthCoop k x) = (branchesHospital k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesHospital,healthCoop] <;> grind

def branchesImpose : LocalCases.Branches (Status511) (Tariff × Bool) where
   subject := fun x => fiduciary511 x || corporation511 x
   overrideRule := fun x => fiduciary511 x
   elsewhere := fun _ => some (.outside,false)
   normal := fun x => some (.corporate,x.titleCorporation501c2 && x.netPaidToExempt501aOrCollectionCostsExceedReceipts && x.filesConsolidatedWithExemptRecipient)
   exceptional := fun x => if corporation511 x then none else some (.fiduciary,false)

theorem decideImpose (x : Status511) :
   impose511 x = (branchesImpose).assigned x := by
   simp [LocalCases.Branches.assigned,branchesImpose,impose511] <;> grind

def branchesOffset : LocalCases.Branches (ForeignCredit) (Nat) where
   subject := fun x => x.subject511
   overrideRule := fun x => x.taxesOfForeignCountriesOrUSPossessions>min x.beforeCredit x.maximum901ComputedUsingUBTI
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.taxesOfForeignCountriesOrUSPossessions)
   exceptional := fun x => some (min x.beforeCredit x.maximum901ComputedUsingUBTI)

theorem decideOffset (x : ForeignCredit) :
   some (exemptForeignCredit x) = (branchesOffset).assigned x := by
   simp [LocalCases.Branches.assigned,branchesOffset,exemptForeignCredit,TaxExempt.restrictedFTC] <;> grind

def branchesAcquired : LocalCases.Branches (DebtLaw) (Commencement) where
   subject := fun x => x.yearBegan≥1990
   overrideRule := fun x => x.interestAcquired≤19871013
   elsewhere := fun x => some (⟨false,false,x.interestUnderEdCode69980i⟩)
   normal := fun x => some (⟨x.propertyAcquired≥19871014,true,x.interestUnderEdCode69980i⟩)
   exceptional := fun x => some (⟨x.propertyAcquired≥19871014,false,x.interestUnderEdCode69980i⟩)

theorem decideAcquired (x : DebtLaw) :
   some (partnershipDebt x) = (branchesAcquired).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAcquired,partnershipDebt] <;> grind

def branchesAgNotice : LocalCases.Branches (AGAction) (AGDecision) where
   subject := fun x => x.charitableCorporation12582_1RequiredToFile
   overrideRule := fun x => x.previouslyDisallowedUnder2000Act
   elsewhere := fun _ => none
   normal := fun x => some (⟨x.allPastAndCurrentDocumentsReceivedByAG,lastCureDay x,requiredRevocation x,false,false⟩)
   exceptional := fun x => some (⟨x.allPastAndCurrentDocumentsReceivedByAG,lastCureDay x,requiredRevocation x,true,x.ftbReceivedAGConfirmation.any (·≤x.asOfDay) && statusRemedy {x.restoration with lost:=.attorneyGeneral}⟩)

theorem decideAgNotice (x : AGAction) :
   agDecision x = (branchesAgNotice).assigned x := by
   cases o : x.previouslyDisallowedUnder2000Act <;> simp [LocalCases.Branches.assigned,branchesAgNotice,agDecision,o] <;> grind

def branchesBenefits (k : Bool) : LocalCases.Branches (BenefitPlan) (PlanObligations) where
   subject := fun x => underPlan k x
   overrideRule := fun x => x.acceptedCollectiveAgreementAndGoodFaith
   elsewhere := fun x => some (⟨false,noticeRuleMet k x,x.employerElectedToGroupOwnMultiplePlans⟩)
   normal := fun x => some (⟨!x.allClassesAfterAnyGrouping.all benefitsPass,noticeRuleMet k x,x.employerElectedToGroupOwnMultiplePlans⟩)
   exceptional := fun x => some (⟨false,noticeRuleMet k x,x.employerElectedToGroupOwnMultiplePlans⟩)

theorem decideBenefits (k : Bool) (x : BenefitPlan) :
   some (benefits k x) = (branchesBenefits k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesBenefits,benefits] <;> grind

def branchesCharter (k : Bool) : LocalCases.Branches (CharterCase) (ConditionsOfCharter) where
   subject := fun x => !deemedByIRS k x
   overrideRule := fun x => nonFoundationNotice k x.notices
   elsewhere := fun x => some (⟨initialStatusBar k x.notices,false,none,false,false,!k && x.notices.sponsoring4966⟩)
   normal := fun x => some (charterOutcome k x false)
   exceptional := fun x => some (charterOutcome k x true)

theorem decideCharter (k : Bool) (x : CharterCase) :
   some (checkCharter k x) = (branchesCharter k).assigned x := by
   cases d : deemedByIRS k x <;> cases e : nonFoundationNotice k x.notices <;>
      simp [LocalCases.Branches.assigned,branchesCharter,checkCharter,charterOutcome,d,e]

def branchesContinuation : LocalCases.Branches (PrivateStatus) (Bool × Option Nat) where
   subject := fun x => x.firstDayAfterTermination.isSome
   overrideRule := fun x => x.transferredBetweenFoundationsInReorganizationOrAdjustment
   elsewhere := fun x => some (privateNow x || x.wasPrivateAtOrAfterRelevant1969Or1970Date,none)
   normal := fun x => some (privateNow x,x.firstDayAfterTermination)
   exceptional := fun x => some (privateNow x,none)

theorem decideContinuation (x : PrivateStatus) :
   some (foundationHistory x) = (branchesContinuation).assigned x := by
   cases d : x.firstDayAfterTermination <;> cases t : x.transferredBetweenFoundationsInReorganizationOrAdjustment <;> simp [LocalCases.Branches.assigned,branchesContinuation,foundationHistory,d,t]

def branchesDesignated : LocalCases.Branches (Designations) (OrderResult) where
   subject := fun x => x.within501p2 && max 20031111 x.firstPublicationStamp≤x.taxEventStamp
   overrideRule := fun x => x.allRescindedStamp.any (·≤x.taxEventStamp)
   elsewhere := fun x => some (⟨false,false,false,x.within501p2 && x.challengeInRelevantTaxLiabilityProceedings,false,refundAuthority x⟩)
   normal := fun x => some (⟨true,false,true,x.within501p2 && x.challengeInRelevantTaxLiabilityProceedings,false,refundAuthority x⟩)
   exceptional := fun x => some (⟨false,false,false,x.within501p2 && x.challengeInRelevantTaxLiabilityProceedings,false,refundAuthority x⟩)

theorem decideDesignated (x : Designations) :
   some (restrictions true x) = (branchesDesignated).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDesignated,restrictions,during] <;> grind

def branchesDeposit : LocalCases.Branches (TaxExempt.EducationContribution) (Nat) where
   subject := fun x => x.priorByThisDonor≤x.priorAllDonors
   overrideRule := fun x => !x.cash || (x.afterAge18 && !x.specialNeeds)
   elsewhere := fun _ => none
   normal := fun x => some (min (TaxExempt.contributionCap x-x.priorByThisDonor) (2000-x.priorAllDonors))
   exceptional := fun _ => some (0)

theorem decideDeposit (x : TaxExempt.EducationContribution) :
   regularDeposit x = (branchesDeposit).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDeposit,regularDeposit,TaxExempt.roomESA] <;> grind

def branchesAnnual : LocalCases.Branches (TaxExempt.Annual) (TaxExempt.AnnualFinding) where
   subject := fun x => returnTests x != .none
   overrideRule := fun x => returnTests x == .canUse199N
   elsewhere := fun x => some (⟨.none,0,0,false,false,TaxExempt.revocationDay x.agEnforcement⟩)
   normal := fun x => some (TaxExempt.reporting x)
   exceptional := fun x => some (⟨.canUse199N,0,0,expectedRemoval x,expectedRemoval x && x.reasonableCause,TaxExempt.revocationDay x.agEnforcement⟩)

theorem decideAnnual (x : TaxExempt.Annual) :
   some (TaxExempt.reporting x) = (branchesAnnual).assigned x := by
   cases t : returnTests x <;> simp [LocalCases.Branches.assigned,branchesAnnual,t] <;>
      unfold returnTests at t <;> simp [TaxExempt.reporting,expectedRemoval,returnTests,t]
end TaxLaw.EntityIncomeLaw
