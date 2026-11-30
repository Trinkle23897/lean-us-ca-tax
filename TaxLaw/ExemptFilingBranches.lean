import TaxLaw.ExemptionClassBranches
namespace TaxLaw.EntityIncomeLaw
open Lean
def politics (ca newsletter : Bool) (x : PoliticalYear) :=
   let s := amountsFor (x.items.map (fundEarnings ca))
   TaxExempt.politicalAssessment ca newsletter s.gross s.costs

def branchesPower : LocalCases.Branches (Noncompliance) (PowerRule) where
   subject := fun x => mayRestrict x
   overrideRule := fun x => x.amendmentForNewName
   elsewhere := fun _ => some (.neither)
   normal := fun x => some (powersByOrigin x.domesticCorp)
   exceptional := fun _ => some (.neither)

theorem decidePower (x : Noncompliance) :
   some (corporatePowers x) = (branchesPower).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPower,corporatePowers] <;> grind

def branchesRevocation : LocalCases.Branches (Noncompliance) (Bool) where
   subject := fun x => x.exemptArticle1
   overrideRule := fun x => x.activitiesOutsideGrant || x.failure19504
   elsewhere := fun _ => some (false)
   normal := fun x => some (x.endOfTwelfthMonthPassed && x.missedAnyRequiredChapterReturnOrPart11Or10_2Amount)
   exceptional := fun _ => some (true)

theorem decideRevocation (x : Noncompliance) :
   some (authorityToRevoke x) = (branchesRevocation).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRevocation,authorityToRevoke] <;> grind

def branchesRevivor : LocalCases.Branches (Revivor) (Bool × Bool) where
   subject := fun x => x.ground == .exempt23775 || x.ground == .exempt23301or23301_5
   overrideRule := fun x => x.ground == .exempt23301or23301_5
   elsewhere := fun _ => some (false,false)
   normal := fun x => some (conditionsOfRevivor x,false)
   exceptional := fun _ => some (false,true)

theorem decideRevivor (x : Revivor) :
   some (remedies x) = (branchesRevivor).assigned x := by
   cases h:x.ground <;> simp [LocalCases.Branches.assigned,branchesRevivor,remedies,h] <;> grind

def branchesRestore : LocalCases.Branches (Reestablishment) (Bool) where
   subject := fun x => ordinaryRelief x
   overrideRule := fun x => x.lost == .outsideActivity
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun x => some (extraProof x)

theorem decideRestore (x : Reestablishment) :
   some (statusRemedy x) = (branchesRestore).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRestore,statusRemedy] <;> grind

def branchesScope : LocalCases.Branches (UnderReview) (Bool) where
   subject := fun x => x.category != .other
   overrideRule := fun x => excludedOrganization x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideScope (x : UnderReview) :
   some (subjectPlan x) = (branchesScope).assigned x := by
   simp [LocalCases.Branches.assigned,branchesScope,subjectPlan] <;> grind

def branchesFiling : LocalCases.Branches (UnrelatedFiler) (FilingDuty) where
   subject := fun x => x.exemptArticleOne && x.hasArticleTwoIncome
   overrideRule := fun x => x.educationIRA23712
   elsewhere := fun _ => none
   normal := fun x => some (⟨5,15,true,true,TaxExempt.needs109 x.unrelatedGross⟩)
   exceptional := fun x => some (⟨4,15,true,true,TaxExempt.needs109 x.unrelatedGross⟩)

theorem decideFiling (x : UnrelatedFiler) :
   article2Return x = (branchesFiling).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFiling,article2Return] <;> grind

def branchesStatement : LocalCases.Branches (StatementQuery) (PossibleDemand) where
   subject := fun x => x.exempt23772a
   overrideRule := fun x => x.exceptedChurchAuxiliaryConventionOrReligiousOrder
   elsewhere := fun _ => none
   normal := fun x => some (⟨true,5,15,x.religiousRefusalFromSincereBelief,true⟩)
   exceptional := fun x => some (⟨true,5,15,x.religiousRefusalFromSincereBelief,false⟩)

theorem decideStatement (x : StatementQuery) :
   statementRules x = (branchesStatement).assigned x := by
   simp [LocalCases.Branches.assigned,branchesStatement,statementRules] <;> grind

def branchesLocation : LocalCases.Branches (Instrument) (Bool) where
   subject := fun x => x.stateInstrumentality && x.exemptionGrantedByCAStatute && x.appliesToChapterTwoOrThree
   overrideRule := fun x => x.grantStamp<19850101
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideLocation (x : Instrument) :
   some (mustBeInPart x) = (branchesLocation).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLocation,mustBeInPart] <;> grind

def branchesBingo : LocalCases.Branches (Bingo) (Bool) where
   subject := fun x => x.exemptArticle && x.permittedPenal326_5
   overrideRule := fun x => !x.proceedsExclusivelyCharitable
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideBingo (x : Bingo) :
   some (protectedGame x) = (branchesBingo).assigned x := by
   simp [LocalCases.Branches.assigned,branchesBingo,protectedGame] <;> grind

def branchesTransaction : LocalCases.Branches (Proposed) (Bool) where
   subject := fun x => subjectPlan x.organization && TaxExempt.related x.counterparty
   overrideRule := fun x => isSupplemental x
   elsewhere := fun _ => some (false)
   normal := fun x => some (TaxExempt.suspectWith false false x.activity)
   exceptional := fun x => some (TaxExempt.suspectWith true true x.activity)

theorem decideTransaction (x : Proposed) :
   some (prohibited x) = (branchesTransaction).assigned x := by
   cases e : isSupplemental x <;> simp [LocalCases.Branches.assigned,branchesTransaction,prohibited,e] <;> grind

def branchesConduct : LocalCases.Branches (Prohibition) (RevocationTest) where
   subject := fun x => effectiveViolation x
   overrideRule := fun x => benefitRestored x
   elsewhere := fun _ => some (⟨false,false,false,false,false⟩)
   normal := fun x => some (⟨true,deniedThisYear x,eligibleToClaim x,false,deniedThisYear x⟩)
   exceptional := fun x => some (⟨true,deniedThisYear x,true,true,false⟩)

theorem decideConduct (x : Prohibition) :
   some (violationTest x) = (branchesConduct).assigned x := by
   cases h : effectiveViolation x <;> simp [LocalCases.Branches.assigned,branchesConduct,violationTest,deniedThisYear,eligibleToClaim,benefitRestored,h] <;> grind

def branchesGrantees : LocalCases.Branches (StateExit) (Bool × Bool) where
   subject := fun x => x.privateFoundation
   overrideRule := fun x => alternativeExit x
   elsewhere := fun _ => some (false,false)
   normal := fun x => some (transfersQualify x,x.transferredAssetsToOtherFoundationInAdjustment)
   exceptional := fun x => some (true,x.transferredAssetsToOtherFoundationInAdjustment)

theorem decideGrantees (x : StateExit) :
   some (endInState x) = (branchesGrantees).assigned x := by
   simp [LocalCases.Branches.assigned,branchesGrantees,endInState] <;> grind

def branchesElect : LocalCases.Branches (ElectoralPeriod) (Bool) where
   subject := fun x => electionClass x.organizationClass && x.madeAsPrescribed.any (·<x.ends)
   overrideRule := fun x => x.churchOrIntegratedAuxiliarySelfOrAffiliate || x.revokedAsPrescribed.any (·≤x.begins)
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideElect (x : ElectoralPeriod) :
   some (statuteInEffect x) = (branchesElect).assigned x := by
   simp [LocalCases.Branches.assigned,branchesElect,statuteInEffect] <;> grind

def branchesAffiliate (k : Bool) : LocalCases.Branches (JointAdvocacy) (Nat) where
   subject := fun x => limitedGroup x
   overrideRule := fun x => !x.thisMemberDirectlyOrIndirectlyBindsOtherMembers
   elsewhere := fun _ => none
   normal := fun x => some (x.boundMemberCongressCosts+(if k then x.boundMemberCALegislatureCosts else 0))
   exceptional := fun _ => some (0)

theorem decideAffiliate (k : Bool) (x : JointAdvocacy) :
   additionalLobbying k x = (branchesAffiliate k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAffiliate,additionalLobbying] <;> grind

def branchesFund (k : Bool) : LocalCases.Branches (PoliticalYear) (TaxExempt.Assessment) where
   subject := fun x => qualifiedFund x
   overrideRule := fun x => forNewsletter x.category
   elsewhere := fun _ => none
   normal := fun x => some (politics k false x)
   exceptional := fun x => some (politics k true x)

theorem decideFund (k : Bool) (x : PoliticalYear) :
   politicalIncome k x = (branchesFund k).assigned x := by
   cases h : forNewsletter x.category <;> simp [LocalCases.Branches.assigned,branchesFund,politicalIncome,annualFundAssessment,politics,h]
end TaxLaw.EntityIncomeLaw
