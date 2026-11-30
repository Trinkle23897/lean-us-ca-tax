import TaxLaw.ExemptFilingBranches
namespace TaxLaw.EntityIncomeLaw
open Lean
def transitionSection : Transition → Bool
  | .section633 .. => true | .section1006g _ => false
def excludedSection : Transition → Bool
  | .section633 e overrideHere => e || overrideHere | _ => false
def enumeratedAmendment : Transition → Bool
  | .section1006g i => i ≥ 1 && i ≤ 8 | _ => false

def domesticShareholder (x : Reorg.Unwind) : Reorg.Character :=
  if receivesExempt x.plan x.holder then .nonrecognition x.holder.dividendsPaidDeductionOfRICorREIT
  else if x.holder.personalHolding316b2B then .see301 else .stockExchange

def branchesReopen (k : Bool) : LocalCases.Branches (Reacquisition) (ExtraYear) where
   subject := fun x => Payout.relyOnWaiver x.redemption && x.additionalInterestCausesAssessment
   overrideRule := fun x => !x.redemption.waiver.subsequentAcquisitionWithinTenYearsNotInherited
   elsewhere := fun _ => some (.noneAdded)
   normal := fun x => notificationYear k x
   exceptional := fun _ => some (.noneAdded)

theorem decideReopen (k : Bool) (x : Reacquisition) :
   reopening k x = (branchesReopen k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesReopen,reopening,Payout.reopened] <;> grind

def branchesEstate : LocalCases.Branches (Payout.Executor) (Nat) where
   subject := fun x => Payout.permissible x
   overrideRule := fun x => x.distributedDay>Payout.close x || 20*Payout.concentration x≤7*(x.estate-x.deductions2053and2054)
   elsewhere := fun _ => none
   normal := fun x => some (min x.amountDistributed (if x.distributedDay>x.fourthAnniversaryDay then min (Payout.residual x) (min x.unpaidImmediatelyBefore x.paidFollowingYear) else Payout.residual x))
   exceptional := fun _ => some (0)

theorem decideEstate (x : Payout.Executor) :
   estateCap x = (branchesEstate).assigned x := by
   simp [LocalCases.Branches.assigned,branchesEstate,estateCap,Payout.afterDeath] <;> grind

def branchesOverseas (k : Bool) : LocalCases.Branches (Payout.RelatedSale) (Bool) where
   subject := fun x => x.foreignAcquirer && 2*x.neitherTaxedNorCFCEarnings>x.dividendsBeforeForeignRestriction
   overrideRule := fun x => k && x.acquisitionStamp<20150101
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideOverseas (k : Bool) (x : Payout.RelatedSale) :
   some (Payout.noAcquirerEP k x) = (branchesOverseas k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesOverseas,Payout.noAcquirerEP] <;> grind

def branchesFollows : LocalCases.Branches (FederalPurchase) (StatePurchase) where
   subject := fun x => x.day.valid
   overrideRule := fun x => x.day.stamp<20190701 || x.earlierContractRemainedBinding
   elsewhere := fun _ => none
   normal := fun x => some (if madeElection x then StatePurchase.boundInParts10_10_2and11 else .noSeparatePart11Election)
   exceptional := fun _ => some (.priorLaw)

theorem decideFollows (x : FederalPurchase) :
   samePurchase x = (branchesFollows).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFollows,samePurchase,Reorg.sameState] <;> grind

def branchesCaptive : LocalCases.Branches (Nat × Reorg.Captive) (Nat) where
   subject := fun x => x.1≥2008 || Reorg.captive x.2
   overrideRule := fun x => Reorg.captive x.2
   elsewhere := fun _ => some (10)
   normal := fun _ => some (15)
   exceptional := fun _ => some (40)

theorem decideCaptive (x : Nat × Reorg.Captive) :
   some (captiveRatio x) = (branchesCaptive).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCaptive,captiveRatio] <;> grind

def branchesDisregard : LocalCases.Branches (NoticeChange) (Bool) where
   subject := fun x => x.part11
   overrideRule := fun x => !x.change.any California.Date.valid
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideDisregard (x : NoticeChange) :
   some (disregardedBankNotice x) = (branchesDisregard).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDisregard,disregardedBankNotice] <;> grind

def branchesLiquidationLaw : LocalCases.Branches (Transition) (TransitionEffect) where
   subject := fun x => transitionSection x
   overrideRule := fun x => excludedSection x
   elsewhere := fun x => some (if enumeratedAmendment x then TransitionEffect.declaratorySameMannerAndPeriods else .outsideDeclaration)
   normal := fun _ => some (.preserved)
   exceptional := fun _ => some (.excluded)

theorem decideLiquidationLaw (x : Transition) :
   some (whichTransition x) = (branchesLiquidationLaw).assigned x := by
   cases x <;> simp [LocalCases.Branches.assigned,branchesLiquidationLaw,whichTransition,transitionSection,excludedSection,enumeratedAmendment] <;> grind

def branchesParentInsurer : LocalCases.Branches (InsurerLiquidation) (Bool × Nat) where
   subject := fun x => x.subjectTo332and24465h2
   overrideRule := fun x => x.reliefOrRegulatoryException
   elsewhere := fun _ => some (false,0)
   normal := fun x => some (x.parentInsurer,if x.distributingInsurer then min x.distributed x.earnings else 0)
   exceptional := fun _ => some (false,0)

theorem decideParentInsurer (x : InsurerLiquidation) :
   some (insurersLiquidating x) = (branchesParentInsurer).assigned x := by
   simp [LocalCases.Branches.assigned,branchesParentInsurer,insurersLiquidating] <;> grind

def branchesDischarge : LocalCases.Branches (California.Date × California.Date) (Bool) where
   subject := fun x => x.1.valid && x.2.valid && x.1.stamp≤x.2.stamp
   overrideRule := fun x => !(x.1.stamp≥19960101 && x.2.stamp≥19960101)
   elsewhere := fun _ => none
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideDischarge (x : California.Date × California.Date) :
   dischargeRule x = (branchesDischarge).assigned x := by
   rcases x with ⟨y,d⟩
   by_cases g : 19960101≤y.stamp <;> by_cases h : 19960101≤d.stamp <;>
       simp [LocalCases.Branches.assigned,branchesDischarge,dischargeRule,g,h]

def branchesDistrict : LocalCases.Branches (WaterCompany) (Bool) where
   subject := fun x => waterReviewed x
   overrideRule := fun x => !(x.established.stamp < 19770926 && x.legalOrBeneficialTitleVests.stamp ≤ 20080101)
   elsewhere := fun _ => none
   normal := fun x => some (x.mutual501c12TaxableInCalifornia && x.statutoryCommunityServicesDistrict && x.substantiallyAllForAssumptionOfServiceLiability && 100*x.memberContributionsForLossesAndExpenses≥85*x.totalIncome)
   exceptional := fun _ => some (false)

theorem decideDistrict (x : WaterCompany) :
   transferExempt x = (branchesDistrict).assigned x := by
   by_cases g : x.established.stamp < 19770926 <;> by_cases h : x.legalOrBeneficialTitleVests.stamp ≤ 20080101 <;>
       simp [LocalCases.Branches.assigned,branchesDistrict,transferExempt,eligibleWater,Reorg.specialWater,g,h]

def branchesWhichCredit : LocalCases.Branches (CreditType) (Bool) where
   subject := fun x => x != .other
   overrideRule := fun x => x == .minimum23453
   elsewhere := fun _ => some (false)
   normal := fun x => some (x == .chapter3_5)
   exceptional := fun _ => some (true)

theorem decideWhichCredit (x : CreditType) :
   some (stateSection383 x) = (branchesWhichCredit).assigned x := by
   cases x <;> decide +kernel

def branchesSeparate : LocalCases.Branches (Reorg.Acquisition) (Nat) where
   subject := fun x => x.acquiredControl1504orReorgACD
   overrideRule := fun x => x.fiveYearSameGroupAsModified || x.gainIssuerItself
   elsewhere := fun x => some (x.totalIncome)
   normal := fun x => some (x.totalIncome-min x.recognizedInPeriod x.remainingNetBuiltInGain)
   exceptional := fun x => some (x.totalIncome)

theorem decideSeparate (x : Reorg.Acquisition) :
   some (Reorg.separateGains x) = (branchesSeparate).assigned x := by
   simp [LocalCases.Branches.assigned,branchesSeparate,Reorg.separateGains] <;> grind

def branchesShareholder : LocalCases.Branches (Reorg.Unwind) (Reorg.Character) where
   subject := fun x => Reorg.full x.plan
   overrideRule := fun x => x.holder.foreignRecipientAndApplicableHoldingCompany
   elsewhere := fun _ => some (.other)
   normal := fun x => some (domesticShareholder x)
   exceptional := fun x => some (if x.holder.foreignCFC then Reorg.Character.stockExchange else .see301)

theorem decideShareholder (x : Reorg.Unwind) :
   some (receivedAs x) = (branchesShareholder).assigned x := by
   simp [LocalCases.Branches.assigned,branchesShareholder,receivedAs,Reorg.treatment,domesticShareholder,receivesExempt] <;> grind

def branchesAssetBasis : LocalCases.Branches (LiquidationItem) (Nat) where
   subject := fun x => x.entitled80PercentRecipient
   overrideRule := fun x => liquidatingIssuer x != 0 || x.importsNetLossOnQualifyingProperty
   elsewhere := fun x => some (x.property.value)
   normal := fun x => some (x.property.basis)
   exceptional := fun x => some (x.property.value)

theorem decideAssetBasis (x : LiquidationItem) :
   some (assetBasis x) = (branchesAssetBasis).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAssetBasis,assetBasis,Reorg.receivedBasis] <;> grind

def branchesIssuer : LocalCases.Branches (LiquidationItem) (Int) where
   subject := fun x => !(x.entitled80PercentRecipient && !x.barred337)
   overrideRule := fun x => Reorg.saleValue x.property < x.property.basis && ((!x.entitled80PercentRecipient && x.otherwise332Applies) || Reorg.relatedLossBar x.property)
   elsewhere := fun _ => some (0)
   normal := fun x => some (Reorg.issuerRecognition x.property false false)
   exceptional := fun _ => some (0)

theorem decideIssuer (x : LiquidationItem) :
   some (liquidatingIssuer x) = (branchesIssuer).assigned x := by
   simp [LocalCases.Branches.assigned,branchesIssuer,liquidatingIssuer,Reorg.issuerRecognition] <;> grind
end TaxLaw.EntityIncomeLaw
