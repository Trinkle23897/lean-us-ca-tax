import TaxLaw.ResaleCaseDistinctions
namespace TaxLaw.RetailTransactionsLaw
open Lean
def branchesPermitPlaces : LocalCases.Branches (Applicant) (Licensing) where
   subject := fun x => x.seeksToSellHereAndNoPermitException
   overrideRule := fun x => x.renewalOrIssuanceAfterPriorSuspensionOrRevocation
   elsewhere := fun x => some (⟨0,true,x.boardProvidedForm,0,true,x.changedAddressOfExistingPermitWithRequiredNotice,if x.renewalOrIssuanceAfterPriorSuspensionOrRevocation then 100 else 0⟩)
   normal := fun x => some (⟨x.application.distinctPlaces,true,x.boardProvidedForm,Permits.issue x.application,true,x.changedAddressOfExistingPermitWithRequiredNotice,0⟩)
   exceptional := fun x => some (⟨x.application.distinctPlaces,true,x.boardProvidedForm,Permits.issue x.application,true,x.changedAddressOfExistingPermitWithRequiredNotice,100⟩)

theorem decidePermitPlaces (x : Applicant) :
   some (licensing x) = (branchesPermitPlaces).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPermitPlaces,licensing] <;> grind

def branchesLocalApplication : LocalCases.Branches (LocalApplicant) (DutiesOfLocality) where
   subject := fun x => collected x
   overrideRule := fun x => x.additionalInformationRequired
   elsewhere := fun x => some (⟨x.intendsToSellInJurisdiction && x.hasSellerPermitAccountNumber,x.intendsToSellInJurisdiction,false,false,none,true,false⟩)
   normal := fun x => some (⟨x.hasSellerPermitAccountNumber,true,true,x.boardReceivedDay.isSome,x.boardReceivedDay.map (·+30),true,false⟩)
   exceptional := fun x => some (⟨x.hasSellerPermitAccountNumber,true,true,x.boardReceivedDay.isSome,x.boardReceivedDay.map (·+120),true,false⟩)

theorem decideLocalApplication (x : LocalApplicant) :
   some (municipal x) = (branchesLocalApplication).assigned x := by
   cases e : x.additionalInformationRequired <;> simp [LocalCases.Branches.assigned,branchesLocalApplication,municipal,decisionDue,e,collected] <;> grind

def branchesCancelPermit : LocalCases.Branches (Permits.Hearing) (Bool) where
   subject := fun x => x.prescribedWrittenShowCauseNoticeServed.valid && x.hearingHeld.valid
   overrideRule := fun x => !x.violation || x.hearingHeld.stamp < (California.Statute.plusDays 10 x.prescribedWrittenShowCauseNoticeServed).stamp
   elsewhere := fun _ => none
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideCancelPermit (x : Permits.Hearing) :
   mayRevoke x = (branchesCancelPermit).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCancelPermit,mayRevoke,Permits.eligibleRevoke] <;> grind

def branchesPermitDenial : LocalCases.Branches (PermitDenial) (Refusal) where
   subject := fun x => x.asOf.valid && (x.applicant.writtenDenialEffectivelyServed.isNone || windowOpens x) &&
       x.applicant.requestedInWriting.all (fun day => day.valid && day.stamp≥x.noticeDated.stamp && windowOpens x)
   overrideRule := fun x => timelyAppeal x
   elsewhere := fun _ => none
   normal := fun x => some (⟨Permits.refuse x.applicant,x.applicant.ownInstallmentDefaultAfterIssuance,true,true,
       if windowOpens x then some (appealDue x) else none,false,windowOpens x && x.asOf.stamp > appealDue x⟩)
   exceptional := fun x => some (⟨Permits.refuse x.applicant,x.applicant.ownInstallmentDefaultAfterIssuance,true,true,
       if windowOpens x then some (appealDue x) else none,windowOpens x,false⟩)

theorem decidePermitDenial (x : PermitDenial) :
   decideRefusal x = (branchesPermitDenial).assigned x := by
   cases e : timelyAppeal x <;> simp [LocalCases.Branches.assigned,branchesPermitDenial,refusalAt,decideRefusal,e]

def branchesWithoutLicense : LocalCases.Branches (Unlicensed) (Bool × Bool) where
   subject := fun x => x.carriesOnAsInStateSeller && x.permitRequired
   overrideRule := fun x => x.allRequiredPermitsValidNeitherSuspendedNorRevoked
   elsewhere := fun _ => some ((false,false))
   normal := fun x => some ((true,x.corporation))
   exceptional := fun _ => some ((false,false))

theorem decideWithoutLicense (x : Unlicensed) :
   some (offense x) = (branchesWithoutLicense).assigned x := by
   simp [LocalCases.Branches.assigned,branchesWithoutLicense,offense] <;> grind

def branchesPermitTransfer : LocalCases.Branches (Permits.Predecessor) (Permits.Liability) where
   subject := fun x => validTransfer x
   overrideRule := fun x => x.retainedUltimateBps ≥ 8000
   elsewhere := fun _ => none
   normal := fun x => some (⟨Permits.exposure x,true,x.debts.map (Permits.included x)⟩)
   exceptional := fun x => some (⟨Permits.exposure x,false,x.debts.map (Permits.included x)⟩)

theorem decidePermitTransfer (x : Permits.Predecessor) :
   transferExposure x = (branchesPermitTransfer).assigned x := by
   apply Option.ext
   intro v
   rw [old_permit_exposure]
   cases v; simp [LocalCases.Branches.assigned,branchesPermitTransfer];grind

def branchesInactive : LocalCases.Branches (DormantSeller) (ConsequenceOfInactivity) where
   subject := fun x => x.reportingQuarterDay.valid
   overrideRule := fun x => certificatePenalty x
   elsewhere := fun _ => none
   normal := fun x => some (⟨!x.actuallyActive && x.holdsPermit,0,0,none⟩)
   exceptional := fun x => some (chargeForInactivity x)

theorem decideInactive (x : DormantSeller) :
   inactiveSeller x = (branchesInactive).assigned x := by
   simp [LocalCases.Branches.assigned,branchesInactive,inactiveSeller] <;> grind

def branchesVenue : LocalCases.Branches (Permits.Event) (Organizer) where
   subject := fun x => appliesToOperator x || requestedAtTradeShow x
   overrideRule := fun x => !appliesToOperator x
   elsewhere := fun _ => some (neither)
   normal := fun x => some (forMarket x)
   exceptional := fun x => some (forShow x)

theorem decideVenue (x : Permits.Event) :
   some (organizer x) = (branchesVenue).assigned x := by
   simp [LocalCases.Branches.assigned,branchesVenue,organizer] <;> grind

def branchesForms : LocalCases.Branches (AlternativeList) (Bool) where
   subject := fun x => x.operatorWithin6073 && x.requiredBusinessCode21663Forms
   overrideRule := fun x => !x.validPermitVerified && !x.certificateNoTaxableItemsObtained
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideForms (x : AlternativeList) :
   some (noMoreForms x) = (branchesForms).assigned x := by
   simp [LocalCases.Branches.assigned,branchesForms,noMoreForms] <;> grind

def branchesCatering : LocalCases.Branches (TruckSupply) (TruckDuties) where
   subject := fun x => x.sales.sellsToCateringOperator
   overrideRule := fun x => x.sales.validPermit
   elsewhere := fun _ => none
   normal := fun x => some (⟨true,true,x.sales.resalesFromVendorFacility114295 && x.sales.writtenProofOrReportRequired,
       (Permits.nextList x.sales.previousListings x.sales.writtenListing).map California.Date.stamp,
       x.writtenNoticeToReportMissingProof && x.sales.newlyPurchasingNoProofWithin30,
       500*x.sales.actualFailures,x.sales.perjuryStatementAndCauseCareNoWillfulNeglect⟩)
   exceptional := fun x => some (⟨false,true,x.sales.resalesFromVendorFacility114295 && x.sales.writtenProofOrReportRequired,
       (Permits.nextList x.sales.previousListings x.sales.writtenListing).map California.Date.stamp,
       x.writtenNoticeToReportMissingProof && x.sales.newlyPurchasingNoProofWithin30,
       500*x.sales.actualFailures,x.sales.perjuryStatementAndCauseCareNoWillfulNeglect⟩)

theorem decideCatering (x : TruckSupply) :
   caterer x = (branchesCatering).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCatering,caterer] <;> grind

def branchesHay : LocalCases.Branches (Permits.Feed) (Bool) where
   subject := fun x => x.exempt6358b && !x.otherTaxableRetail
   overrideRule := fun x => x.hayGrower && !x.onlyBeefFeedlotsOrDairies && !x.exclusivelyFarmerOwnedCoop
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideHay (x : Permits.Feed) :
   some (waivedForFeed x) = (branchesHay).assigned x := by
   simp [LocalCases.Branches.assigned,branchesHay,waivedForFeed] <;> grind

def branchesFlorist : LocalCases.Branches (Permits.Flowers) (Nat × Bool) where
   subject := fun x => x.retailFlowerPlantOrSimilar
   overrideRule := fun x => x.growerOwnProducts
   elsewhere := fun _ => some ((0,false))
   normal := fun x => some ((if x.noPermitAtStart then 500 else 0,x.withoutStructureOrShop))
   exceptional := fun _ => some ((0,false))

theorem decideFlorist (x : Permits.Flowers) :
   some (flowers x) = (branchesFlorist).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFlorist,flowers] <;> grind
end TaxLaw.RetailTransactionsLaw
