import TaxLaw.RetailAssessmentsByStatute
namespace TaxLaw.RetailTransactionsLaw
open Lean
def branchesCaption (k : Bool) : LocalCases.Branches (Unit) (String) where
   subject := fun _ => true
   overrideRule := fun _ => false
   elsewhere := fun _ => none
   normal := fun _ => some (if k then "Marketplace Facilitator Act" else "Streamlined Sales Tax Project")
   exceptional := fun _ => none

theorem decideCaption (k : Bool) (x : Unit) :
   some (actName k x) = (branchesCaption k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCaption,actName] <;> grind

def branchesCertification : LocalCases.Branches (Certification) (Bool × Bool × Bool) where
   subject := fun x => x.jointCertificationBySignatories
   overrideRule := fun _ => false
   elsewhere := fun x => some ((x.usStateOrDC && x.hasEnteredAgreement,false,false))
   normal := fun x => some ((x.usStateOrDC && x.hasEnteredAgreement,x.softwareComputesTaxByJurisdiction && x.computesRemittance && x.keepsRecord,x.agentPerformsAllSellerFunctions))
   exceptional := fun _ => none

theorem decideCertification (x : Certification) :
   some (certified x) = (branchesCertification).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCertification,certified] <;> grind

def branchesDelegation : LocalCases.Branches (Bool) (Representation) where
   subject := fun _ => true
   overrideRule := fun x => !x
   elsewhere := fun _ => none
   normal := fun _ => some (⟨boardMembers,true,true,true⟩)
   exceptional := fun _ => some (⟨boardMembers,false,true,true⟩)

theorem decideDelegation (x : Bool) :
   some (represent x) = (branchesDelegation).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDelegation,represent] <;> grind

def branchesToSign : LocalCases.Branches (Shops.Agreement) (Bool) where
   subject := fun x => x.stateRatesRestricted && x.uniformSourcingExemptionsRemittanceReturns && x.centralRegistration && x.noNexusFromRegistrationAndCollectionAlone && x.uniformBasesStateAdminLimitsDatesNoticesForLocal && x.allowancesAndJointCostStudyPermitted
   overrideRule := fun x => !x.priorAndContinuingCompliance || !x.privacyAndConfidentiality || !x.privateAndNonmemberAdvisoryCouncils
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideToSign (x : Shops.Agreement) :
   some (Shops.permission x) = (branchesToSign).assigned x := by
   simp [LocalCases.Branches.assigned,branchesToSign,Shops.permission] <;> grind

def branchesForce : LocalCases.Branches (Bool × Bool) (Consequences) where
   subject := fun x => x.1
   overrideRule := fun x => x.2
   elsewhere := fun x => some (⟨true,false,false,x.2,false,false,false⟩)
   normal := fun _ => some (⟨true,true,false,false,false,false,false⟩)
   exceptional := fun _ => some (⟨true,true,false,true,false,false,false⟩)

theorem decideForce (x : Bool × Bool) :
   some (legalForce x) = (branchesForce).assigned x := by
   simp [LocalCases.Branches.assigned,branchesForce,legalForce] <;> grind

def branchesCovered : LocalCases.Branches (Platform) (Bool) where
   subject := fun x => marketContract x
   overrideRule := fun x => excludedSale x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideCovered (x : Platform) :
   some (coveredPlatform x) = (branchesCovered).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCovered,marketContract,excludedSale,coveredPlatform,Retail.facilitator] <;> grind

def branchesAdvertise : LocalCases.Branches (Advertiser) (Bool) where
   subject := fun x => x.advertisesPersonalProperty && x.refersPurchasersForCompletionOfSale
   overrideRule := fun x => x.participatesFurther
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideAdvertise (x : Advertiser) :
   some (onlyReferral x) = (branchesAdvertise).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAdvertise,onlyReferral] <;> grind

def branchesFeeScope : LocalCases.Branches (FeeScope) (Bool × Bool) where
   subject := fun x => x.eventDay.valid2025 && x.eventDay.stamp ≥ 20250627
   overrideRule := fun x => x.fee == .part21_1 || x.fee == .other
   elsewhere := fun _ => none
   normal := fun x => some ((x.relatedUnder267bAndRegulations,true))
   exceptional := fun x => some ((x.relatedUnder267bAndRegulations,false))

theorem decideFeeScope (x : FeeScope) :
   charges x = (branchesFeeScope).assigned x := by
   cases h : x.fee <;> simp [LocalCases.Branches.assigned,branchesFeeScope,charges,Shops.withinFee,h] <;> rfl

def branchesCourier : LocalCases.Branches (Retail.DeliveryNetwork) (Bool) where
   subject := fun x => x.onlineLocalPickup && x.localUnrelatedMerchant && x.neitherFreightMailNorPosted && x.distanceFeet ≤ 396000
   overrideRule := fun x => x.election
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideCourier (x : Retail.DeliveryNetwork) :
   some (Retail.excludedNetwork x) = (branchesCourier).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCourier,Retail.excludedNetwork] <;> grind

def branchesRental : LocalCases.Branches (Shops.CarBroker) (Bool) where
   subject := fun x => x.throughControlledOnlineForConsideration && x.passengerVehicleLeaseContinuingSalePurchase && x.registeredPublicRentalBusiness
   overrideRule := fun x => x.related267
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideRental (x : Shops.CarBroker) :
   some (Shops.isRentalException x) = (branchesRental).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRental,Shops.isRentalException] <;> grind

def branchesCounted : LocalCases.Branches (Listing) (Bool) where
   subject := fun x => x.throughOperatedMarketOnBehalfOfAnother && marketContract x.platform
   overrideRule := fun x => excludedSale x.platform
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideCounted (x : Listing) :
   some (countsForRegistration x) = (branchesCounted).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCounted,countsForRegistration,coveredPlatform,marketContract,excludedSale,Retail.facilitator] <;> grind

def branchesCollect (k : Bool) : LocalCases.Branches (Listing) (Responsible) where
   subject := fun x => facilitatedRetail x && registered k x
   overrideRule := fun x => acceptedError x
   elsewhere := fun _ => some (.ordinaryLaw)
   normal := fun _ => some (.platform)
   exceptional := fun _ => some (.sellerAfter6046)

theorem decideCollect (k : Bool) (x : Listing) :
   some (owes k x) = (branchesCollect k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCollect,owes] <;> grind

def branchesIndependent : LocalCases.Branches (Bool × Bool × Bool) (Bool) where
   subject := fun x => x.1 && x.2.2
   overrideRule := fun x => x.2.1
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideIndependent (x : Bool × Bool × Bool) :
   some (registerOutsideMarket x) = (branchesIndependent).assigned x := by
   simp [LocalCases.Branches.assigned,branchesIndependent,registerOutsideMarket] <;> grind

def branchesVolume : LocalCases.Branches (Retail.Years × Nat) (Nat × Nat × Bool × Bool) where
   subject := fun x => !Retail.reaches x.1
   overrideRule := fun x => Retail.reaches x.1 x.2
   elsewhere := fun x => some ((x.1.prior.sum,x.1.beforeThisSale.sum,true,Retail.reaches x.1 x.2))
   normal := fun x => some ((x.1.prior.sum,x.1.beforeThisSale.sum,false,false))
   exceptional := fun x => some ((x.1.prior.sum,x.1.beforeThisSale.sum,false,true))

theorem decideVolume (x : Retail.Years × Nat) :
   some (volumeBeforeAfter x) = (branchesVolume).assigned x := by
   simp [LocalCases.Branches.assigned,branchesVolume,volumeBeforeAfter] <;> grind

def branchesRelief : LocalCases.Branches (ErrorClaim) (HistoricRelief) where
   subject := fun x => eligiblePeriod x
   overrideRule := fun x => x.liabilityShiftedToSellerUnder6046
   elsewhere := fun _ => none
   normal := fun x => some (⟨Shops.possible x.claim,Shops.possible x.claim,x.claim.collectedUnremittedCents,true⟩)
   exceptional := fun x => some (⟨Shops.possible x.claim,0,x.claim.collectedUnremittedCents,true⟩)

theorem decideRelief (x : ErrorClaim) :
   relief x = (branchesRelief).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRelief,relief] <;> grind

def branchesInForce : LocalCases.Branches (Operation) (Bool) where
   subject := fun x => x.day.valid
   overrideRule := fun x => x.day.stamp < 20191001 || (x.invalidityElsewhere && !x.independentEffectPossible)
   elsewhere := fun _ => none
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideInForce (x : Operation) :
   severable x = (branchesInForce).assigned x := by
   simp [LocalCases.Branches.assigned,branchesInForce,severable] <;> grind
end TaxLaw.RetailTransactionsLaw
