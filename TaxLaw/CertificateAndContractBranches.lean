import TaxLaw.SaleExemptionsQuestions
namespace TaxLaw.SaleExemptionsLaw
open Lean
def branchesArt : LocalCases.Branches (ArtCollection) (CollectionStatus) where
   subject := fun x => x.originalVisualWork && Products.canBuy x.acquisition
   overrideRule := fun x => !publicAccess x
   elsewhere := fun x => some ({displayRight x with grantConditions:=false})
   normal := fun x => some ({displayRight x with grantConditions:=true})
   exceptional := fun x => some ({displayRight x with grantConditions:=false})

theorem decideArt (x : ArtCollection) :
   some (displayRight x) = (branchesArt).assigned x := by
   simp [LocalCases.Branches.assigned,branchesArt,displayRight] <;> grind

def branchesDisplay (k : Bool) : LocalCases.Branches (GalleryGoods) (Nat) where
   subject := fun x => if k then twoMuseums x else replacesLostArt x.facts
   overrideRule := fun x => !k && x.facts.purchase > balanceOfLoss x.facts
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.facts.purchase)
   exceptional := fun x => some (balanceOfLoss x.facts)

theorem decideDisplay (k : Bool) (x : GalleryGoods) :
   some (exhibitAllowance k x) = (branchesDisplay k).assigned x := by
   have v := (public_gallery_ceiling k x (exhibitAllowance k x)).mp rfl
   cases k <;> simp [LocalCases.Branches.assigned,branchesDisplay] <;> grind

def branchesDonation : LocalCases.Branches (InKindDonation) (Bool) where
   subject := fun x => x.sellerToCalifornia170b1A
   overrideRule := fun x => x.isMuseum && !(x.nonprofit && Products.qualifiesMuseum x.venue && x.giftUsedExclusivelyForMuseumDisplay)
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideDonation (x : InKindDonation) :
   some (eligibleDonation x) = (branchesDonation).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDonation,eligibleDonation,Shops.eligibleDonee] <;> grind

def branchesLoan : LocalCases.Branches (Shops.Lend) (Option (Nat × Nat)) where
   subject := fun x => eligibleCourse x && x.otherUseBesidesSaleRetentionDemoDisplay.all (·.valid)
   overrideRule := fun x => x.otherUseBesidesSaleRetentionDemoDisplay.isSome
   elsewhere := fun _ => none
   normal := fun _ => some (none)
   exceptional := fun x => some (firstTaxableDay x)

theorem decideLoan (x : Shops.Lend) :
   classroomUse x = (branchesLoan).assigned x := by
   cases h : x.otherUseBesidesSaleRetentionDemoDisplay <;> simp [LocalCases.Branches.assigned,branchesLoan,classroomUse,firstTaxableDay,h]

def branchesDeviate : LocalCases.Branches (Deviation) (Bool × Option (Nat × Nat)) where
   subject := fun x => x.writtenCertificationOfChapterExemption && x.useEvent.day.valid
   overrideRule := fun x => contradictsAssurance x
   elsewhere := fun _ => none
   normal := fun x => some ((x.goodFaithSeller,none))
   exceptional := fun x => some ((x.goodFaithSeller,some (x.useEvent.day.stamp,x.purchaseCost)))

theorem decideDeviate (x : Deviation) :
   purchaserInstead x = (branchesDeviate).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDeviate,purchaserInstead] <;> grind

def branchesDeclaration : LocalCases.Branches (Shops.FuelCertificate) (AssessedFuel) where
   subject := fun x => x.validRefundCertificate
   overrideRule := fun x => x.knowsIneligibleAtPurchase
   elsewhere := fun _ => none
   normal := fun x => some (⟨x.goodFaith,taxesForMissingRefund x,0,0,false⟩)
   exceptional := fun x => some (⟨x.goodFaith,taxesForMissingRefund x,x.taxOnExciseCents,Shops.extraCharge x,x.toEvadePaymentToSeller⟩)

theorem decideDeclaration (x : Shops.FuelCertificate) :
   certifiedFuel x = (branchesDeclaration).assigned x := by
   cases h : x.knowsIneligibleAtPurchase <;> simp [LocalCases.Branches.assigned,branchesDeclaration,certifiedFuel,reportFraud,Shops.extraCharge,h]

def branchesOrders (k : Increase) : LocalCases.Branches (ContractInvoice) (ContractRelief) where
   subject := fun x => increaseActive k x.facts && boundGoods k x && x.facts.enumeratedContractObligation && x.facts.contractDate < closingDate k
   overrideRule := fun x => canExit k x
   elsewhere := fun _ => some (.denied)
   normal := fun x => some (components k x)
   exceptional := fun _ => some (.denied)

theorem decideOrders (k : Increase) (x : ContractInvoice) :
   some (byContract k x) = (branchesOrders k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesOrders,byContract,obligation,Products.locked] <;> grind

def branchesAsset : LocalCases.Branches (Machinery) (RateLimit) where
   subject := fun x => x.day.valid && equipmentWindow x.day
   overrideRule := fun x => !allowedAsset x
   elsewhere := fun x => if x.day.valid then some (noReduction x) else none
   normal := fun x => some (rateOnPart x)
   exceptional := fun x => some (noReduction x)

theorem decideAsset (x : Machinery) :
   reliefLimit x = (branchesAsset).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAsset,reliefLimit] <;> grind
end TaxLaw.SaleExemptionsLaw
