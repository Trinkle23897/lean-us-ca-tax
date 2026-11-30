import TaxLaw.CommerceActBranches
namespace TaxLaw.RetailTransactionsLaw
open Lean
def branchesResaleBurden (k : Bool) : LocalCases.Branches (SaleEvidence) (ProofResult) where
   subject := fun x => subjectPresumption k x
   overrideRule := fun x => !Conditional.burden x.evidence
   elsewhere := fun _ => some (.beyondPresumption)
   normal := fun x => some (if Conditional.relieved x.evidence then .sellerProvedOtherwise else .burdenNotMet)
   exceptional := fun _ => some (.certificateRelief)

theorem decideResaleBurden (k : Bool) (x : SaleEvidence) :
   some (exposureByProof k x) = (branchesResaleBurden k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesResaleBurden,exposureByProof] <;> grind

def branchesDocument : LocalCases.Branches (Conditional.ProofOfResale) (CertificateTest) where
   subject := fun x => Conditional.timely x && !x.revokedInWritingBeforeSale
   overrideRule := fun x => !Conditional.licensed x.permit
   elsewhere := fun x => some (⟨LocalReading.necessary false (Conditional.paper x),Conditional.licensed x.permit && LocalReading.necessary true (Conditional.paper x),false,false⟩)
   normal := fun x => some (⟨LocalReading.necessary false (Conditional.paper x),Conditional.licensed x.permit && LocalReading.necessary true (Conditional.paper x),Conditional.ordinaryPaper x,false⟩)
   exceptional := fun x => some (⟨LocalReading.necessary false (Conditional.paper x),false,false,Conditional.explained x⟩)

theorem decideDocument (x : Conditional.ProofOfResale) :
   some (testDocument x) = (branchesDocument).assigned x := by
   have v := (requirements_and_explanation x (testDocument x)).mp rfl
   simp [LocalCases.Branches.assigned,branchesDocument,testDocument,Conditional.ordinaryPaper,Conditional.explained] at *
   grind

def branchesLessor : LocalCases.Branches (SpecialLessor) (Bool × Bool) where
   subject := fun x => x.leases6023Equipment && x.reportingFairRentalValueOnly
   overrideRule := fun x => x.exemptUnder6352 || x.ordinarilyMayIssue
   elsewhere := fun x => some ((false,x.pendingMergerOrAcquisitionWhenSectionTookEffect))
   normal := fun x => some ((true,x.pendingMergerOrAcquisitionWhenSectionTookEffect))
   exceptional := fun x => some ((false,x.pendingMergerOrAcquisitionWhenSectionTookEffect))

theorem decideLessor (x : SpecialLessor) :
   some (limitedUse x) = (branchesLessor).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLessor,limitedUse] <;> grind

def branchesAuction : LocalCases.Branches (SalesAct.Auction) (ProofResult) where
   subject := fun x => specialAuction x
   overrideRule := fun x => SalesAct.accepts x
   elsewhere := fun _ => some (.beyondPresumption)
   normal := fun x => some (if x.alternativeRebuttalUnderBoardRules then .sellerProvedOtherwise else .burdenNotMet)
   exceptional := fun _ => some (.certificateRelief)

theorem decideAuction (x : SalesAct.Auction) :
   some (auctionDecision x) = (branchesAuction).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAuction,auctionDecision] <;> grind

def branchesFalseResale : LocalCases.Branches (SalesAct.FalseResale) (Nat × Nat × Bool) where
   subject := fun x => x.knowinglyGaveCertificateForNonResale
   overrideRule := fun x => x.exception6012_8or9
   elsewhere := fun _ => some ((0,0,false))
   normal := fun x => some (SalesAct.misuse x)
   exceptional := fun _ => some ((0,0,false))

theorem decideFalseResale (x : SalesAct.FalseResale) :
   some (falseDocument x) = (branchesFalseResale).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFalseResale,falseDocument] <;> grind

def branchesFirstUse (k : Bool) : LocalCases.Branches (SalesAct.UseCase) (Accrual) where
   subject := fun x => x.firstUseOrStorage.valid
   overrideRule := fun x => !acquiredForResale k x || !usedInstead x.use
   elsewhere := fun _ => none
   normal := fun x => some (whenUsed x)
   exceptional := fun _ => some (⟨none,0,false,false⟩)

theorem decideFirstUse (k : Bool) (x : SalesAct.UseCase) :
   initialMeasure k x = (branchesFirstUse k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFirstUse,initialMeasure] <;> grind

def branchesStock : LocalCases.Branches (Movement) (SalesAct.Inventory × SalesAct.Inventory) where
   subject := fun x => enoughForDraw x
   overrideRule := fun x => !x.sale
   elsewhere := fun _ => none
   normal := fun x => some (depleted x.stock ⟨min x.quantity x.stock.resale,x.quantity-x.stock.resale⟩)
   exceptional := fun x => some (depleted x.stock ⟨x.quantity-x.stock.other,min x.quantity x.stock.other⟩)

theorem decideStock (x : Movement) :
   moveStock x = (branchesStock).assigned x := by
   cases s : x.sale <;> simp [LocalCases.Branches.assigned,branchesStock,moveStock,enoughForDraw,depleted,SalesAct.step,SalesAct.draw,s] <;> grind

def branchesFuelExcise : LocalCases.Branches (JointCondition.ManufacturerTax) (JointCondition.CertificateResult) where
   subject := fun x => requestValid x
   overrideRule := fun x => JointCondition.disqualifiedUse x
   elsewhere := fun _ => none
   normal := fun x => some (certificateAmount x none)
   exceptional := fun x => (JointCondition.exciseTakenBack x).toOption.map (fun a => certificateAmount x (some a))

theorem decideFuelExcise (x : JointCondition.ManufacturerTax) :
   taxOnFuelChange x = (branchesFuelExcise).assigned x := by
   apply Option.ext
   intro v
   rw [period_of_fuel_use]
   cases recapture : JointCondition.exciseTakenBack x <;>
    simp [LocalCases.Branches.assigned,branchesFuelExcise,recapture,Except.toOption] <;> grind

def branchesBrought : LocalCases.Branches (Bool) (Option Nat) where
   subject := fun x => x
   overrideRule := fun _ => false
   elsewhere := fun _ => some (none)
   normal := fun _ => some (some 19350701)
   exceptional := fun _ => none

theorem decideBrought (x : Bool) :
   some (carriedIn x) = (branchesBrought).assigned x := by
   simp [LocalCases.Branches.assigned,branchesBrought,carriedIn] <;> grind

def branchesOrders : LocalCases.Branches (SalesAct.Import) (Option SalesAct.Presumption) where
   subject := fun x => SalesAct.armedExclusion x
   overrideRule := fun x => x.independentCAIntentAtPurchase
   elsewhere := fun _ => some (none)
   normal := fun _ => some (some .militaryWithoutOwnIntent)
   exceptional := fun _ => some (some .militaryOwnIntent)

theorem decideOrders (x : SalesAct.Import) :
   some (servicePurchase x) = (branchesOrders).assigned x := by
   simp [LocalCases.Branches.assigned,branchesOrders,servicePurchase,militaryResult] <;> grind
end TaxLaw.RetailTransactionsLaw
