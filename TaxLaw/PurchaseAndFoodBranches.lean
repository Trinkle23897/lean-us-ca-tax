import TaxLaw.SaleExemptionsQuestions
namespace TaxLaw.SaleExemptionsLaw
open Lean
def branchesRemainder : LocalCases.Branches (Basis) (Nat) where
   subject := fun x => x.exemptReceiptsCents ≤ x.grossReceiptsCents
   overrideRule := fun x => x.exemptReceiptsCents == x.grossReceiptsCents
   elsewhere := fun _ => none
   normal := fun x => some (x.grossReceiptsCents - x.exemptReceiptsCents)
   exceptional := fun _ => some (0)

theorem decideRemainder (x : Basis) :
   salesRemainder x = (branchesRemainder).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRemainder,salesRemainder] <;> grind

def branchesCounter : LocalCases.Branches (Dine.Counter) (Dine.Claim) where
   subject := fun x => x.date.valid2025 && Dine.actualSize x.sale.serving
   overrideRule := fun x => Dine.exception x
   elsewhere := fun _ => none
   normal := fun x => some (Dine.claim x)
   exceptional := fun x => some (Dine.special x)

theorem decideCounter (x : Dine.Counter) :
   readCounter x = (branchesCounter).assigned x := by
   have dvd := Dine.loss_of_exemption x
   simp [LocalCases.Branches.assigned,branchesCounter,readCounter] <;> grind

def branchesMachine : LocalCases.Branches (Products.Batch) (Products.Vendor) where
   subject := fun x => x.date.year ≥ 1988 && homogeneous x
   overrideRule := fun x => consumerRole x || studentExempt x
   elsewhere := fun _ => none
   normal := fun x => some (.retailer (basicPercent x))
   exceptional := fun x => some (if consumerRole x then .consumer else .exempt)

theorem decideMachine (x : Products.Batch) :
   fractionDue x = (branchesMachine).assigned x := by
   unfold fractionDue
   have vend : Products.vendingRule x = if consumerRole x then .consumer
              else if studentExempt x then .exempt else .retailer (basicPercent x) := by
     cases h : x.item <;> simp [consumerRole,studentExempt,basicPercent,Products.vendingRule,h]
   simp [LocalCases.Branches.assigned,branchesMachine,vend];grind

def branchesVendStatus (k : Bool) : LocalCases.Branches (Products.Batch) (Bool) where
   subject := fun x => homogeneous x
   overrideRule := fun x => if k then x.libraryOrContractCopiesByCoinAtLibrary else x.item == .coldFood && x.coinUnsortedRandomEqualNoChoice && x.unitCents ≤ 25
   elsewhere := fun _ => none
   normal := fun x => some (x.unitCents ≤ 15 && (if k then x.nonprofitCharityOrEducation else x.item != .other))
   exceptional := fun _ => some (true)

theorem decideVendStatus (k : Bool) (x : Products.Batch) :
   consumerAtMachine k x = (branchesVendStatus k).assigned x := by
   cases k <;> simp [LocalCases.Branches.assigned,branchesVendStatus,consumerAtMachine,lowPrice,Products.isConsumer,Products.libraryOrCharity] <;> grind

def branchesHygiene (k : Bool) : LocalCases.Branches (PersonalItem) (Bool) where
   subject := fun x => x.date.valid && k == diaper x.article
   overrideRule := fun x => x.date.stamp < 20200101
   elsewhere := fun _ => none
   normal := fun x => some (Retail.hygieneExempt 20200101 x.article)
   exceptional := fun _ => some (false)

theorem decideHygiene (k : Bool) (x : PersonalItem) :
   hygieneRule k x = (branchesHygiene k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesHygiene,hygieneRule,Retail.hygieneExempt] <;> grind

def branchesNutrition : LocalCases.Branches (Basket) (Allocation) where
   subject := fun x => completeBasket x
   overrideRule := fun x => federalChange x
   elsewhere := fun _ => none
   normal := fun x => some (firstDollar x)
   exceptional := fun _ => none

theorem decideNutrition (x : Basket) :
   foodStamps x = (branchesNutrition).assigned x := by
   simp [LocalCases.Branches.assigned,branchesNutrition,foodStamps] <;> grind

def branchesBasket : LocalCases.Branches (Exchange) (MetalBase) where
   subject := fun x => x.sellerOrIntermediaryRegisteredOrRegistrationNotRequired
   overrideRule := fun x => worth (eligibleLots x) < 200000
   elsewhere := fun x => some (⟨priceOf x.lotsInOneTransaction,worth (eligibleLots x),0,priceOf x.lotsInOneTransaction⟩)
   normal := fun x => some (⟨priceOf x.lotsInOneTransaction,worth (eligibleLots x),priceOf (eligibleLots x),priceOf x.lotsInOneTransaction-priceOf (eligibleLots x)⟩)
   exceptional := fun x => some (⟨priceOf x.lotsInOneTransaction,worth (eligibleLots x),0,priceOf x.lotsInOneTransaction⟩)

theorem decideBasket (x : Exchange) :
   some (metalBase x) = (branchesBasket).assigned x := by
   simp [LocalCases.Branches.assigned,branchesBasket,metalBase,qualifiesInBulk,Products.sector,Products.on] <;> grind
end TaxLaw.SaleExemptionsLaw
