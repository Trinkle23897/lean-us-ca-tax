import TaxLaw.SaleExemptionsQuestions
namespace TaxLaw.SaleExemptionsLaw
open Lean
def branchesAircraft (k : Bool) : LocalCases.Branches (CarrierTransaction) (Bool) where
   subject := fun x => airlineBooks x
   overrideRule := fun x => !(aircraftCharge k x && exemptFlying x)
   elsewhere := fun _ => none
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideAircraft (k : Bool) (x : CarrierTransaction) :
   carrierGrant k x = (branchesAircraft k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAircraft,carrierGrant] <;> grind

def branchesPublicSale : LocalCases.Branches (PublicSale) (GovernmentDecision) where
   subject := fun x => Shops.government x.purchaser || realtyRule x
   overrideRule := fun x => realtyRule x
   elsewhere := fun _ => some (.otherRules)
   normal := fun x => some (.excludeReceipts x.receiptsCents)
   exceptional := fun x => some (.contractorReceiptsIncluded x.receiptsCents)

theorem decidePublicSale (x : PublicSale) :
   some (publicTransaction x) = (branchesPublicSale).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPublicSale,publicTransaction] <;> grind

def branchesTruck (k : DeliveryLaw) : LocalCases.Branches (Shops.ExportTruck) (TruckExclusion) where
   subject := fun x => completeTruck x && currentForm k x
   overrideRule := fun x => !recorded k x
   elsewhere := fun _ => none
   normal := fun _ => some (if k == .plant then .partOne else .includingLocalAndDistrict)
   exceptional := fun _ => some (.denied)

theorem decideTruck (k : DeliveryLaw) (x : Shops.ExportTruck) :
   truckAtDelivery k x = (branchesTruck k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesTruck,truckAtDelivery] <;> grind

def branchesForm : LocalCases.Branches (String) (Bool) where
   subject := fun x => x == "6388" || x == "6388.5"
   overrideRule := fun _ => false
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideForm (x : String) :
   some (prescribedForm x) = (branchesForm).assigned x := by
   simp [LocalCases.Branches.assigned,branchesForm,prescribedForm] <;> grind

def branchesCarAward : LocalCases.Branches (CleanOrder) (Products.Effect) where
   subject := fun x => x.date.valid && awardPeriod x
   overrideRule := fun x => !documentedCar x
   elsewhere := fun x => if x.date.valid then some .noGrant else none
   normal := fun _ => some (.specifiedRate 39375)
   exceptional := fun _ => some (.noGrant)

theorem decideCarAward (x : CleanOrder) :
   cleanBuyer x = (branchesCarAward).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCarAward,cleanBuyer,Products.clean,Products.on,awardPeriod,documentedCar] <;> grind

def branchesFlight : LocalCases.Branches (AirDelivery) (CarrierDuties) where
   subject := fun x => validFlight x
   overrideRule := fun x => airClaim x && x.firstDiversionOrFailureToDocumentInternationalUse.isSome
   elsewhere := fun _ => none
   normal := fun x => some ({airlineAssessment x with eventOfDeemedRetailSale:=none, deemedGrossReceipts:=0})
   exceptional := fun x => some ({airlineAssessment x with eventOfDeemedRetailSale:=x.firstDiversionOrFailureToDocumentInternationalUse.map California.Date.stamp,deemedGrossReceipts:=x.priceCentsOfLot})

theorem decideFlight (x : AirDelivery) :
   flightResult x = (branchesFlight).assigned x := by
   cases a : airClaim x <;> cases d : x.firstDiversionOrFailureToDocumentInternationalUse <;>
   simp [LocalCases.Branches.assigned,branchesFlight,flightResult,airlineAssessment,flightLot,a,d]

def branchesEntries : LocalCases.Branches (Shops.TwoTrips) (Nat × Nat) where
   subject := fun x => personalImports x
   overrideRule := fun x => sharesAllowance x
   elsewhere := fun _ => none
   normal := fun x => some ((initialImport x.first,initialImport x.next))
   exceptional := fun x => some ((initialImport x.first,x.next.foreignRetailCents-(80000-x.first.foreignRetailCents)))

theorem decideEntries (x : Shops.TwoTrips) :
   tripBases x = (branchesEntries).assigned x := by
   cases a : x.first.handCarriedPersonally <;> cases b : x.next.handCarriedPersonally <;>
   cases w : Shops.within30 x.first x.next <;> simp [LocalCases.Branches.assigned,branchesEntries,tripBases,Shops.travelBase,initialImport,Shops.previous,California.Sales.qualifiedHandCarriedBase,sharesAllowance,w,a,b]
end TaxLaw.SaleExemptionsLaw
