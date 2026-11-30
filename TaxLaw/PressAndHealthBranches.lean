import TaxLaw.SaleExemptionsQuestions
namespace TaxLaw.SaleExemptionsLaw
open Lean
def branchesPress (k : Bool) : LocalCases.Branches (Products.Paper) (Bool) where
   subject := fun x => issueSubject x
   overrideRule := fun x => !(if k then byAssociation x else byCirculation x)
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decidePress (k : Bool) (x : Products.Paper) :
   some (issueSubjectTo k x) = (branchesPress k).assigned x := by
   have same := (distributed_edition k x (issueSubjectTo k x)).mp rfl
   simp [LocalCases.Branches.assigned,branchesPress];grind

def branchesStudio : LocalCases.Branches (MasterSound) (Nat) where
   subject := fun x => x.recordingIndustrySoundMaster && x.otherwiseTaxableTangibleCents+x.artisticCopyrightAndIntangibleServicesCents ≤ x.grossCents
   overrideRule := fun x => x.customerProducesMaster && x.paidToRecordingStudio
   elsewhere := fun _ => none
   normal := fun x => some (x.grossCents)
   exceptional := fun x => some (x.grossCents-x.otherwiseTaxableTangibleCents)

theorem decideStudio (x : MasterSound) :
   masterGrant x = (branchesStudio).assigned x := by
   simp [LocalCases.Branches.assigned,branchesStudio,masterGrant] <;> grind

def branchesExported : LocalCases.Branches (ExportedRight) (ExportResult) where
   subject := fun x => applicableExport x
   overrideRule := fun x => x.item.access.carriedOnPhysicalStorage
   elsewhere := fun _ => none
   normal := fun x => some (electronicExport x)
   exceptional := fun _ => some (.storageMediumExcluded)

theorem decideExported (x : ExportedRight) :
   digitalExport x = (branchesExported).assigned x := by
   simp [LocalCases.Branches.assigned,branchesExported,digitalExport] <;> grind

def branchesAdapted : LocalCases.Branches (AdaptedCar) (Nat) where
   subject := fun x => x.sold.valid && x.adaptation.attributableCents ≤ x.totalCents
   overrideRule := fun x => !benefitAvailable x
   elsewhere := fun _ => none
   normal := fun x => some (if x.adaptation.partsUsedDirectly then x.totalCents else if x.adaptation.completeVehicleSoldToEligibleForPlacard then x.adaptation.attributableCents else 0)
   exceptional := fun _ => some (0)

theorem decideAdapted (x : AdaptedCar) :
   modificationBase x = (branchesAdapted).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAdapted,benefitAvailable,modificationBase,Products.modified] <;> grind

def branchesGift : LocalCases.Branches (MilitaryGift) (SupplyLiability) where
   subject := fun x => approvedSupply x && Products.constructionExempt x.purchaseFacts
   overrideRule := fun x => (certificateMisuse x).isSome
   elsewhere := fun x => if approvedSupply x then some .notExempt else none
   normal := fun _ => some (.exemptWhenBought)
   exceptional := fun x => certificateMisuse x

theorem decideGift (x : MilitaryGift) :
   suppliesForGift x = (branchesGift).assigned x := by
   cases h : certificateMisuse x <;> simp [LocalCases.Branches.assigned,branchesGift,suppliesForGift,h] <;> grind

def branchesKit : LocalCases.Branches (PumpOrder) (Bool) where
   subject := fun x => x.bought.valid && consistentPrice x.goods
   overrideRule := fun x => !pumpPeriod x || nursingLimit x.goods
   elsewhere := fun _ => none
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideKit (x : PumpOrder) :
   lactationAward x = (branchesKit).assigned x := by
   have yes := kit_and_supplies x true
   have no := kit_and_supplies x false
   cases h : lactationAward x with
   | none => simp [LocalCases.Branches.assigned,branchesKit];grind
   | some b => cases b <;> simp [LocalCases.Branches.assigned,branchesKit] <;> grind

def branchesPatient : LocalCases.Branches (PatientDonation) (DonationStatus) where
   subject := fun x => patientProgram x
   overrideRule := fun x => x.subsequentNonqualifyingUseByLicensee
   elsewhere := fun _ => none
   normal := fun x => some ({patientStatus x with liableForSimilarGoodsBasisAndSubjectToSuspension := none})
   exceptional := fun x => some ({patientStatus x with liableForSimilarGoodsBasisAndSubjectToSuspension := some x.ownPurchaseCostOfSimilarProduct})

theorem decidePatient (x : PatientDonation) :
   donatedMedicine x = (branchesPatient).assigned x := by
   cases d : x.subsequentNonqualifyingUseByLicensee <;> simp [LocalCases.Branches.assigned,branchesPatient,donatedMedicine,patientStatus,d]
end TaxLaw.SaleExemptionsLaw
