import TaxLaw.ApportionmentBranches
namespace TaxLaw.CompanyGroupLaw
open Lean
def branchesStanding : LocalCases.Branches (Nat × Nat) (Nat × Option (Nat × Nat)) where
   subject := fun _ => true
   overrideRule := fun x => x.2==0
   elsewhere := fun _ => none
   normal := fun x => some ((x.1,some (19604,x.2)))
   exceptional := fun x => some ((x.1,none))

theorem decideStanding (x : Nat × Nat) :
   some (statusLetter x) = (branchesStanding).assigned x := by
   simp [LocalCases.Branches.assigned,branchesStanding,statusLetter];grind

def branchesEvidence : LocalCases.Branches (EvidenceOfDefault) (Bool × Bool) where
   subject := fun x => x.ftbCertificate
   overrideRule := fun x => x.statesNotificationOfReturnDuty && x.statesNoFiling
   elsewhere := fun _ => some ((false,false))
   normal := fun x => some ((x.statesNotificationOfDebt && x.statesNonpayment,false))
   exceptional := fun x => some ((x.statesNotificationOfDebt && x.statesNonpayment,true))

theorem decideEvidence (x : EvidenceOfDefault) :
   some (certifiedFacts x) = (branchesEvidence).assigned x := by
   cases h : x.ftbCertificate <;> simp [LocalCases.Branches.assigned,branchesEvidence,certifiedFacts,h];grind

def branchesProspects : LocalCases.Branches (Prospects) (Bool × Bool) where
   subject := fun _ => true
   overrideRule := fun x => x.afterRevivorUnderThisSection && x.determinedNotImproved
   elsewhere := fun _ => none
   normal := fun x => some ((x.determinedImprovesFullCollection,false))
   exceptional := fun x => some ((x.determinedImprovesFullCollection,true))

theorem decideProspects (x : Prospects) :
   some (revivalForCollection x) = (branchesProspects).assigned x := by
   simp [LocalCases.Branches.assigned,branchesProspects,revivalForCollection];grind

def branchesEntity : LocalCases.Branches (BusinessForm) (Bool × Bool × Bool) where
   subject := fun x => treatsLLC x || x.corporationTaxedUnderChapter
   overrideRule := fun x => !x.domestic && !x.actuallyRegisteredOrQualified
   elsewhere := fun _ => some ((false,false,false))
   normal := fun x => some ((true,treatsLLC x,true))
   exceptional := fun x => some ((true,treatsLLC x,false))

theorem decideEntity (x : BusinessForm) :
   some (classAndReach x) = (branchesEntity).assigned x := by
   have h := (actual_registration x _).mp rfl
   generalize classAndReach x=v at *
   rcases v with ⟨a,b,c⟩
   simp [LocalCases.Branches.assigned,branchesEntity,treatsLLC] at *;grind

def branchesRefund : LocalCases.Branches (NonDomestic.Fixture) (Option Nat) where
   subject := fun x => x.waterSupplierRebateForCostOfPurchaseOrInstallation
   overrideRule := fun x => !x.meetsA112_19_2 || x.milliGallonsPerFlush>1600
   elsewhere := fun _ => some (none)
   normal := fun x => some (some x.amount)
   exceptional := fun _ => some (none)

theorem decideRefund (x : NonDomestic.Fixture) :
   some (refundOfSupplierPrice x) = (branchesRefund).assigned x := by
   have h := (water_closet_limit x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesRefund];grind

def branchesCompensation : LocalCases.Branches (CompensationPart) (Option String) where
   subject := fun x => !x.displacedBySpecificRule && x.partOfSubchapterD>0 && x.partOfSubchapterD≤3
   overrideRule := fun x => x.partOfSubchapterD==2
   elsewhere := fun _ => some (none)
   normal := fun x => some (some x.versionForFederalTaxableYear)
   exceptional := fun x => some (some x.versionSpecifiedBy23051_5)

theorem decideCompensation (x : CompensationPart) :
   some (compensationVersion x) = (branchesCompensation).assigned x := by
   have h := (employer_rolling_conformity x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesCompensation] at *;grind

def branchesEsop : LocalCases.Branches (EmployeeStock) (Bool × Nat × Nat) where
   subject := fun x => !(x.cCorporation && x.sCorporation)
   overrideRule := fun x => x.sCorporation && 1998≤x.year
   elsewhere := fun _ => none
   normal := fun x => some ((decide (1995≤x.year),x.otherwiseEligible404a9,
           if 1995≤x.year ∧ (x.cCorporation ∨ x.sCorporation) then x.otherwiseEligible404k1 else 0))
   exceptional := fun _ => some ((true,0,0))

theorem decideEsop (x : EmployeeStock) :
   stateEmployeeStock x = (branchesEsop).assigned x := by
   apply optionCases
   rintro ⟨b,m,n⟩
   rw [year_and_corporate_class]
   simp [LocalCases.Branches.assigned,branchesEsop];grind

def branchesFund : LocalCases.Branches (RetirementLaw.FundingClause) (Bool) where
   subject := fun x => x.federalSection==413
   overrideRule := fun x => (x.subsection=="b" && x.paragraph==6) || (x.subsection=="c" && x.paragraph==5)
   elsewhere := fun _ => some (false)
   normal := fun _ => some (false)
   exceptional := fun _ => some (true)

theorem decideFund (x : RetirementLaw.FundingClause) :
   some (RetirementLaw.disregard x) = (branchesFund).assigned x := by
   have h := (exempt_employer_funding x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesFund];grind
end TaxLaw.CompanyGroupLaw
