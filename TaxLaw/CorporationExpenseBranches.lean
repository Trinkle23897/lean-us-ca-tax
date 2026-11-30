import TaxLaw.CompaniesFromStatutes
namespace TaxLaw.CompanyGroupLaw
open Lean
/-- Section-level computations on time-appropriate facts already
    classified under the named provisions and regulations. The
    amounts in the deduction ledger are disjoint. -/
def matchingAmendment : Change → String
    | .interest1993 => "PL103-66/13228/163"
    | .employeeBenefits2017 => "PL115-97/13304/274"
    | .buyback => "4501"
    | .drugAssessment => "5000D"

instance (x : OrganizingYear) : Decidable (applicableTerm true x) := by
   unfold applicableTerm eligibleFormation
   infer_instance

def branchesCarrying : LocalCases.Branches (AssetCharge) (Nat) where
   subject := fun x => x.propertyTaxOrCarryingChargePaidOrAccrued && x.chargeableUnderControllingRegulation
   overrideRule := fun x => !x.electsUnderRegulation
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.amount)
   exceptional := fun _ => some (0)

theorem decideCarrying (x : AssetCharge) :
   some (electedToCapital x) = (branchesCarrying).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCarrying,electedToCapital];grind

def branchesLand : LocalCases.Branches (Overhead.Site) (Option (Nat × Nat)) where
   subject := fun x => x.previouslyExpensedUnderExpressStatutoryException==0
   overrideRule := fun x => !x.ownerOrLesseeOfStructureDemolished
   elsewhere := fun _ => none
   normal := fun x => some (some (x.demolitionCosts+x.netLoss,x.landBasis+(x.demolitionCosts+x.netLoss)))
   exceptional := fun _ => some (none)

theorem decideLand (x : Overhead.Site) :
   treatedSite x = (branchesLand).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLand,treatedSite,Overhead.newSite,Overhead.siteCosts];grind

def branchesExchange317 : LocalCases.Branches (Exchange) (Bool × Bool) where
   subject := fun _ => true
   overrideRule := fun x => x.payment==.distributingCompanyStock || x.payment==.rightsToSuchStock
   elsewhere := fun _ => none
   normal := fun x => some ((true,x.acquiresOwnSharesFromShareholder))
   exceptional := fun _ => some ((false,false))

theorem decideExchange317 (x : Exchange) :
   some (propertyOrRedemption x) = (branchesExchange317).assigned x := by
   cases h : x.payment <;> simp [LocalCases.Branches.assigned,branchesExchange317,propertyOrRedemption,h,Payout.meaning]

def branchesModification (k : Change) : LocalCases.Branches (Nat × String) (Bool) where
   subject := fun x => x.2==matchingAmendment k
   overrideRule := fun x => k==.interest1993 && x.1<1996
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideModification (k : Change) (x : Nat × String) :
   some (stateModification k x) = (branchesModification k).assigned x := by
   cases k <;> simp [LocalCases.Branches.assigned,branchesModification,stateModification,matchingAmendment] <;> grind

def branchesInstrument : LocalCases.Branches (MarketBond) (Bool) where
   subject := fun x => x.evidenceOfDebt
   overrideRule := fun x => x.stockInTrade || x.includibleInInventory || x.heldPrimarilyForCustomers
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideInstrument (x : MarketBond) :
   some (investmentDebt x) = (branchesInstrument).assigned x := by
   simp [LocalCases.Branches.assigned,branchesInstrument,investmentDebt];grind

def branchesPortfolio : LocalCases.Branches (Bool × DebtCost.Election) (Bool) where
   subject := fun x => x.1 && x.2.taxableHeldAtStartOrSubsequentlyAcquired && x.2.thisYear≥x.2.electedYear
   overrideRule := fun x => x.2.revocationWithConsentYear.any (fun n => n≤x.2.thisYear)
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decidePortfolio (x : Bool × DebtCost.Election) :
   some (bondElection x) = (branchesPortfolio).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPortfolio,bondElection,DebtCost.allLater];grind

def branchesOutlay : LocalCases.Branches (Overhead.CapitalOutlay) (Nat) where
   subject := fun x => x.newBuildingOrPermanentImprovement || x.restoringExhaustionAlreadyRecovered
   overrideRule := fun x => !x.restoringExhaustionAlreadyRecovered && exceptionsCA.contains x.separatelyAuthorized
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.amount)
   exceptional := fun _ => some (0)

theorem decideOutlay (x : Overhead.CapitalOutlay) :
   some (newConstructionBar x) = (branchesOutlay).assigned x := by
   have ans := (independent_restoration_bar x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesOutlay];grind

def branchesFormation : LocalCases.Branches (Improvement.Form) (Bool) where
   subject := fun x => x.incidentToCreation && x.chargeableToCapital && x.amortizableIfLimitedLife
   overrideRule := fun x => x.syndicationOrSaleOfShares
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideFormation (x : Improvement.Form) :
   some (Improvement.creation x) = (branchesFormation).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFormation,Improvement.creation];grind

def branchesOrgElection : LocalCases.Branches (OrganizingYear) (Bool) where
   subject := fun x => x.electedTaxYearBegan.year>1960 && x.paidOrIncurred.stamp≥19610623
   overrideRule := fun x => !x.expenditure.timelyElected || !x.underRegulationByReturnDeadlineWithExtensions || !x.periodAdheredToSinceElection
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideOrgElection (x : OrganizingYear) :
   some (electsCost true x) = (branchesOrgElection).assigned x := by
   simp [LocalCases.Branches.assigned,branchesOrgElection,electsCost];grind

def branchesYearExpense : LocalCases.Branches (OrganizingYear) (Option ExpenseYear) where
   subject := fun x => permittedStart true x
   overrideRule := fun x => !decide (applicableTerm true x)
   elsewhere := fun _ => none
   normal := fun x => some (some (poolForPeriod (organizationPool x)))
   exceptional := fun _ => some (none)

theorem decideYearExpense (x : OrganizingYear) :
   createdEntity true x = (branchesYearExpense).assigned x := by
   by_cases h : permittedStart true x
   · by_cases t : applicableTerm true x <;> simp [LocalCases.Branches.assigned,branchesYearExpense,h,t,elected_amortization]
   · simp [LocalCases.Branches.assigned,branchesYearExpense,h,createdEntity]

def branchesLedger : LocalCases.Branches (Int × List ExpenseAmount) (Int) where
   subject := fun x => !x.2.isEmpty
   overrideRule := fun x => increaseInDeductions x.2==0
   elsewhere := fun x => some (x.1)
   normal := fun x => some (x.1-increaseInDeductions x.2)
   exceptional := fun x => some (x.1)

theorem decideLedger (x : Int × List ExpenseAmount) :
   some (netCompany x) = (branchesLedger).assigned x := by
   have e := (net_after_both_articles x _).mp rfl
   cases h : x.2
   · simp [LocalCases.Branches.assigned,branchesLedger,h,netCompany]
   · simp [LocalCases.Branches.assigned,branchesLedger,h] at *;grind
end TaxLaw.CompanyGroupLaw
