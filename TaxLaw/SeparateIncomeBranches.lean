import TaxLaw.RecognitionBranches
namespace TaxLaw.EntityIncomeLaw
open Lean
def amountWithAllowance (ca : Bool) (x : StatementOfTrades) (deduction : Nat) : Option UnrelatedAmounts := do
    let trades ← x.accounts.mapM (accountFor ca)
    let receipts := (amountsFor trades).gross
    if consistentUnits x receipts then
       some ⟨trades,receipts,TaxExempt.ring trades,deduction,TaxExempt.ring trades-deduction⟩
    else none

def fundAt (bp : Nat) (q : FundGross) : ReplacementTax :=
   ⟨modifiedGross q,bp,true,DRD.ratio bp 10000 (modifiedGross q)⟩

def branchesSilos (k : Bool) : LocalCases.Branches (StatementOfTrades) (UnrelatedAmounts) where
   subject := fun x => x.ordinaryDomesticNoCapitalOrCarryovers
   overrideRule := fun x => x.dioceseProvinceConventionOrAssociation
   elsewhere := fun _ => none
   normal := fun x => amountWithAllowance k x 1000
   exceptional := fun x => amountWithAllowance k x (1000+(x.units.map parishDeduction).sum)

theorem decideSilos (k : Bool) (x : StatementOfTrades) :
   groupedTaxable k x = (branchesSilos k).assigned x := by
   cases d : x.ordinaryDomesticNoCapitalOrCarryovers <;>
     cases c : x.dioceseProvinceConventionOrAssociation <;>
     cases a : x.accounts.mapM (accountFor k) <;>
     simp [LocalCases.Branches.assigned,branchesSilos,groupedTaxable,amountWithAllowance,consistentUnits,totalFrom,specificDeduction,d,c,a]

def branchesBooks : LocalCases.Branches (KeepingBooks) (BookTreatment) where
   subject := fun x => x.books.previous.isNone || !x.books.clearlyReflects
   overrideRule := fun x => !x.authorityFindsSoughtMethodClearlyReflectsIncome
   elsewhere := fun x => some (⟨false,x.otherMethodRestrictionsAllowIt && (Accounts.regularAdvice x.books).2.1,!x.books.requestFiled && !x.books.previousConsentToChange,x.numberOfSeparateTrades>1⟩)
   normal := fun x => some (⟨true,x.otherMethodRestrictionsAllowIt && eligibleBooks x.books,!x.books.requestFiled && !x.books.previousConsentToChange,x.numberOfSeparateTrades>1⟩)
   exceptional := fun x => some (⟨true,false,!x.books.requestFiled && !x.books.previousConsentToChange,x.numberOfSeparateTrades>1⟩)

theorem decideBooks (x : KeepingBooks) :
   some (businessMethod x) = (branchesBooks).assigned x := by
   cases h : x.books.previous.isNone || !x.books.clearlyReflects <;>
     cases y : x.authorityFindsSoughtMethodClearlyReflectsIncome <;>
     simp [LocalCases.Branches.assigned,branchesBooks,businessMethod,Accounts.regularAdvice,h,y,eligibleBooks] <;> rfl

def branchesShortAllocation : LocalCases.Branches (ShortIncome) (ShortAllocation) where
   subject := fun x => spreadAllowed x
   overrideRule := fun x => saleRelevant x
   elsewhere := fun x => some (⟨x.forced1986CorporateChange,false,if x.shortYearEndsThisYear && x.includesSeveralBusinessYears && (x.forced1986CorporateChange || x.forced17551_5Change) then 4*x.excessIncomeOfThisInterest else 0,0⟩)
   normal := fun x => some (⟨x.forced1986CorporateChange,true,Accounts.transitionSpread x.fiscalYearsSinceFirstStartingAfter1986 true (3==x.fiscalYearsSinceFirstStartingAfter1986) (x.fiscalYearsSinceFirstStartingAfter1986≤3) x.excessIncomeOfThisInterest,0⟩)
   exceptional := fun x => some (⟨x.forced1986CorporateChange,true,Accounts.transitionSpread x.fiscalYearsSinceFirstStartingAfter1986 true (x.soldInYear.getD 3==x.fiscalYearsSinceFirstStartingAfter1986) (x.fiscalYearsSinceFirstStartingAfter1986≤x.soldInYear.getD 3) x.excessIncomeOfThisInterest,if x.fiscalYearsSinceFirstStartingAfter1986==0 then x.excessIncomeOfThisInterest else 0⟩)

theorem decideShortAllocation (x : ShortIncome) :
   some (shortPeriod x) = (branchesShortAllocation).assigned x := by
   cases h : spreadAllowed x <;> cases g : saleRelevant x <;> simp [LocalCases.Branches.assigned,branchesShortAllocation,shortPeriod,h,g]

def branchesPlantTax (k : Bool) : LocalCases.Branches (FundGross) (ReplacementTax) where
   subject := fun x => fundTaxable x
   overrideRule := fun _ => k
   elsewhere := fun _ => none
   normal := fun x => some (fundAt 2000 x)
   exceptional := fun x => some (fundAt 884 x)

theorem decidePlantTax (k : Bool) (x : FundGross) :
   fundCharge true k x = (branchesPlantTax k).assigned x := by
   cases k <;> simp [LocalCases.Branches.assigned,branchesPlantTax,fundCharge,replacementTax,targetedRate,SmallFirm.cRate,fundAt]

def branchesCourtTax (k : Bool) : LocalCases.Branches (FundGross) (ReplacementTax) where
   subject := fun x => fundTaxable x
   overrideRule := fun _ => k
   elsewhere := fun _ => none
   normal := fun x => some (fundAt 3700 x)
   exceptional := fun x => some (fundAt 884 x)

theorem decideCourtTax (k : Bool) (x : FundGross) :
   fundCharge false k x = (branchesCourtTax k).assigned x := by
   cases k <;> simp [LocalCases.Branches.assigned,branchesCourtTax,fundCharge,replacementTax,targetedRate,SmallFirm.cRate,fundAt]
end TaxLaw.EntityIncomeLaw
