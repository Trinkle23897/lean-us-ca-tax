import TaxLaw.CompensationFromCompany
import TaxLaw.CompanyAccountingYear
import TaxLaw.RegulatedIncomeAdjustments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateAccountChange where
  | tax24601 (x : TaxLaw.CompanyGroupLaw.CompensationPart)
  | tax17502 (x : StateOptionTranche)
  | tax24602 (x : StateOptionTranche)
  | tax24611 (x : TaxLaw.CompanyGroupLaw.EmployeeStock)
  | tax24631 (x : CompanyAccountingTerm)
  | tax24633z5 (x : OldServiceYear)
  | tax24634 (x : TaxLaw.AccountingYear.ShortFacts)
  | tax24636 (x : ChapterTwoTaxChange)
  | tax24651 (x : TaxLaw.EntityIncomeLaw.KeepingBooks)
  | tax24652 (x : BusinessMethodYear)
  | tax24652z5 (x : TaxLaw.Accounts.Suspense × Bool)
  | tax24652z6 (x : BusinessMethodYear)
  | tax24654 (x : BusinessMethodYear)
  | tax24661z3 (x : TaxLaw.Accounts.Flex)
  | tax17552z3y20023422 (x : TaxLaw.Accounts.Flex)
  | tax17552z3y20023522 (x : TaxLaw.Accounts.Flex)
  | tax24685 (x : TaxLaw.EntityIncomeLaw.HistoricalAdjustment)
  | tax24685z5 (x : TaxLaw.AnnualTaxLaw.PayYear)
  | tax17563z5y20023424 (x : TaxLaw.AnnualTaxLaw.PayYear)
  | tax17563z5y20023524 (x : TaxLaw.AnnualTaxLaw.PayYear)
  | tax24710 (x : StateMarkingYear)
  | tax17570 (x : StateMarkingYear)
  | tax24721 (x : TaxLaw.Accounts.Correction)
  deriving Repr, FromJson, ToJson

def deferredStateMethodsPlan : StateAccountChange → Plan Effect
  | .tax24601 x => ⟨"24601",compensationRows x⟩
  | .tax17502 x => ⟨"17502",companyOptionRows false x⟩
  | .tax24602 x => ⟨"24602",companyOptionRows true x⟩
  | .tax24611 x => ⟨"24611",companyESOPRows x⟩
  | .tax24631 x => ⟨"24631",accountingTermRows x⟩
  | .tax24633z5 x => ⟨"24633.5",servicePeriodRows x⟩
  | .tax24634 x => ⟨"24634",chapterTwoPeriod x⟩
  | .tax24636 x => ⟨"24636",chapterTwoRelief x⟩
  | .tax24651 x => ⟨"24651",methodChoiceRows x⟩
  | .tax24652 x => ⟨"24652",accrualHere x⟩
  | .tax24652z5 x => ⟨"24652.5",earlierFarmAccount x⟩
  | .tax24652z6 x => ⟨"24652.6",reservedFarmBalances x⟩
  | .tax24654 x => ⟨"24654",cashHere x⟩
  | .tax24661z3 x => ⟨"24661.3",productionFlexRows true x⟩
  | .tax17552z3y20023422 x => ⟨"17552.3@RTC17552.3.20023422",productionFlexRows false x⟩
  | .tax17552z3y20023522 x => ⟨"17552.3@RTC17552.3.20023522",productionFlexRows false x⟩
  | .tax24685 x => ⟨"24685",oldBasisMethodRows x⟩
  | .tax24685z5 x => ⟨"24685.5",stateCompensationTiming x⟩
  | .tax17563z5y20023424 x => ⟨"17563.5@RTC17563.5.20023424",stateCompensationTiming x⟩
  | .tax17563z5y20023524 x => ⟨"17563.5@RTC17563.5.20023524",stateCompensationTiming x⟩
  | .tax24710 x => ⟨"24710",sMarketTransition true x⟩
  | .tax17570 x => ⟨"17570",sMarketTransition false x⟩
  | .tax24721 x => ⟨"24721",methodCatchupRows x⟩

abbrev deferredStateMethodsRule := readPlan deferredStateMethodsPlan
theorem deferredStateMethods_cases (k : String) (q : StateAccountChange) (v : Judgments Effect) :
    resolve (deferredStateMethodsRule k) q = some v ↔ permits (deferredStateMethodsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
