import TaxLaw.IncomeFromStateContracts
import TaxLaw.PublisherStateAccounts
import TaxLaw.AwardsAndPassiveExits

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TermAndAcceleration where
  | tax24667 (x : ObligationYear)
  | tax24672 (x : TaxLaw.Accounts.Depart)
  | tax24673z2 (x : LongStateContract)
  | tax17564 (x : LongStateContract)
  | tax24674 (x : StateDiscountBook)
  | tax24676 (x : TaxLaw.EntityIncomeLaw.DeferredSubscription × Bool)
  | tax24676z5 (x : PeriodicalAccounts)
  | tax24677 (x : TaxLaw.Accounts.Litigation)
  | tax24678 (x : TaxLaw.Accounts.Litigation)
  | tax24690 (x : StateReserveFact)
  | tax24692 (x : StatePassiveAccount)
  | tax17561 (x : StatePassiveAccount)
  | tax24693 (x : StateReserveFact)
  deriving Repr, FromJson, ToJson

def stateIncomePeriodsPlan : TermAndAcceleration → Plan Effect
  | .tax24667 x => ⟨"24667",deferredSalesHere x⟩
  | .tax24672 x => ⟨"24672",leavingWithNote x⟩
  | .tax24673z2 x => ⟨"24673.2",longStateRows true x⟩
  | .tax17564 x => ⟨"17564",longStateRows false x⟩
  | .tax24674 x => ⟨"24674",stateDiscountRows x⟩
  | .tax24676 x => ⟨"24676",prepaidSubscriptions x⟩
  | .tax24676z5 x => ⟨"24676.5",publisherRows x⟩
  | .tax24677 x => ⟨"24677",awardAccountingRows true x⟩
  | .tax24678 x => ⟨"24678",awardAccountingRows false x⟩
  | .tax24690 x => ⟨"24690",stateReserveRows true x⟩
  | .tax24692 x => ⟨"24692",passiveAccountRows true x⟩
  | .tax17561 x => ⟨"17561",passiveAccountRows false x⟩
  | .tax24693 x => ⟨"24693",stateReserveRows false x⟩

abbrev stateIncomePeriodsRule := readPlan stateIncomePeriodsPlan
theorem stateIncomePeriods_cases (k : String) (q : TermAndAcceleration) (v : Judgments Effect) :
    resolve (stateIncomePeriodsRule k) q = some v ↔ permits (stateIncomePeriodsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
