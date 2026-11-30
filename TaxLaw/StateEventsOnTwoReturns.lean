import TaxLaw.ChangingCompanyActivity

namespace TaxLaw.CorporateEarningsLaw
open California (Date)

def eventCompany (profit treasury : Nat) : Corp.Corporation2025 :=
  let f := Cases.company
  let a := {f.state.activities with incorporatedHere := false}
  let s := {f.state with activities := a}
  {f with
    operatingProfit := profit, us := {f.us with adjustedFinancialIncome := profit+treasury},
    state := s}

def firstActivity (priorChapter3 : Bool) : EventReturn :=
  {event := .firstBusiness ⟨2025,1,1⟩ priorChapter3,
   beforeBondsOrderAndExitCredit := eventCompany 5000 15000,
   bonds := ⟨15000,0,0,0,0⟩, timelyPrepayments := 800, asOf := ⟨2026,6,1⟩,
   activityHistoryPlacementAndOrdersSupported := true, exemptionsOtherAdjustmentsAndFederalTimingSupported := true}
def deferredCommencement :=
  {firstActivity true with order := ⟨true,false,true,12000,2000⟩}
def restartingCompany (priorChapter3 : Bool) (paidOn : Nat) :=
  {firstActivity priorChapter3 with
    event := .resumes ⟨2023,11,30⟩ ⟨2025,1,1⟩ priorChapter3,
    paidBalance := some ⟨2026,4,paidOn⟩}
def restoredCompany :=
  {firstActivity false with event := .restored ⟨2024,11,15⟩ ⟨2025,2,15⟩}
def departingCompany (suspended : Bool) :=
  let credits := if suspended then suspendedBeforeExit else creditWithinPeriod
  {firstActivity false with
    event := .exit EnterpriseLaw.departed credits,
    beforeBondsOrderAndExitCredit := eventCompany 15000 0, bonds := ⟨0,0,0,0,0⟩}

def activityAmounts (x : EventReturn) :=
  (assessAtEvent x).map fun r => (r.chapter2Regular,r.chapter3AfterOffset,
    r.afterPrepayments,r.taxes.stateDeductionOnFederal,r.taxes.federalTax)

theorem current_chapter_affects_both_books :
    activityAmounts (firstActivity false) = some (1768,0,968,1768,3829) ∧
    activityAmounts (firstActivity true) = some (800,0,0,800,4032) ∧
    activityAmounts deferredCommencement = some (800,526,526,1326,3922) ∧
    assessAtEvent {deferredCommencement with event := (firstActivity false).event} = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
theorem resumption_uses_current_source :
    activityAmounts (restartingCompany true 16) = some (800,0,0,800,4032) ∧
    (assessAtEvent (restartingCompany true 16)).map (·.resumptionDeadlineAndDelinquency) = some none ∧
    (assessAtEvent (restartingCompany false 16)).map (·.resumptionDeadlineAndDelinquency) =
      some (some (20260415,true)) ∧
    activityAmounts restoredCompany = some (1768,0,968,1768,3829) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def taxesOnExit (x : EventReturn) :=
  (assessAtEvent x).map fun r =>
    (r.exitCredit.map (·.total),r.exitCreditUsed,r.taxes.californiaTax,r.taxes.federalTax)
theorem closing_floor_reduces_usable_credit :
    taxesOnExit (departingCompany false) = some (some 1100,526,800,2982) ∧
    taxesOnExit (departingCompany true) = some (some 0,0,1326,2872) ∧
    taxesOnExit {departingCompany false with event := .exit EnterpriseLaw.mailedOnly creditWithinPeriod} = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
