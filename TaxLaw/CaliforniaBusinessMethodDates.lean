import TaxLaw.DealerAndTraderElections
namespace TaxLaw.AnnualTaxLaw
open Lean
/-- RTC §§17563.51, 24652, 24652.6, 24654, 24422.3 and 24701.
    The effective date of the adding act is July 1, 2019.
    Subdivision (f)(3)(B) is an account-date election, separate
    from the general election for 2018 taxable years. -/
inductive BookMethod where
  | farming | cash | uniformCost | inventory | suspense
  deriving DecidableEq,Repr,ToJson,FromJson

structure BookChange where
  typeOfChange : BookMethod
  taxYearStarts : Nat
  took2018Election : Bool
  accountExistedJuly2019 : Bool
  accountEstablished : Option Nat
  priorAccountElection : Bool
  methodActuallyChanged : Bool
  deriving Repr,ToJson,FromJson

structure EffectiveMethod where
  amendmentApplies : Bool
  taxpayerInitiatedWithFTBConsent : Bool
  federalGeneralTransitionApplies : Bool
  deriving DecidableEq,Repr,ToJson

def useAmendment (q : BookChange) :=
  if q.typeOfChange==.suspense then
    (q.taxYearStarts≥20190101 && q.accountExistedJuly2019) ||
      (q.priorAccountElection && q.accountEstablished.any (fun n => n<20190701))
  else q.taxYearStarts≥20190101 || (q.taxYearStarts≥20180101 && q.took2018Election)

def changedBooks (selection : Option BookMethod) (q : BookChange) : Option EffectiveMethod :=
  if selection.any (· != q.typeOfChange) then none else
    let allowed := useAmendment q
    some ⟨allowed,allowed && q.methodActuallyChanged,false⟩

def ApplicableMethod (q : BookChange) : Prop :=
   (q.typeOfChange=.suspense ∧
        (20190101≤q.taxYearStarts ∧ q.accountExistedJuly2019 ∨
        (q.priorAccountElection ∧ ∃ d, q.accountEstablished=some d ∧ d<20190701))) ∨
   (q.typeOfChange≠.suspense ∧
        (20190101≤q.taxYearStarts ∨ (q.took2018Election ∧ 20180101≤q.taxYearStarts ∧ q.taxYearStarts<20190101)))

theorem elections_use_different_dates (s : Option BookMethod) (q : BookChange) (v : EffectiveMethod) :
    changedBooks s q=some v ↔
       (s=none ∨ s=some q.typeOfChange) ∧ (v.amendmentApplies=true ↔ ApplicableMethod q) ∧
       (v.taxpayerInitiatedWithFTBConsent=true ↔ v.amendmentApplies ∧ q.methodActuallyChanged) ∧
       v.federalGeneralTransitionApplies=false := by
  have h : useAmendment q ↔ ApplicableMethod q := by
    cases u : q.accountEstablished <;> simp [useAmendment,ApplicableMethod,u] <;> grind
  rcases v with ⟨b,c,d⟩
  cases s <;> simp [changedBooks,←h] <;> grind

def dateChange (which : Option BookMethod) : BookChange :=
  ⟨which.getD .cash,20180501,true,true,some 20171130,false,true⟩
end TaxLaw.AnnualTaxLaw
