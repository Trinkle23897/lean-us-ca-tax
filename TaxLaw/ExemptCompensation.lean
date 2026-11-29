import TaxLaw.EmployeeBenefits

namespace TaxLaw.Fringe
open SourceReading Lean

structure ForeignOfficial where
  officialServices : Bool
  foreignGovernment : Bool
  internationalOrganization : Bool
  usCitizen : Bool
  philippinesCitizen : Bool
  comparableAndReciprocal : Bool
  controlledCommercialEntity : Bool
  primarilyCommercialActivity : Bool
  compensation : Nat

def diplomatic (x : ForeignOfficial) :=
  x.officialServices && !x.controlledCommercialEntity && (!x.usCitizen || x.philippinesCitizen) &&
    (if x.foreignGovernment then x.comparableAndReciprocal && !x.primarilyCommercialActivity
     else x.internationalOrganization)
def official : Article "US:893" := ⟨direct diplomatic ForeignOfficial.compensation⟩
def officialCA : Article "CA:17146" :=
  ⟨direct (fun x => x.foreignGovernment && diplomatic x) ForeignOfficial.compensation⟩

structure Minister where
  ministerialServiceCompensation : Bool
  valueOfResidenceFurnished : Nat
  designatedRentAllowance : Nat
  actualProvidingHome : Nat
  furnishedFairRentalIncludingUtilities : Nat

def housing (state : Bool) (m : Minister) :=
  let provided := min m.actualProvidingHome m.designatedRentAllowance
  m.valueOfResidenceFurnished + (if state then provided else min provided m.furnishedFairRentalIncludingUtilities)
def parsonage : Article "US:107" := ⟨direct Minister.ministerialServiceCompensation (housing false)⟩
def parsonageCA : Article "CA:17131.6" := ⟨direct Minister.ministerialServiceCompensation (housing true)⟩

theorem different_rent (m : Minister) :
    housing true m - housing false m =
      min m.actualProvidingHome m.designatedRentAllowance - m.furnishedFairRentalIncludingUtilities := by
  simp [housing]; omega

structure IndianCountry where
  year : Nat
  memberOfFederallyRecognizedTribeInCA : Bool
  residesInCaliforniaIndianCountry : Bool
  otherwiseIncludible32EarnedFromCaliforniaIndianCountry : Nat

def tribal : Article "CA:17131.7" :=
  ⟨direct (fun x => x.year ≥ 2018 && x.memberOfFederallyRecognizedTribeInCA &&
    x.residesInCaliforniaIndianCountry) IndianCountry.otherwiseIncludible32EarnedFromCaliforniaIndianCountry⟩

inductive Event
  | debtOrStudy (program : Study)
  | mealOrLodging (value : Nat) (terms : Provision)
  | transit (trip : Transport) (months : Nat) (federallyQualifyingMonthlyTransit : Nat)
  deriving Repr, FromJson, ToJson

structure Change where
  gross : Nat
  usExcluded : Nat
  caExcluded : Nat
  deriving Repr, ToJson, DecidableEq

def check : Event → Except String Change
  | .debtOrStudy s => do
    if s.us.ownerAndFamilyExpense > s.us.employerExpense ||
      s.ca.ownerAndFamilyExpense > s.ca.employerExpense ||
      s.eligibleWorkingFringeUS > s.total-study false s ||
      s.eligibleWorkingFringeCA > s.total-study true s ||
      max s.eligibleWorkingFringeCA s.eligibleWorkingFringeUS > s.total-s.ownQualifiedLoan then
      throw "Review owner class, other training and amounts already excluded"
    return ⟨s.total,combined false s,combined true s⟩
  | .mealOrLodging v t => do
    if let .meals _ employer n all := t then
      if all == 0 || n > all || (employer && n == 0) || (!employer && n == all) then
        throw "Inconsistent headcount for employee meals"
    return ⟨v,lodging v t,lodging v t⟩
  | .transit t n pass => do
    if !ride t || n == 0 || n > 12 || pass*n > t.value then
      throw "Review qualifying rideshare benefit and federal transit portion"
    return ⟨t.value,n*min pass 325,t.value⟩

structure Receipt where
  income : Personal.Input
  employee : Event
  ordinaryPayrollNoPriorPaymentOrOtherExemptions : Bool
  deriving Repr,FromJson,ToJson

structure Effect where
  treatment : Change
  adjustment : Int
  owner : Personal.Output
  deriving Repr, ToJson

def apply (x : Receipt) : Except String Effect := do
  let b := x.income
  let h := b.base.household
  let s := b.base.california
  if !x.ordinaryPayrollNoPriorPaymentOrOtherExemptions || b.selfEmployment?.isSome ||
    Personal.has2555 b || b.child.isSome || s.claims.earned.isSome || s.residence.source?.isSome ||
    h.seIncome != 0 || h.studentLoanInterest != 0 || !h.qualifiedTuition.isEmpty ||
    b.credits.lifeLearningExpenses != 0 || s.adjustments.otherSubtractions + s.adjustments.otherAdditions > 0 then
    throw "Review other allocations, credits and expenses outside this resident employee case"
  let e ← check x.employee
  let delta := (e.usExcluded:Int)-e.caExcluded
  let base := {b.base with
    household := {h with wages := h.wages + (e.gross-e.usExcluded:Nat)},
    california := {s with adjustments := Personal.supportAdjustment s.adjustments delta}}
  let out ← Personal.calculate {b with base}
  return ⟨e,delta,out⟩

def help (loan : Bool) (owner : Nat := 5000) : Receipt :=
  let p := Program.mk true true owner 100000 false true
  let c := Study.mk p p (if loan then 2000 else 6000) (if loan then 4000 else 0) 0 0 0
  ⟨Cases.baseline,.debtOrStudy c,true⟩
def meals (n : Nat) : Receipt :=
  ⟨Cases.baseline,.mealOrLodging 3000 (.meals true false n 100),true⟩
def train (monthly : Nat) : Receipt :=
  ⟨Cases.baseline,.transit ⟨true,.publicTransit 80 false,monthly*12⟩ 12 monthly,true⟩

set_option maxRecDepth 100000
theorem two_classes :
    let agi := fun x => (apply x).toOption.map (fun y => (y.owner.federal.line.agi,y.owner.california.worldAGI))
    agi (help true) = some (100750,104000) ∧ agi (help false) = some (100750,100750) ∧
    agi (help true 5001) = some (106000,106000) ∧ agi (train 375) = some (100600,100000) :=
  by decide +kernel

end TaxLaw.Fringe
