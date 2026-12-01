import TaxLaw.CheckAlternatives
import TaxLaw.ClassroomUse

namespace TaxLaw.CheckFederalZoneTransition
open Lean StatutoryCheck

structure Census where
  originalList : Bool
  puertoRicoOriginallyDeemed : Bool
  medianFamilyIncome : Nat
  localComparisonMedian : Nat
  povertyBasisPoints : Nat
  deriving Repr, ToJson, FromJson

structure Tract where
  designated2025 : Bool
  lowIncomeForNextRound : Bool
  deriving DecidableEq, Repr, ToJson

def nextRound (x : Census) :=
  let rel := x.medianFamilyIncome*100
  rel ≤ 70*x.localComparisonMedian || (x.povertyBasisPoints ≥ 2000 && rel ≤ 125*x.localComparisonMedian)
def designate (x : Census) : Outcome Tract :=
  if x.povertyBasisPoints > 10000 then .needs "Poverty rate"
  else .ordinary ⟨x.originalList || x.puertoRicoOriginallyDeemed, nextRound x⟩

def designationLaw (x : Census) (y : Outcome Tract) :=
  if x.povertyBasisPoints ≤ 10000 then
    ∃ t : Tract, (t.designated2025 ↔ x.originalList ∨ x.puertoRicoOriginallyDeemed) ∧
      (t.lowIncomeForNextRound ↔ 10*x.medianFamilyIncome ≤ 7*x.localComparisonMedian ∨
        (2000 ≤ x.povertyBasisPoints ∧ 4*x.medianFamilyIncome ≤ 5*x.localComparisonMedian)) ∧ y = .ordinary t
  else y = .needs "Poverty rate"

theorem designation_agrees (x : Census) (y : Outcome Tract) : designate x = y ↔ designationLaw x y := by
  have a : nextRound x ↔ 10*x.medianFamilyIncome ≤ 7*x.localComparisonMedian ∨
        (2000 ≤ x.povertyBasisPoints ∧ 4*x.medianFamilyIncome ≤ 5*x.localComparisonMedian) := by
    simp [nextRound]; omega
  have b : (x.originalList || x.puertoRicoOriginallyDeemed) = true ↔ x.originalList ∨ x.puertoRicoOriginallyDeemed := by simp
  have c (p q : Bool) : (p = true ↔ q = true) ↔ p = q := by cases p <;> cases q <;> simp
  simp only [designationLaw, ← a, ← b, c, designate]
  by_cases k : x.povertyBasisPoints ≤ 10000
  · have : ¬x.povertyBasisPoints > 10000 := by omega
    simp only [k, this, ↓reduceIte]
    constructor
    · intro h; exact ⟨_,rfl,rfl,h.symm⟩
    · rintro ⟨⟨_,_⟩,rfl,rfl,rfl⟩; rfl
  · have : x.povertyBasisPoints > 10000 := by omega
    simp [k, this, eq_comm]

def tracts := rule designationLaw designate designation_agrees ⟨false,false,75000,60000,2000⟩

structure Property where
  determined : California.Date
  rural2018List : Bool
  startingBasis : Nat
  additionsDuring30Months : Nat
  deriving Repr, ToJson, FromJson

def improve (x : Property) : Outcome Bool :=
  if !x.determined.valid || x.determined.year != 2025 then .needs "2025 determination date"
  else if x.determined.stamp ≥ 20250704 && x.rural2018List then
    .special (decide (x.additionsDuring30Months > x.startingBasis / 2))
  else .ordinary (decide (x.additionsDuring30Months > x.startingBasis))

def improvementLaw (x : Property) (y : Outcome Bool) :=
  if x.determined.valid ∧ x.determined.year = 2025 then
    if x.rural2018List ∧ x.determined.stamp > 20250703 then
      y = .special (decide (x.startingBasis < 2*x.additionsDuring30Months))
    else y = .ordinary (decide (x.startingBasis < x.additionsDuring30Months))
  else y = .needs "2025 determination date"

theorem improvement_agrees (x : Property) (y : Outcome Bool) : improve x = y ↔ improvementLaw x y := by
  have h : (x.additionsDuring30Months > x.startingBasis/2) = (x.startingBasis < 2*x.additionsDuring30Months) := by
    apply propext; omega
  simp [improve, improvementLaw, h]; grind

def rural := rule improvementLaw improve improvement_agrees ⟨⟨2025,7,4⟩,true,100,51⟩

inductive Holding
  | notApplicable | directlyOperated | qualifyingStock | qualifyingPartnership
  deriving Repr, DecidableEq, ToJson, FromJson

structure Entity where
  start : California.Date
  qualifiedFund : Bool
  domesticPartnership : Bool
  receivesIncome : Bool
  hasDeductibleOrCreditableExpenditure : Bool
  businessRelationship : Holding
  distinctInvestorsDisposing : Nat
  fullTimeThisMonth : Nat
  otherCreditableHours : Nat
  deriving Repr, ToJson, FromJson

structure Duties where
  ordinaryPartnershipReturnAndK1 : Bool
  annual6039KMachineReadable : Bool
  statementsToDisposingInvestors : Nat
  businessStatementToFund : Bool
  monthlyFTEIn120ths : Nat
  deriving Repr, ToJson, DecidableEq

def returns (x : Entity) : Outcome Duties :=
  if !x.start.valid || x.start.year != 2025 then .needs "Tax-year start"
  else
    let part := x.domesticPartnership && (x.receivesIncome || x.hasDeductibleOrCreditableExpenditure)
    let effective := decide (20250704 < x.start.stamp)
    let fund := effective && x.qualifiedFund
    let business := effective && x.businessRelationship != .notApplicable
    .ordinary ⟨part, fund, if fund then x.distinctInvestorsDisposing else 0, business,
       if fund || business then 120*x.fullTimeThisMonth+x.otherCreditableHours else 0⟩

def filingLaw (x : Entity) (y : Outcome Duties) :=
  let p := decide (x.domesticPartnership ∧ (x.receivesIncome ∨ x.hasDeductibleOrCreditableExpenditure))
  if x.start.valid ∧ x.start.year = 2025 then
    if x.start.stamp ≤ 20250704 then y = .ordinary ⟨p,false,0,false,0⟩
    else
      let b := decide (x.businessRelationship ≠ .notApplicable)
      y = .ordinary ⟨p,x.qualifiedFund, if x.qualifiedFund then x.distinctInvestorsDisposing else 0,
        b, if ¬x.qualifiedFund ∧ ¬b then 0 else x.otherCreditableHours + x.fullTimeThisMonth*120⟩
  else y = .needs "Tax-year start"

theorem filing_agrees (x : Entity) (y : Outcome Duties) : returns x = y ↔ filingLaw x y := by
  by_cases d : x.start.stamp ≤ 20250704
  · have n : ¬20250704 < x.start.stamp := by omega
    simp [returns, filingLaw, d, n]; grind
  · have n : 20250704 < x.start.stamp := by omega
    simp [returns, filingLaw, d, n]; grind

def sample : Entity := ⟨⟨2025,7,5⟩,true,true,true,false,.notApplicable,3,12,60⟩
def statements := rule filingLaw returns filing_agrees sample
def business := rule filingLaw returns filing_agrees
  {sample with qualifiedFund := false, businessRelationship := .qualifyingStock, distinctInvestorsDisposing := 0}

theorem distinct_start_dates :
    improve ⟨⟨2025,7,3⟩,true,100,51⟩ = .ordinary false ∧
    improve ⟨⟨2025,7,4⟩,true,100,50⟩ = .special false ∧
    improve ⟨⟨2025,7,4⟩,true,101,51⟩ = .special true ∧
    returns {sample with start := ⟨2025,7,4⟩} = .ordinary ⟨true,false,0,false,0⟩ ∧
    returns sample = .ordinary ⟨true,true,3,false,1500⟩ := by decide +kernel

end TaxLaw.CheckFederalZoneTransition
