import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.Benefits
open SourceReading TaxCode.Individual

structure Receipts where
  monthlyTitleII : Nat
  tierOneEquivalent : Nat
  reductionReplacedByWC : Nat
  repaid : Nat

def received (r : Receipts) := r.monthlyTitleII + r.tierOneEquivalent + r.reductionReplacedByWC
def net (r : Receipts) := received r - r.repaid

structure Facts where
  amounts : Receipts
  /-- §708 checks already allocated to the succeeding month. -/
  household : Household
  apart : Bool
  evidence : Option Election

def covered (x : Facts) : Bool :=
  x.household.socialSecurity == (net x.amounts : Int) &&
    x.evidence.all (fun e => valid e x.household)

def included (x : Facts) := (steps x.household x.apart x.evidence).ss
def regular (x : Facts) := (A.agiSteps x.household x.apart).ss

def federalBenefits : Article "US:86" :=
  ⟨checked covered (fun x => x.evidence.isSome) regular included included
    (by intro x _; cases k : x.evidence <;> simp [included,regular,k,steps])⟩

theorem election_ceiling (e : Election) (h : Household) (apart : Bool) (base : Int) :
    taxable e h apart base ≤ A.taxableSocialSecurityGiven h apart base ∧
    taxable e h apart base ≤ roundDollar (alternate40 e h apart base) 40 := by
  simp only [taxable]; omega

theorem prior_ceiling (p : Prior) (early : p.year < 1994) :
    0 ≤ increase40 p ∧
    increase40 p ≤ 20 * max 0 (p.regularAndPriorPaymentsNet + p.nowAllocated) := by
  simp only [increase40,refigured40,early,↓reduceIte]; omega

theorem unchanged_state_base (h : Household) (a : California.Adjustments) (b ss ss' : Int) :
    California.stateAGI h a (b+ss) ss = California.stateAGI h a (b+ss') ss' := by
  simp only [California.stateAGI]; omega

structure Jobless where
  individual : Bool
  usOrStateCompensation : Bool
  beginsYear : Nat
  joint : Bool
  head : Nat
  spouse : Nat
  agiWithout85AfterListedSections : Int

def gross (x : Jobless) := x.head + (if x.joint then x.spouse else 0)
def pandemic (x : Jobless) : Bool :=
  x.beginsYear == 2020 && decide (x.agiWithout85AfterListedSections < 150000)
def excess (x : Jobless) := (x.head - 10200) + (if x.joint then x.spouse - 10200 else 0)
def compensation (x : Jobless) := if pandemic x then excess x else gross x

def unemployment : Article "US:85" :=
  ⟨checked (fun x => x.individual && x.usOrStateCompensation) pandemic gross excess compensation
    (fun _ _ => rfl)⟩

theorem unemployment_2025 (x : Jobless) (h : x.beginsYear = 2025) :
    compensation x = gross x := by simp [compensation,pandemic,h]

theorem separate_caps :
    let x := Jobless.mk true true 2020 true 16000 1000 149999
    compensation x = 5800 ∧ compensation {x with agiWithout85AfterListedSections := 150000} = 17000 :=
  by decide +kernel

/-- Terry's income is from Pub. 915. Age, CA residence and lack of
    qualified dividends are artificial facts for the full tax return. -/
def prior2024 : Prior := ⟨2024,.single,false,0,2000,23000,0,0,0,0⟩
def terry (elect : Bool) : Personal.Input :=
  let h := {California.Examples.worker with
    head := {age := 63}, wages := 3500,
    taxableInterest := 2500, ordinaryDividends := 1500, pensions := 18000, socialSecurity := 11000}
  {base := {California.Examples.owner with household := h},
   lumpSum? := if elect then some ⟨true,[prior2024]⟩ else none}

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem irs_ss :
    (Cases.result (terry false)).map (fun y =>
      (y.federal.line.taxableSocialSecurity,y.federal.line.agi,y.california.worldAGI)) =
        some (3000,28500,25500) ∧
    (Cases.result (terry true)).map (fun y =>
      (y.federal.line.taxableSocialSecurity,y.federal.line.agi,y.california.worldAGI)) =
        some (2500,28000,25500) := by decide +kernel

theorem earlier_rate :
    let p := {prior2024 with year := 1993, filedAGI := 60000}
    increase40 p = 40000 ∧ increase40 {p with year := 1994} = 68000 :=
  by decide +kernel

end TaxLaw.Benefits
