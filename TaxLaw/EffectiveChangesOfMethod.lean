import TaxLaw.YearsAndShortReturns
import TaxLaw.MethodChanges
namespace TaxLaw.AnnualTaxLaw
open Lean
open Accounts
deriving instance Repr,ToJson,FromJson for Flex,Ceiling,Correction

/-- The statute refers to *different* October 1998 snapshots in Parts
    10 and 11. Each field means the option satisfies that exact version. -/
theorem options_disregarded (corp : Bool) (x : Flex) (v : Option Nat × Option Nat) :
    some (flex corp x)=some v ↔
     let first := x.option112d2or3 ∧ 19951231<x.taxEnd
     let later := x.optionToAccelerate ∧ 20020101≤x.beginsContract
     (¬first → v.1=none) ∧ (first → v.1=some (if corp then 19981012 else 19981021)) ∧
     (¬later → v.2=none) ∧ (later → v.2=some 19991217) := by
  rcases v with ⟨a,b⟩
  simp [flex];grind

structure PayYear where
  starts : Nat
  actuallyReceived : Bool
  changeRequiredByStateAmendment : Bool
  /-- Zero is the first taxable year beginning on or after the cutoff. -/
  yearsSinceFirst : Nat
  totalChange : Int
  deriving Repr,ToJson,FromJson

structure PayEffect where
  actualReceiptTestSatisfied : Bool
  changeDeemedInitiatedAndApproved : Bool
  exactShare : Option (Int × Nat)
  deriving DecidableEq,Repr,ToJson

def correction2002 (x : PayYear) :=
  let c := compensationChange x.starts x.changeRequiredByStateAmendment x.totalChange
  if c.1 then some (PayEffect.mk x.actuallyReceived (c.2.isSome && x.yearsSinceFirst==0)
     (if x.yearsSinceFirst<3 then c.2 else none)) else none

theorem deferred_pay_and_three_years (x : PayYear) (v : Option PayEffect) :
    some (correction2002 x)=some v ↔
      (x.starts<20020101 → v=none) ∧
      (x.starts≥20020101 → v=some ⟨x.actuallyReceived,
         x.changeRequiredByStateAmendment && x.yearsSinceFirst==0,
         if x.changeRequiredByStateAmendment ∧ x.yearsSinceFirst<3
         then some (x.totalChange,3) else none⟩) := by
  by_cases h : x.starts≥20020101 <;> cases f : x.changeRequiredByStateAmendment <;>
    simp [correction2002,compensationChange,h,f] <;> grind

def adjustment481 (x : Correction) :=
  if x.differentMethod && 0<x.regulatedPeriod then some (catchup false x) else none

theorem earlier_years_and_revocation (x : Correction) (v : Int × Nat) :
    adjustment481 x=some v ↔ x.differentMethod ∧ 0<x.regulatedPeriod ∧
      (x.taxpayerInitiated → v.1=x.omittedLessDuplicate+x.preStatuteAmount) ∧
      (¬x.taxpayerInitiated → v.1=x.omittedLessDuplicate) ∧
      (x.revocationEligible ∧ x.attributableToRevocation → v.2=6) ∧
      (¬x.revocationEligible ∨ ¬x.attributableToRevocation → v.2=x.regulatedPeriod) := by
  rcases v with ⟨n,b⟩
  simp [adjustment481,catchup];grind

theorem three_thousand_trigger (x : Ceiling) (v : Nat) :
    some (Accounts.limited x)=some v ↔
      let first := if x.priorTwoSameMethod then x.spreadingIncrease else x.primaryTaxIncrease
      let second := if x.consecutiveReconstructedYears=0 then x.primaryTaxIncrease else x.changesWithResidual
      (x.incomeIncrease≤3000 → v=x.primaryTaxIncrease) ∧
      (3000<x.incomeIncrease → v=min x.primaryTaxIncrease (min first second)) := by
  simp only [Accounts.limited,Option.some.injEq];grind

def yearOfPayment (i : Nat) : PayYear :=
  ⟨20020101+i*10000,false,true,i,-7400⟩
end TaxLaw.AnnualTaxLaw
