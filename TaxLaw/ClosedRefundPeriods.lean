import TaxLaw.WaterServiceCapital
import TaxLaw.CivilExclusion
namespace TaxLaw.ProtectedLaw
open Lean
open Redress
deriving instance ToJson,FromJson for Payee
deriving instance Repr,ToJson,FromJson for Confinement
inductive LawAndConnection
 | stateCriminal | federalCriminal | criminalSameCourse | other
 deriving Repr,ToJson,FromJson,DecidableEq
-- One qualifying posthumous estate award follows IRS FAQ 10.
-- A derivative claim by a spouse, parent, or child does not.
def incarceration (x : LawAndConnection × Confinement) :=
 if x.1 != .other && redress x.2 then some x.2.amount else none
theorem own_sentence (x : LawAndConnection × Confinement) (v : Nat) :
 incarceration x=some v ↔ let p:=x.2
 (x.1=.stateCriminal ∨ x.1=.federalCriminal ∨ x.1=.criminalSameCourse) ∧
 p.coveredConviction ∧ p.servedAnyOfSentence ∧
 (p.innocencePardonAmnestyOrClemency ∨ (p.reversedOrVacated ∧ p.dismissedOrAcquittedAfterwards)) ∧
 (p.payee=.victim ∨ p.payee=.estate) ∧ p.awardConnectedToOwnIncarceration ∧ v=p.amount := by
 cases h : x.1 <;> simp [incarceration,h,redress,restored] <;> grind
def deprivation (q : Payee) : LawAndConnection × Confinement :=
 (.criminalSameCourse,⟨q,true,true,false,true,true,true,60000⟩)

-- Claims filed during the express special window.
-- No conclusion about earlier claims, deadline extensions or holidays.
structure BlockedRefund where
 overpaymentFromThisExclusion : Nat
 taxPeriodWhollyBeforeStart : Bool
 otherwiseBarredAtStartIncludingResJudicata : Bool
 dayFiled : Date
 deriving Repr,ToJson,FromJson
def windowStart (carson : Bool) := if carson then 20180928 else 20180101
def reopenClaim (carson : Bool) (x : BlockedRefund) :=
 let start:=windowStart carson
 if x.dayFiled.valid && x.taxPeriodWhollyBeforeStart && x.otherwiseBarredAtStartIncludingResJudicata &&
    x.overpaymentFromThisExclusion>0 && start≤x.dayFiled.stamp && x.dayFiled.stamp<start+10000
 then some x.overpaymentFromThisExclusion else none
theorem permission_to_refund (carson : Bool) (x : BlockedRefund) (v : Nat) :
 reopenClaim carson x=some v ↔ x.dayFiled.valid ∧ x.taxPeriodWhollyBeforeStart ∧
    x.otherwiseBarredAtStartIncludingResJudicata ∧ v=x.overpaymentFromThisExclusion ∧ v>0 ∧
   (if carson then 20180928≤x.dayFiled.stamp ∧ x.dayFiled.stamp≤20190927
   else 20180101≤x.dayFiled.stamp ∧ x.dayFiled.stamp<20190101) := by
 cases carson <;> simp [reopenClaim,windowStart] <;> grind
def historicalClaim (d : Date) : BlockedRefund := ⟨800,true,true,d⟩
end TaxLaw.ProtectedLaw
