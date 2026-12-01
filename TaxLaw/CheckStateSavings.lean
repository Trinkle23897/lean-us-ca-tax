import TaxLaw.StatutoryCheck
import TaxLaw.CollegeBasis
import TaxLaw.RetirementState

namespace TaxLaw.CheckStateSavings
open Lean StatutoryCheck
open California (Date)

inductive Plan where
  | ira | regular401k | simple (enhanced117 : Bool)
  deriving Repr, ToJson, FromJson

structure Annual where
  plan : Plan
  ageAtYearEnd : Nat
  compensation : Nat
  planPermitsCatchup : Bool
  alreadyContributed : Nat
  deriving Repr, ToJson, FromJson

def capacity (p : Annual) :=
  let catchUp := p.planPermitsCatchup && p.ageAtYearEnd ≥ 50
  let higher := 60 ≤ p.ageAtYearEnd && p.ageAtYearEnd < 64
  match p.plan with
  | .ira => min p.compensation (if p.ageAtYearEnd < 50 then 7000 else 8000)
  | .regular401k => Pension.room401k p.ageAtYearEnd p.compensation p.planPermitsCatchup
  | .simple yes =>
    min p.compensation ((if yes then 17600 else 16500) +
      if !catchUp then 0 else if higher then 5250 else if yes then 3850 else 3500)

def eligibleTotal (p : Annual) : Nat :=
  let a := p.ageAtYearEnd
  let special := 60 ≤ a ∧ a ≤ 63
  match p.plan with
  | .ira => 7000 + if 50 ≤ a then 1000 else 0
  | .regular401k => if ¬p.planPermitsCatchup ∨ a < 50 then 23500 else if special then 34750 else 31000
  | .simple false => if ¬p.planPermitsCatchup ∨ a < 50 then 16500 else if special then 21750 else 20000
  | .simple true => if ¬p.planPermitsCatchup ∨ a < 50 then 17600 else if special then 22850 else 21450

theorem ceilings (p : Annual) : capacity p = min p.compensation (eligibleTotal p) := by
  cases f : p.plan with
  | simple b => cases b <;> simp [capacity,eligibleTotal,f] <;> grind
  | _ => simp [capacity,eligibleTotal,Pension.room401k,f] <;> grind

inductive Question where
  | retirement (account : Annual)
  | legislativeReport (newlyExcludedByTaxpayer : List Nat)
  deriving Repr, ToJson, FromJson

inductive Result where
  | remainingContributions (dollars : Nat)
  | estimatesDueToLegislature (individuals amount : Nat) (deadline : Date)
  deriving Repr, ToJson, DecidableEq

def allowances : Question → Outcome Result
  | .retirement p => .ordinary (.remainingContributions (capacity p - p.alreadyContributed))
  | .legislativeReport vals => .ordinary (.estimatesDueToLegislature
      (vals.filter (· > 0)).length vals.sum ⟨2029,10,1⟩)

def Benefits (q : Question) (y : Outcome Result) : Prop :=
  match q with
  | .retirement p => y = Outcome.ordinary (.remainingContributions
      (min (eligibleTotal p - p.alreadyContributed) (p.compensation - p.alreadyContributed)))
  | .legislativeReport vals => y = Outcome.ordinary (.estimatesDueToLegislature
      (vals.filter (· != 0)).length vals.sum ⟨2029,10,1⟩)

theorem availability (q : Question) (y : Outcome Result) : allowances q = y ↔ Benefits q y := by
  cases q with
  | retirement p =>
    have room : capacity p - p.alreadyContributed =
        min (eligibleTotal p - p.alreadyContributed) (p.compensation - p.alreadyContributed) := by
      rw [ceilings]
      omega
    simp only [allowances,Benefits,room]
    exact eq_comm
  | legislativeReport xs =>
    have pos : (fun x : Nat => decide (x > 0)) = (fun x => x != 0) := by
      funext v
      cases v <;> simp
    simp only [allowances,Benefits,pos]
    exact eq_comm

def retirement := rule Benefits allowances availability (.retirement ⟨.regular401k,63,50000,true,23500⟩)

structure Transfer where
  school : Pension.School
  ageAtYearEnd : Nat
  eligibleCompensation : Nat
  otherIRAContributions : Nat
  excludedFromPenalty : Bool
  deriving Repr, ToJson, FromJson

def room (x : Transfer) :=
  capacity ⟨.ira,x.ageAtYearEnd,x.eligibleCompensation,true,0⟩ - x.otherIRAContributions

def supported (x : Transfer) :=
  let s := x.school
  s.paid.valid2025 && s.opened.valid && (ISO.afterMonths s.opened 180).valid &&
    s.amount > 0 && s.earnings ≤ s.amount && s.priorRollovers ≤ 35000

def Federal (x : Transfer) :=
  let s := x.school
  s.unchangedBeneficiaryDirectTransferToOwnRoth ∧ (ISO.afterMonths s.opened 180).stamp ≤ s.paid.stamp ∧
    s.amount ≤ s.outsideFiveYears ∧ s.priorRollovers + s.amount ≤ 35000 ∧
    x.otherIRAContributions + s.amount ≤ min x.eligibleCompensation (if x.ageAtYearEnd < 50 then 7000 else 8000)

theorem qualifies (x : Transfer) (ok : supported x) :
    Pension.cap x.school (room x) = x.school.amount ↔ Federal x := by
  simp [supported,Date.valid2025] at ok
  simp [Pension.cap,Federal,room,capacity]
  grind

structure Amount where
  federalTaxable : Nat
  principalReturned : Nat
  californiaIncome : Nat
  additionalCA : Nat
  rothBasisIncreaseCA : Nat
  planExemptionLost : Bool
  deriving Repr, ToJson, DecidableEq

private def gap : Outcome Amount := .needs "Check the account, distribution dates, earnings and prior rollovers."

def distribution (x : Transfer) : Outcome Amount :=
  let s := x.school
  if !supported x then gap
  else if Pension.cap s (room x) != s.amount then .outside
  else .ordinary ⟨0,s.amount-s.earnings,s.earnings,
     (if x.excludedFromPenalty then 0 else Savings.rounded s.earnings 40),0,false⟩

def Rollover (x : Transfer) (y : Outcome Amount) :=
  let s := x.school
  (¬supported x ∧ y = gap) ∨ (supported x ∧ ((¬Federal x ∧ y = .outside) ∨
    (Federal x ∧ ∃ capital, capital+s.earnings = s.amount ∧
      y = .ordinary ⟨0,capital,s.earnings,
         (if x.excludedFromPenalty then 0 else (25*s.earnings+500)/1000),0,false⟩)))

theorem state_inclusion (x : Transfer) (y : Outcome Amount) :
    distribution x = y ↔ Rollover x y := by
  cases ok : supported x
  · simp [distribution,Rollover,ok]
    exact eq_comm
  have earn : x.school.earnings ≤ x.school.amount := by simp [supported] at ok; grind
  have r : Savings.rounded x.school.earnings 40 = (25*x.school.earnings+500)/1000 := by
    unfold Savings.rounded
    omega
  have rest (c : Nat) : c+x.school.earnings = x.school.amount ↔ c = x.school.amount-x.school.earnings := by omega
  simp [distribution,Rollover,ok,r,rest,←qualifies x ok]
  grind

def one : Transfer := ⟨⟨⟨2010,5,1⟩,⟨2025,5,1⟩,true,11000,30000,5000,2000⟩,27,21000,2000,false⟩
def account := rule Rollover distribution state_inclusion one

theorem federal_boundary :
    distribution one = .ordinary ⟨0,3000,2000,50,0,false⟩ ∧
    distribution {one with otherIRAContributions := 2001} = .outside ∧
    distribution {one with school := {one.school with priorRollovers := 30001}} = .outside :=
    by decide +kernel
end TaxLaw.CheckStateSavings
