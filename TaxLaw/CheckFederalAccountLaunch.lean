import TaxLaw.CheckAlternatives
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalAccountLaunch
open Lean StatutoryCheck
open California (Date)

inductive Start where
  | employeeContribution | generalContribution | scholarshipReceipt | scholarshipYear | remittance
  deriving Repr, DecidableEq
def firstDate : Start → Date
  | .employeeContribution | .generalContribution => ⟨2026,7,4⟩
  | .scholarshipReceipt | .scholarshipYear => ⟨2027,1,1⟩
  | .remittance => ⟨2026,1,1⟩

def starts (k : Start) (d : Date) : Prop := match k with
  | .employeeContribution | .generalContribution => d.stamp ≥ 20260704
  | .scholarshipReceipt | .scholarshipYear => d.year > 2026
  | .remittance => d.year > 2025

private def invalid : Outcome Unit := .needs "Check the event or tax-year-end date."
private def later : Outcome Unit := .needs "For a later transaction check all substantive conditions."

def availability (k : Start) (d : Date) : Outcome Unit :=
  if !d.valid then invalid else if d.stamp < (firstDate k).stamp then .outside else later

def Available (k : Start) (d : Date) (y : Outcome Unit) : Prop :=
  (¬d.valid ∧ y = invalid) ∨ (d.valid ∧
    ((starts k d ∧ y = later) ∨ (¬starts k d ∧ y = .outside)))

theorem effective_dates (k : Start) (d : Date) (y : Outcome Unit) :
    availability k d = y ↔ Available k d y := by
  have date (h : d.valid = true) : (firstDate k).stamp ≤ d.stamp ↔ starts k d := by
    simp [Date.valid] at h
    cases k <;> simp [starts,firstDate,Date.stamp] <;> grind
  simp [availability,Available]
  grind

def beginning (k : Start) := rule (Available k) (availability k) (effective_dates k) ⟨2025,12,31⟩

theorem contributions_wait :
    availability .employeeContribution ⟨2026,7,3⟩ = .outside ∧
    availability .generalContribution ⟨2026,7,4⟩ = later ∧
    availability .scholarshipReceipt ⟨2026,12,31⟩ = .outside ∧
    availability .remittance ⟨2026,1,1⟩ = later := by decide +kernel

inductive Elector where
  | guardian | parent | adultSibling | grandparent | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Election where
  filedWith2025Return : Date
  born : Date
  ssnIssued : Option Date
  ssnValidForWork : Bool
  priorOpeningElection : Bool
  requestPilot : Bool
  priorPilotElection : Bool
  citizen : Bool
  expectsQualifyingChildInElectionYear : Bool
  applicant : Elector
  availableGuardian : Bool
  availableParent : Bool
  availableAdultSibling : Bool
  deriving Repr, ToJson, FromJson

def rank (x : Election) := match x.applicant with
  | .guardian => true
  | .parent => !x.availableGuardian
  | .adultSibling => !x.availableGuardian && !x.availableParent
  | .grandparent => !x.availableGuardian && !x.availableParent && !x.availableAdultSibling
  | .other => false
def Authorizes (x : Election) : Prop :=
  x.applicant = .guardian ∨ (¬x.availableGuardian ∧
   (x.applicant = .parent ∨ (¬x.availableParent ∧
     (x.applicant = .adultSibling ∨ (¬x.availableAdultSibling ∧ x.applicant = .grandparent)))))

def complete (x : Election) :=
  x.filedWith2025Return.valid && x.filedWith2025Return.year == 2026 &&
  x.born.valid && x.born.stamp ≤ x.filedWith2025Return.stamp &&
  x.ssnIssued.all (fun d => d.valid && x.born.stamp ≤ d.stamp)
def elector (x : Election) :=
  if x.requestPilot then
    x.expectsQualifyingChildInElectionYear && !x.priorPilotElection && x.citizen &&
      2025 ≤ x.born.year && x.born.year ≤ 2028
  else rank x
def requestable (x : Election) :=
  !x.priorOpeningElection && x.born.year > 2008 && x.ssnValidForWork &&
    x.ssnIssued.any (fun d => d.stamp < x.filedWith2025Return.stamp) && elector x

def Form4547 (x : Election) : Prop :=
  ¬x.priorOpeningElection ∧ x.born.year + 18 > 2026 ∧ x.ssnValidForWork ∧
    (∃ d, x.ssnIssued = some d ∧ d.stamp < x.filedWith2025Return.stamp) ∧
    ((x.requestPilot ∧ x.expectsQualifyingChildInElectionYear ∧
      ¬x.priorPilotElection ∧ x.citizen ∧ 2024 < x.born.year ∧ x.born.year < 2029) ∨
      (¬x.requestPilot ∧ Authorizes x))

theorem applicant (x : Election) : requestable x = true ↔ Form4547 x := by
  have rankTest : rank x = true ↔ Authorizes x := by
    cases r : x.applicant <;> simp [rank,Authorizes,r,and_assoc]
  cases h : x.ssnIssued <;> simp [requestable, Form4547, elector, rankTest, h] <;> grind

inductive Filing where
  | establishmentOnly
  | requestDeposit (dollars : Nat) (noEarlierThan : Date)
  deriving Repr, ToJson, DecidableEq

private def verify : Outcome Filing := .needs "Use a 2026 initial election with the 2025 return. Check all dates."
def form (x : Election) : Outcome Filing :=
  if !complete x then verify
  else if !requestable x then .outside
  else if x.requestPilot then .special (.requestDeposit 1000 ⟨2026,7,4⟩)
  else .ordinary .establishmentOnly

def Request (x : Election) (y : Outcome Filing) : Prop :=
  (¬complete x ∧ y = verify) ∨ (complete x ∧
    ((¬Form4547 x ∧ y = .outside) ∨ (Form4547 x ∧
      ((¬x.requestPilot ∧ y = .ordinary .establishmentOnly) ∨
        (x.requestPilot ∧ y = .special (.requestDeposit 1000 ⟨2026,7,4⟩))))))

theorem filed_with_2025 (x : Election) (y : Outcome Filing) : form x = y ↔ Request x y := by
  simp [form,Request, ← applicant]
  grind

def child : Election :=
  ⟨⟨2026,4,15⟩,⟨2025,1,1⟩,some ⟨2025,2,1⟩,true,false,true,false,true,true,.parent,true,true,false⟩
def initialElection := rule _ form filed_with_2025 child

theorem priority_and_qualifying_child :
    form child = .special (.requestDeposit 1000 ⟨2026,7,4⟩) ∧
    form {child with requestPilot := false} = .outside ∧
    form {child with citizen := false,requestPilot := false,availableGuardian := false} =
      .ordinary .establishmentOnly ∧
    form {child with ssnIssued := some child.filedWith2025Return} = .outside := by decide +kernel

/-- Section 6659 turns on the election for a person who does not satisfy
    §6434(c). A mere technical filing defect is a separate question. -/
structure ErrorFacts where
  electionYear : Nat
  filed6434 : Bool
  bornYear : Nat
  priorElection : Bool
  citizen : Bool
  qualifyingChild152c : Bool
  negligenceOrDisregard : Bool
  fraud : Bool
  deriving Repr, ToJson, FromJson
def eligible (x : ErrorFacts) :=
  2025 ≤ x.bornYear && x.bornYear ≤ 2028 && !x.priorElection && x.citizen && x.qualifyingChild152c
structure Dollars where
  amount : Nat
  deriving Repr, ToJson, DecidableEq
private def checkYear : Outcome Dollars := .needs "Check the beneficiary and year of the Form 4547 election."
def sanction (x : ErrorFacts) : Outcome Dollars :=
  if x.electionYear ≤ 2025 then .outside
  else if x.electionYear != 2026 || x.bornYear > x.electionYear then checkYear
  else if !x.filed6434 || eligible x then .outside
  else .ordinary ⟨if x.fraud then 1000 else if x.negligenceOrDisregard then 500 else 0⟩
def Penalty (x : ErrorFacts) (y : Outcome Dollars) : Prop :=
  let wrong := x.filed6434 ∧ (x.bornYear < 2025 ∨ x.bornYear > 2028 ∨
    x.priorElection ∨ ¬x.citizen ∨ ¬x.qualifyingChild152c)
  (x.electionYear < 2026 ∧ y = .outside) ∨
    (2025 < x.electionYear ∧ (2026 < x.electionYear ∨ x.electionYear < x.bornYear) ∧ y = checkYear) ∨
    (x.electionYear = 2026 ∧ x.bornYear ≤ 2026 ∧ ((¬wrong ∧ y = .outside) ∨
     (wrong ∧ ((x.fraud ∧ y = .ordinary ⟨1000⟩) ∨
       (¬x.fraud ∧ x.negligenceOrDisregard ∧ y = .ordinary ⟨500⟩) ∨
       (¬x.fraud ∧ ¬x.negligenceOrDisregard ∧ y = .ordinary ⟨0⟩)))))

theorem sanction_agrees (x : ErrorFacts) (y : Outcome Dollars) : sanction x = y ↔ Penalty x y := by
  simp [sanction,Penalty,eligible]
  grind

def penalize := rule _ sanction sanction_agrees ⟨2026,true,2024,false,true,true,true,false⟩
end TaxLaw.CheckFederalAccountLaunch
