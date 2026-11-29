import TaxLaw.ForeignPayWithoutForfeiture
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
open Retirement (Correction)
/-- Treasury Regulation §54.4974-1(g)(2)-(3). The facts concern one
    missed distribution. Test the two automatic waivers separately. -/
inductive BeneficiaryRelief where
  | ordinary
  | tenYear (died : Date) (beforeRequiredBeginning eligibleDesignatedIndividual
      defaultLifeExpectancyNoAffirmativeElection : Bool) (electedOn : Date)
  | deathYear (died : Date) (underReg3Or5 : Bool) (filingDeadlineWithExtensions madeUpOn : Date)
      (takenByBeneficiaryCents : Nat)
  deriving Repr, ToJson, FromJson

def datesForWaiver : BeneficiaryRelief → Bool
  | .ordinary => true
  | .tenYear d _ _ _ e => d.valid && e.valid && d.year ≤ 2025 && d.stamp ≤ e.stamp
  | .deathYear d _ e t _ => d.valid && t.valid && e.valid && d.stamp ≤ t.stamp && t.year ≥ 2026

structure DeathWaiver where
  missed2025Cents : Nat
  facts : BeneficiaryRelief
  commissionerDeterminedOtherwise : Bool
  deriving Repr, ToJson, FromJson

def waivedAutomatically (q : DeathWaiver) :=
  q.missed2025Cents > 0 && !q.commissionerDeterminedOtherwise &&
    match q.facts with
    | .ordinary => false
    | .tenYear d first eligible life e => first && eligible && life && e.year ≤ d.year + 9
    | .deathYear d due deadline paid amount => d.year == 2025 && due &&
         paid.stamp ≤ max deadline.stamp 20261231 && q.missed2025Cents ≤ amount

def Exception4974 (q : DeathWaiver) :=
  q.missed2025Cents ≠ 0 ∧ ¬q.commissionerDeterminedOtherwise ∧
    match q.facts with
    | .ordinary => False
    | .tenYear d first eligible life e => first ∧ eligible ∧ life ∧ e.year < d.year+10
    | .deathYear d due deadline paid amount => d.year = 2025 ∧ due ∧ q.missed2025Cents ≤ amount ∧
        (paid.stamp ≤ deadline.stamp ∨ paid.stamp ≤ 20261231)

def automaticWaiver (q : DeathWaiver) :=
  if datesForWaiver q.facts then some (waivedAutomatically q) else none

theorem after_death_relief (q : DeathWaiver) (v : Bool) :
    automaticWaiver q = some v ↔ datesForWaiver q.facts ∧ (v ↔ Exception4974 q) := by
  cases f:q.facts <;> cases v <;>
    simp [automaticWaiver,waivedAutomatically,Exception4974,f] <;> grind

/-- If the five- or ten-year rule applies after a death before
    distributions begin, the residual balance stays due each year
    after the deadline until paid. The applicable rule is established
    independently, with no other rule moving the expiry across 2025. -/
def amountAtEnd (x : Nat × Bool × Nat) :=
  if x.1 + (if x.2.1 then 10 else 5) ≤ 2025 then x.2.2 else 0

theorem all_at_and_past_term (x : Nat × Bool × Nat) (v : Nat) :
    some (amountAtEnd x) = some v ↔
       (x.1 ≤ (if x.2.1 then 2015 else 2020) ∧ v=x.2.2) ∨
       (x.1 > (if x.2.1 then 2015 else 2020) ∧ v=0) := by
  simp [amountAtEnd];grind

def madeUpAtEnd (late : Bool) : DeathWaiver :=
  ⟨350000,.deathYear ⟨2025,9,1⟩ true ⟨2026,10,15⟩
    (if late then ⟨2027,1,1⟩ else ⟨2026,12,31⟩) 350000,false⟩
end TaxLaw.RetirementLaw
