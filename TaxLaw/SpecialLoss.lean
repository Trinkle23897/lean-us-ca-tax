import TaxLaw.LossCompany

namespace TaxLaw.Loss
open Lean

/- For calendar-year 2018–19 NOLs the deadline is the extended due
   date of the first return year ending after March 27, 2020.
   For a valid election from a calendar year that is the 2020 return.
   Electing to skip §965 years does not enlarge the five-year window. -/
inductive Choice where
  | retain | all | skip965
  deriving DecidableEq, Repr

def covidWindow (yr : Nat) := 2018 ≤ yr && yr ≤ 2020
def deadlineYear (yr : Nat) := if covidWindow yr then 2020 else yr

def election (previous requested : Choice) (yr filed byDate : Nat)
    (manner anyBack includes965 : Bool) :=
  if previous != .retain then previous
  else if !manner || !anyBack || filed > byDate then .retain
  else if requested == .skip965 && !(covidWindow yr && includes965) then .retain
  else requested

structure Target where
  receivingYear : Nat
  recipientsLawVerified : Bool
  reitYear : Bool
  section965aAmount : Bool
  lifeInsuranceYear : Bool
  modifiedTaxableCapacity : Nat

structure UseBack where
  amount : Nat
  deemed965n : Bool
  oldOperationsLoss : Bool
  deriving DecidableEq, Repr

def cares (lossYear available : Nat) (sourceREIT life : Bool)
    (choose : Choice) (x : Target) : Option UseBack :=
  if !(covidWindow lossYear && x.receivingYear < lossYear &&
       lossYear ≤ x.receivingYear + 5) || sourceREIT || x.reitYear ||
       choose == .all || (choose == .skip965 && x.section965aAmount) then some ⟨0,false,false⟩
  else if !x.recipientsLawVerified then none
  else some ⟨min available x.modifiedTaxableCapacity,x.section965aAmount,
    life && x.lifeInsuranceYear && x.receivingYear < 2018⟩

theorem no_revocation (prev request : Choice) (yr file date : Nat) (m b x : Bool)
    (chosen : prev ≠ .retain) : election prev request yr file date m b x = prev := by
  simp [election,chosen]

theorem no_REIT_year (y amount : Nat) (a b : Bool) (d : Choice) (t : Target)
    (reit : a = true ∨ t.reitYear = true) :
    cares y amount a b d t = some ⟨0,false,false⟩ := by
  rcases reit with q | q <;> simp [cares,q]

def deductionBase (reit : Bool) (tiWithout172199A250 reit857b2 : Int) (dividendsPaid : Nat) :=
  if reit then reit857b2+dividendsPaid else tiWithout172199A250

def statutoryAbsorption (nonLife : Bool) (y : Nat) (modified : Int) (base old : Nat) :=
  if nonLife then modified.toNat else absorbedUS y modified base old

theorem insurance (y old recent : Nat) (modified : Int) (base : Nat) :
    deductibleUS y true base old recent = old+recent ∧
      statutoryAbsorption true y modified base old = modified.toNat := by
  simp [deductibleUS,statutoryAbsorption]

/-- RTC §§17276.1/.4/.7,24416.1/.4/.7. Calculate situs proportions
    only after sourcing to the state. The election covers this source
    year's ONE designated special program. -/
inductive Region where
  | larz | affectedFarm
  deriving DecidableEq, Repr

structure Factors where
  propertyThere : Nat
  propertyCA : Nat
  payrollThere : Nat
  payrollCA : Nat

def apportioned (b : Nat) (m : Factors) : Option Nat :=
  let num := m.propertyThere*m.payrollCA+m.payrollThere*m.propertyCA
  let den := 2*m.propertyCA*m.payrollCA
  if den = 0 ∨ m.propertyThere > m.propertyCA ∨ m.payrollThere > m.payrollCA then none
  else some ((num*b + den/2)/den)

structure Zone where
  company : Bool
  area : Region
  starts : California.Date
  designationOrAffectedOn : California.Date
  exclusionEffective : Option California.Date
  lastYearEndingBeforeExpiration : Nat
  specificTradeThereAtLoss : Bool
  financial585or586or593 : Bool
  affectedFarmingDeterminedByAgency : Bool
  attachedTimelyOriginalElection : Bool
  originalReturnsDesignateOnlySameProgram : Bool

def sourceEligible (z : Zone) :=
  z.starts.valid && z.designationOrAffectedOn.valid &&
  z.attachedTimelyOriginalElection && z.originalReturnsDesignateOnlySameProgram &&
    z.specificTradeThereAtLoss && match z.area with
    | .larz =>
      z.starts.stamp < 19981201 && !z.exclusionEffective.any
        (fun d => !d.valid || d.stamp ≤ z.starts.stamp) &&
      (if z.company && z.financial585or586or593 then z.starts.year ≥ 1984
       else z.designationOrAffectedOn.stamp ≤ z.starts.stamp)
    | .affectedFarm =>
      2001 ≤ z.starts.year && z.starts.year < 2003 &&
        z.affectedFarmingDeterminedByAgency && z.designationOrAffectedOn.stamp ≤ z.starts.stamp

def lastLocal (z : Zone) :=
  match z.area with
  | .larz => if z.company && z.financial585or586or593 then z.starts.year+5
    else max (z.starts.year+15) z.lastYearEndingBeforeExpiration
  | .affectedFarm => z.starts.year+9

def useLocal (z : Zone) (y extra unused attributable : Nat) (paused : Bool) :=
  if sourceEligible z && !paused && z.starts.year < y && y ≤ lastLocal z+extra
  then min unused attributable else 0

theorem legacy_only (z : Zone) (y extension left cap : Nat) (pause : Bool) :
    useLocal z y extension left cap pause ≤ cap ∧
      (y ≤ z.starts.year ∨ pause = true → useLocal z y extension left cap pause = 0) ∧
      (z.starts.year ≥ 2025 → sourceEligible z = false) := by
  have h : (z.starts.stamp ≥ z.starts.year*10000) := by unfold California.Date.stamp; omega
  constructor
  · unfold useLocal; split <;> omega
  constructor
  · unfold useLocal; grind
  · unfold sourceEligible
    cases z.area <;> simp <;> grind

theorem no_overlapping_claim (z : Zone) (conflict : z.originalReturnsDesignateOnlySameProgram = false) :
    sourceEligible z = false := by simp [sourceEligible,conflict]

end TaxLaw.Loss
