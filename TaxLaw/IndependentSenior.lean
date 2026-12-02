import TaxLaw.CheckFederalSenior

namespace TaxLaw.IndependentSenior
open StatutoryCheck CheckFederalSenior

def taxID (n : NumberOnReturn) :=
  match n with
  | .citizenSSNByDeadline | .employmentSSNByDeadline => true
  | .absent | .tin => false

def persons (x : Profile) :=
  let lead := if taxID x.taxpayer.numberOnReturn && aged x.taxpayer (close x) then 1 else 0
  let other := if x.spouse.any (fun s => taxID s.adult.numberOnReturn &&
      aged s.adult (spouseClose x)) then 1 else 0
  if joint x then lead + other else if married x then 0 else lead

theorem individual_numbers (x : Profile) : numberQualified x = persons x := by
  have h (a : Adult) (day : California.Date) :
      qualifies a day = (taxID a.numberOnReturn && aged a day) := by
    unfold qualifies NumberOnReturn.workNumber
    cases a.numberOnReturn <;> simp [taxID]
  simp only [numberQualified,persons,h]
  cases joint x <;> cases married x <;> simp

def threshold (x : Profile) : Int := if joint x then 15000000 else 7500000

/-- Remaining distance to full phaseout, capped at $100,000.
    Multiplication by 6 gives the amount in hundredths of a cent. -/
def perPerson (x : Profile) (magi : Int) : Nat :=
  6 * min 10000000 (threshold x + 10000000 - magi).toNat

def assess (x : Profile) (magi : Int) : Amount :=
  let deps := if x.residence == .otherNonresident then 0
    else (x.dependents.filter admitted).length
  ⟨x.taxpayer.numberOnReturn != .absent,x.spouse.any (spouseClaim x),deps,0,persons x,
    persons x * perPerson x magi⟩

theorem deduction (x : Profile) (i : Income) :
    compute x i = assess x (modified i) := by
  have h : eachHundredths x i = perPerson x (modified i) := by
    simp only [eachHundredths,perPerson,threshold]
    omega
  simp only [compute,assess,individual_numbers,h,Nat.mul_comm]

def predict : Facts → Outcome Amount
  | .nonindividual => .outside
  | .individual x i =>
    if !profileOK x then .needs missing
    else .ordinary (assess x (agi i + i.excluded931Cents + i.excluded933Cents +
      i.section911AdjustmentCents))

theorem all_people (q : Facts) : exemptions.run q = predict q := by
  change CheckFederalSenior.run q = _
  cases q with
  | nonindividual => rfl
  | individual x i =>
    have h : modified i = agi i + i.excluded931Cents + i.excluded933Cents +
        i.section911AdjustmentCents := by unfold modified; omega
    simp only [run,predict,deduction,h]
    cases profileOK x <;> rfl

-- MAGI may differ yet leave the exact (pre-rounding) deduction unchanged.
theorem identical_amounts (x : Profile) (legal form : Int) :
    (assess x legal).enhancedHundredthsOfCent = (assess x form).enhancedHundredthsOfCent ↔
      persons x = 0 ∨ legal = form ∨ max legal form ≤ threshold x ∨
        threshold x + 10000000 ≤ min legal form := by
  have h : perPerson x legal = perPerson x form ↔
      legal = form ∨ max legal form ≤ threshold x ∨ threshold x + 10000000 ≤ min legal form := by
    unfold perPerson
    omega
  simp only [assess]
  cases k : persons x with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, false_or, ← h]
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n), congrArg (n.succ * ·)⟩

def filer := {couple with
  filing := .single, spouse := none
  household := {couple.household with unionAtMeasurement := .noMarriage, spouseMemberDaysInLastSixMonths := 0}}

def foreignHousing : Income := ⟨8500000,1000000,0,0,0⟩

theorem housing_only :
    CheckFederalSenior.run (.individual filer foreignHousing) =
      .ordinary ⟨true,false,0,0,1,60000000⟩ ∧
    assess filer (scheduleMagi foreignHousing 0 1000000) = ⟨true,false,0,0,1,54000000⟩ ∧
    CheckFederalSenior.run (.individual
      {filer with taxpayer := {senior with birthday65 := ⟨2026,1,2⟩}} foreignHousing) =
      .ordinary ⟨true,false,0,0,0,0⟩ := by decide +kernel

end TaxLaw.IndependentSenior
