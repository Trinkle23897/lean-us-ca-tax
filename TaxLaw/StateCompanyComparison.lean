import TaxLaw.ContinuityOfOptionDates
namespace TaxLaw.MinimumLaw
open Lean
open Alt (CATax CATentative cTax OldProperty)
open California.Enterprise (companyTMT)
deriving instance Repr,ToJson,FromJson for CATentative
deriving instance Repr,ToJson,FromJson for OldProperty

def stateBase (q : CATentative) := q.regularBeforeCredits - q.excluded24667
def stateCompany (q : CATentative) : Option BaseAmounts :=
  if q.regime = .electingS then some ⟨0,0,0⟩
  else if q.excluded24667 > q.regularBeforeCredits then none
  else some ⟨(cTax q).1, stateBase q, (cTax q).2⟩

def datedTentative (q : CATentative) :=
  let core := companyTMT false q.net q.alternative
  let additional := if q.regime ∈ [CATax.bank, .financial] then California.percent q.net 2 else 0
  (core+additional).toNat

theorem state_rates_and_floor (q : CATentative) (v : BaseAmounts) :
    stateCompany q = some v ↔
    (q.regime = .electingS ∧ v = ⟨0,0,0⟩) ∨
    (q.regime ≠ .electingS ∧ q.excluded24667 ≤ q.regularBeforeCredits ∧
     Difference (datedTentative q) (stateBase q) v) := by
  rw [← amount_not_twice]
  have sep : datedTentative q = (companyTMT (Alt.twoPoints q.regime) q.net q.alternative).toNat := by
    have id := Alt.separate_two_percent (q.net:Int) q.alternative
    have pair : q.regime ∈ [CATax.bank,.financial] ↔ Alt.twoPoints q.regime := by
      simp [Alt.twoPoints, or_comm]
    simp only [datedTentative, pair]
    cases Alt.twoPoints q.regime <;> simp <;> omega
  rw [sep]
  by_cases hs : q.regime = .electingS <;>
    simp [stateCompany,hs,comparison,cTax,Alt.subjectToP,stateBase] <;> grind

def banking (kind : CATax) : CATentative := ⟨kind,110000,370000,11924,0⟩

def adjustments57 (x : List OldProperty × Nat) := Alt.statePreference x.1 x.2

theorem no_negative_offset (x : List OldProperty × Nat) (v : Nat) :
    some (adjustments57 x) = some v ↔
    v = (((x.1.filter (·.section1250cOnApril1_1970)).map
           (fun p => p.deductible-p.straightLine)).sum) := by
  have eq (ps : List OldProperty) : (ps.map Alt.oldExcess).sum =
      ((ps.filter (·.section1250cOnApril1_1970)).map (fun p => p.deductible-p.straightLine)).sum := by
    induction ps with
    | nil => rfl
    | cons p tail ih =>
      cases h : p.section1250cOnApril1_1970 <;> simp [h,Alt.oldExcess,ih]
  rw [Option.some.injEq,adjustments57,Alt.statePreference,eq]
  exact eq_comm

def noBond : List OldProperty × Nat := ([⟨true,110,60⟩,⟨true,10,80⟩,⟨false,600,0⟩],900)
end TaxLaw.MinimumLaw
