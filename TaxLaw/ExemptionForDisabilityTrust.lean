import TaxLaw.WhichFiduciariesReside
namespace TaxLaw.FiduciaryLaw
open Lean
/-- §642(b)(2)(C). SSA determinations concern disability for at
    least part of the year. A reversion possible only after the
    trust has no disabled beneficiaries does not add a beneficiary. -/
structure TrustDisability where
  nongrantor : Bool
  forSoleBenefitUnder1396p : Bool
  disabledAtCreation : Bool
  ageAtCreation : Nat
  ssaFindingsForAllBeneficiariesAtClose : List Bool
  mayRevertToNondisabledAfterwards : Bool
  deriving Repr, ToJson, FromJson

def disabilityStatus (p : TrustDisability) :=
  p.nongrantor && p.forSoleBenefitUnder1396p && p.disabledAtCreation && p.ageAtCreation<65 &&
  p.ssaFindingsForAllBeneficiariesAtClose.all id

theorem all_at_close (p : TrustDisability) (v : Bool) :
    some (disabilityStatus p)=some v ↔
    (v ↔ p.nongrantor ∧ p.forSoleBenefitUnder1396p ∧ p.disabledAtCreation ∧
      p.ageAtCreation ≤ 64 ∧ false ∉ p.ssaFindingsForAllBeneficiariesAtClose) := by
  have all (b : List Bool) : b.all id ↔ false ∉ b := by
    simp only [List.all_eq_true,id_eq];grind
  cases v <;> simp [disabilityStatus,all] <;> grind

def disabilityStart : TrustDisability := ⟨true,true,true,64,[true],true⟩

/-- Indexing under §17054.1 for 2025. The first dollar beyond
    each completed interval removes another $6 from this credit. -/
def DisabilityBand (a : Int) (v : Nat) :=
 (a≤252203 ∧ v=153) ∨ (314703<a ∧ v=0) ∨
   ∃ m : Nat, 0<m ∧ m≤25 ∧ v+6*m=153 ∧
      252203+2500*((m:Int)-1) < a ∧ a ≤ 252203+2500*(m:Int)

theorem disability_phaseout (agi : Int) (n : Nat) :
    some (California.Fiduciary.disabilityCredit agi).toNat=some n ↔ DisabilityBand agi n := by
  have e : California.Fiduciary.disabilityCredit agi =
            max 0 (153-6*((max 0 (agi-252203)+2499)/2500)) := by
    simp [California.Fiduciary.disabilityCredit,California.exemption,California.personUnits,
          California.threshold,California.pos]
    omega
  rw [e]
  simp only [Option.some.injEq, DisabilityBand]
  constructor
  · intro h
    by_cases k : agi≤252203
    · left;omega
    by_cases z : 314703<agi
    · right;left;omega
    right;right
    refine ⟨((agi-252203+2499)/2500).toNat,?_⟩
    omega
  · rintro (l | r | ⟨m,h⟩) <;> omega
end TaxLaw.FiduciaryLaw
