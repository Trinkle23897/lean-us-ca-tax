import TaxLaw.AgreeingBases
namespace TaxLaw.OrdinaryBase
open Lean
open TaxCode.Individual
-- Before 2018 this helper represents the full statutory phase
-- without special transitional relief. Indexing and the applicable
-- former §68(b) threshold must be determined under that year's law.
def phase151 (separate : Bool) (agi threshold : Int) :=
  let band := if separate then 1250 else 2500
  min 100 (2*((max 0 (agi-threshold)+band-1)/band))
def ordinary100 (year amount : Nat) (claimedByOther entitled suppliedTIN separate : Bool)
    (agi threshold : Int) :=
  if !entitled || !suppliedTIN || claimedByOther || year > 2017 then 0
  else (amount:Int)*(100-phase151 separate agi threshold)
def unrounded1988 (calendarYear bpOver1988 : Nat) :=
  if calendarYear > 1989 then 2000*(10000+bpOver1988) else 2000*10000

def inPlaceOfJoint (married joint : Bool) (spouseGross : Nat) (dependent : Bool) :=
  married && !joint && spouseGross == 0 && !dependent
def entitlement (self spouse dependent properTIN : Bool) :=
  properTIN && (self || spouse || dependent)
theorem separate_entitlement (g : Nat) (c self dep id : Bool) :
    (inPlaceOfJoint true false g c ↔ g = 0 ∧ c = false) ∧
    inPlaceOfJoint true true g c = false ∧
    (entitlement self (inPlaceOfJoint true false g c) dep id → id) := by
  simp [inPlaceOfJoint,entitlement]; grind
theorem deduction_and_status (y n : Nat) (d t i f : Bool) (a k : Int) :
    (2017 < y → ordinary100 y n d t i f a k = 0) ∧
    (d → ordinary100 y n d t i f a k = 0) ∧
    0 ≤ phase151 f a k ∧ phase151 f a k ≤ 100 ∧
    phase151 f (k+1) k = 2 ∧
    (unrounded1988 1990 n = 20000000+2000*n) := by
  cases f <;> simp [ordinary100,phase151,unrounded1988] <;> grind

def seniorWindow (year : Nat) (h : Household) (f : B.Facts) (agi : Int) (e911 e931 e933 : Nat) :=
  if 2025 ≤ year ∧ year ≤ 2028 then B.seniorDeduction h (agi+e911+e931+e933) f else 0
def effectiveSSN24 (workValid issuedStrictlyBeforeIncludingExtension appearsOnReturn : Bool) :=
  workValid && issuedStrictlyBeforeIncludingExtension && appearsOnReturn

theorem senior_person (f : Filing) (m : Int) :
    0 ≤ B.seniorPerPerson f m ∧ B.seniorPerPerson f m ≤ 6000 ∧
    (m ≤ B.seniorThreshold f → B.seniorPerPerson f m = 6000) ∧
    (m ≥ B.seniorThreshold f + 100000 → B.seniorPerPerson f m = 0) := by
  simp only [B.seniorPerPerson,roundDollar]; omega

theorem each_joint_ssn (a b : Person) (h : Household) (m : Int) (f : B.Facts)
    (ha : a.age ≥ 65) (hb : b.age ≥ 65) :
    let j := {h with head := a, spouse := some b, filing := .mfj}
    seniorWindow 2025 j f m 0 0 0 =
      (if f.headSsn then B.seniorPerPerson .mfj m else 0) +
      (if f.spouseSsn then B.seniorPerPerson .mfj m else 0) ∧
    seniorWindow 2029 j f m 0 0 0 = 0 ∧
    seniorWindow 2025 {h with filing := .mfs} f m 0 0 0 = 0 := by
  simp [seniorWindow,B.seniorDeduction,B.seniorCount,ha,hb]
  cases f.headSsn <;> cases f.spouseSsn <;> simp <;> omega
end TaxLaw.OrdinaryBase
