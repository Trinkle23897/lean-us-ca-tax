import TaxLaw.SellingToWorkerPlans
namespace TaxLaw.RetirementLaw
open Lean
/-- One date and person. Group closure, §318 as modified and
    unallocated shares must already be determined. With synthetic equity
    the regulations may use a different denominator for each test. -/
structure STest where
  individual : Nat
  ofIndividualTest : Nat
  family : Nat
  ofFamilyTest : Nat
  familyOf20PercentHolderWithDeemedShares : Bool
  distinctOwnedByDisqualified : Nat
  ofOutstanding : Nat
  deriving Repr, ToJson, FromJson

def personS (t : STest) :=
  (t.ofIndividualTest>0 && t.ofIndividualTest≤10*t.individual) ||
  (t.ofFamilyTest>0 && t.ofFamilyTest≤5*t.family) ||
  t.familyOf20PercentHolderWithDeemedShares

structure ShareReview where
  planHoldsS : Bool
  plain : STest
  expanded : STest
  disqualifiedPersonByRegulation : Bool
  restrictedYearByRegulationOrOtherDate : Bool
  deriving Repr, ToJson, FromJson

def sCounts (t : STest) :=
  t.individual ≤ t.ofIndividualTest && t.family ≤ t.ofFamilyTest &&
    t.distinctOwnedByDisqualified ≤ t.ofOutstanding

def sYear (h : Bool) (t : STest) :=
  EmployeePlan.nonallocationS h t.distinctOwnedByDisqualified t.ofOutstanding

def ownershipReview (q : ShareReview) : Option (Bool × Bool) :=
  if sCounts q.plain && sCounts q.expanded then
    some (personS q.plain || personS q.expanded || q.disqualifiedPersonByRegulation,
          sYear q.planHoldsS q.plain || sYear q.planHoldsS q.expanded ||
          q.restrictedYearByRegulationOrOtherDate)
  else none

def SubjectToRestriction (t : STest) :=
  (0<t.ofIndividualTest ∧ t.ofIndividualTest ≤ 10*t.individual) ∨
  (0<t.ofFamilyTest ∧ t.ofFamilyTest ≤ 5*t.family) ∨
  t.familyOf20PercentHolderWithDeemedShares

def HalfStock (t : STest) :=
  t.ofOutstanding > 0 ∧ 2*t.distinctOwnedByDisqualified ≥ t.ofOutstanding

theorem synthetic_cannot_cure (q : ShareReview) (v : Bool × Bool) :
    ownershipReview q=some v ↔ sCounts q.plain ∧ sCounts q.expanded ∧
    (v.1 ↔ SubjectToRestriction q.plain ∨ SubjectToRestriction q.expanded ∨
             q.disqualifiedPersonByRegulation) ∧
    (v.2 ↔ (q.planHoldsS ∧ (HalfStock q.plain ∨ HalfStock q.expanded)) ∨
             q.restrictedYearByRegulationOrOtherDate) := by
  have who (t : STest) : personS t ↔ SubjectToRestriction t := by
    simp [personS,SubjectToRestriction,or_assoc]
  have whenS (t : STest) : sYear q.planHoldsS t ↔ q.planHoldsS ∧ HalfStock t := by
    simp [sYear,EmployeePlan.nonallocationS,HalfStock,and_assoc]
  have pair (a b : Bool) : some (a,b) = some v ↔ (v.1 ↔ a) ∧ (v.2 ↔ b) := by
    cases v; simp;grind
  unfold ownershipReview
  split <;> simp [pair,who,whenS] <;> grind

/-- Once per S corporation and plan. Use the combined dollar bases
    for ALL disqualified persons. Exclude synthetic shares from the
    ordinary share base to the extent the applicable rules require. -/
structure BadSYear where
  prohibitedYear : Bool
  first : Bool
  violatingAllocated : Nat
  disqualifiedTotalDeemed : Nat
  disqualifiedSynthetic : Nat
  deriving Repr, ToJson, FromJson

def sAmount (q : BadSYear) :=
  (if q.prohibitedYear then q.violatingAllocated else 0,
   EmployeePlan.equityTaxCents q.prohibitedYear q.first q.violatingAllocated
         q.disqualifiedTotalDeemed q.disqualifiedSynthetic)

theorem first_year_and_synthetic (q : BadSYear) (v : Nat × Nat) :
    some (sAmount q)=some v ↔
      (¬q.prohibitedYear ∧ v=(0,0)) ∨
      (q.prohibitedYear ∧ v.1=q.violatingAllocated ∧
        (q.first → v.2=50*q.disqualifiedTotalDeemed + 50*q.disqualifiedSynthetic) ∧
        (¬q.first → v.2=50*v.1+50*q.disqualifiedSynthetic)) := by
  cases v
  simp [sAmount,EmployeePlan.equityTaxCents];grind

def dilution : ShareReview :=
  ⟨true,⟨10,100,19,100,false,50,100⟩,⟨10,101,19,101,false,50,101⟩,false,false⟩
end TaxLaw.RetirementLaw
