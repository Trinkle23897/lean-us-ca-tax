import TaxLaw.SimpleCafeteria
namespace TaxLaw.ExclusionLaw
open Lean
-- Officer, shareholder and compensation apply to the
-- individual or a covered spouse/dependent's relation.
structure PreferredEmployee where
 officerOrCoveredRelation : Bool
 highlyCompensatedOrCoveredRelation : Bool
 greatestVoteOrValueOrCoveredRelation : Nat
 wholeShare : Nat
 key416i1 : Bool
 deriving Repr,ToJson,FromJson
def preferred (x : PreferredEmployee) :=
 x.officerOrCoveredRelation || x.highlyCompensatedOrCoveredRelation ||
  20*x.greatestVoteOrValueOrCoveredRelation>x.wholeShare
structure MenuChoice where
 writtenForEmployeeParticipants : Bool
 choiceAtLeastTwoIncludingCashAndQualified : Bool
 deferred : Delayed
 participant : PreferredEmployee
 collectiveAgreementFoundBySecretary : Bool
 simple? : Option Simplicity
 safeguards : EqualTreatment
 otherwiseFavorsEligibility : Bool
 favorsQualifiedOrTotalBenefitsOrContributions : Bool
 qualifiedBenefitsKey : Nat
 qualifiedBenefitsEveryone : Nat
 taxableValueAvailable : Nat
 taxableYearContainingEndOfPlanYear : Nat
 deriving Repr, ToJson, FromJson

def qualifiesMenu (x : MenuChoice) :=
 x.writtenForEmployeeParticipants && x.choiceAtLeastTwoIncludingCashAndQualified &&
 (deferralException x.deferred).1 &&
 x.participant.wholeShare>0 && x.participant.greatestVoteOrValueOrCoveredRelation≤x.participant.wholeShare &&
 x.qualifiedBenefitsKey≤x.qualifiedBenefitsEveryone
def unequalBenefits (x : MenuChoice) :=
 let equal:=safeEqual x.safeguards
 (x.otherwiseFavorsEligibility && !equal.1) || (x.favorsQualifiedOrTotalBenefitsOrContributions && !equal.2)
def coveredMenu (x : MenuChoice) := x.collectiveAgreementFoundBySecretary || x.simple?.any simpleYear
def taxableChoice (x : MenuChoice) : Option (Option (Nat × Nat)) :=
 if !qualifiesMenu x then none
 else if coveredMenu x then some none
 else some (Fringe.receipt ⟨true,false,preferred x.participant,unequalBenefits x,x.participant.key416i1,
     x.qualifiedBenefitsKey,x.qualifiedBenefitsEveryone,x.taxableValueAvailable,x.taxableYearContainingEndOfPlanYear⟩)

def Favored (x : MenuChoice) : Prop :=
 let p:=x.participant
 let high:=p.officerOrCoveredRelation ∨ p.highlyCompensatedOrCoveredRelation ∨
     20*p.greatestVoteOrValueOrCoveredRelation>p.wholeShare
 let discrimination:=(x.otherwiseFavorsEligibility ∧ ¬EqualEligibility x.safeguards) ∨
       (x.favorsQualifiedOrTotalBenefitsOrContributions ∧ ¬EqualHealth x.safeguards)
 (p.key416i1 ∧ 4*x.qualifiedBenefitsKey>x.qualifiedBenefitsEveryone) ∨ high ∧ discrimination
def SuspendedSafeHarbor (x : MenuChoice) : Prop :=
 Favored x ∧ ¬x.collectiveAgreementFoundBySecretary ∧ ∀ s, x.simple?=some s → ¬EligibleForRelief s
theorem menu_discrimination (x : MenuChoice) :
 (preferred x.participant && unequalBenefits x ||
      x.participant.key416i1 && 4*x.qualifiedBenefitsKey>x.qualifiedBenefitsEveryone) ↔ Favored x := by
 have s := (separate_tests x.safeguards _).mp rfl
 simp [Favored,preferred,unequalBenefits,← s.1,← s.2];grind

-- Some none means no income merely from the choice in this
-- valid plan. None calls for separate tax analysis of the plan.
theorem payroll_year (x : MenuChoice) (v : Option (Nat × Nat)) :
 taxableChoice x=some v ↔ qualifiesMenu x ∧
 ((v=some (x.taxableYearContainingEndOfPlanYear,x.taxableValueAvailable) ∧ SuspendedSafeHarbor x) ∨
  (v=none ∧ ¬SuspendedSafeHarbor x)) := by
 have z : ¬coveredMenu x ↔ ¬x.collectiveAgreementFoundBySecretary ∧
   ∀ s, x.simple?=some s → ¬EligibleForRelief s := by
     have r (s) := (every_employee s _).mp rfl
     cases a : x.simple? <;> simp [coveredMenu,a,← r]
 simp [taxableChoice,SuspendedSafeHarbor,Fringe.receipt,Fringe.denied,← menu_discrimination]
 grind

def menuSample (keys : Nat) : MenuChoice :=
 ⟨true,true,.no,⟨false,false,500,10000,true⟩,false,none,medicalPlan 7499,
   false,true,keys,100000,1800,2025⟩
end TaxLaw.ExclusionLaw
