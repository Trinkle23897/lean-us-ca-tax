import TaxLaw.IndividualOfAnSCompany
namespace TaxLaw.SubSLaw
open Lean
/-- Peak amounts across all days of the taxable year. Supply separate
    exact denominators after §318(a) attribution. -/
structure Holding where
 shares : Nat
 issued : Nat
 votes : Nat
 totalVotes : Nat
 group318AndPeakVerified : Bool
 deriving Repr,FromJson,ToJson
def benefits (ca : Bool) (x : Holding) : Option (Bool × Bool × Bool) :=
 if x.group318AndPeakVerified && x.shares≤x.issued && x.votes≤x.totalVotes && 0<x.issued then
   some (true,50*x.shares>x.issued || 50*x.votes>x.totalVotes,ca)
 else none
theorem any_day_counts (ca : Bool) (x : Holding) (v : Bool × Bool × Bool) :
 benefits ca x=some v ↔
 x.group318AndPeakVerified ∧ x.shares≤x.issued ∧ x.votes≤x.totalVotes ∧ 0<x.issued ∧
 v.1 ∧ (v.2.1=true ↔ 100*x.shares>2*x.issued ∨ 100*x.votes>2*x.totalVotes) ∧ v.2.2=ca := by
 rcases v with ⟨a,b,c⟩
 have alt (n m : Nat) : 2*n < 100*m ↔ n < 50*m := by omega
 unfold benefits
 split <;>cases b <;>simp_all <;>grind
def finalShares (n : Nat) : Holding := ⟨2,100,n,100000,true⟩
structure Foreign where
 subchapterNPart : Nat
 subpart : String
 section904f : Bool
 madeOrEndedElection : Bool
 deriving Repr,FromJson,ToJson
def abroad (ca : Bool) (x : Foreign) :=
 let a:SmallFirm.ForeignEffects:=⟨x.subchapterNPart,x.subpart,x.section904f,x.madeOrEndedElection⟩
 (!ca && SmallFirm.partnershipTreatment a,!ca && x.section904f && x.madeOrEndedElection)
theorem partnership_or_disposition (ca : Bool) (x : Foreign) (v : Bool × Bool) :
 some (abroad ca x)=some v ↔
 (v.1=true ↔ ¬ca ∧ (x.subchapterNPart=5 ∨ (x.subchapterNPart=3 ∧ (x.subpart="A" ∨ x.subpart="F")))) ∧
 (v.2=true ↔ ¬ca ∧ x.section904f ∧ x.madeOrEndedElection) := by
 rcases v with ⟨a,b⟩
 simp [abroad,SmallFirm.partnershipTreatment];grind
def outbound : Foreign := ⟨3,"F",true,true⟩
structure YearClose where
 last : California.Date
 shareholderDelayOnly : Bool
 otherBusinessPurposeAccepted : Option Bool
 deriving Repr,FromJson,ToJson
def acceptable (x : YearClose) :=
 if !x.last.valid then none else
 if x.last.month==12 && x.last.day==31 then some true
 else if x.shareholderDelayOnly then some false else x.otherBusinessPurposeAccepted
theorem deferral_insufficient (x : YearClose) (v : Bool) :
 acceptable x=some v ↔ x.last.valid ∧
 ((x.last.month=12 ∧ x.last.day=31 ∧ v) ∨
 ((x.last.month≠12 ∨ x.last.day≠31) ∧
 ((x.shareholderDelayOnly ∧ ¬v) ∨ (¬x.shareholderDelayOnly ∧ x.otherBusinessPurposeAccepted=some v)))) := by
 simp [acceptable];grind
def juneYear (delay : Bool) : YearClose := ⟨⟨2025,6,30⟩,delay,none⟩
end TaxLaw.SubSLaw
