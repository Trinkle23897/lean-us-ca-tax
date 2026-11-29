import TaxLaw.IsAnEmployee
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (System)
structure Bargain where
  bonaFideAgreement : Bool
  bonaFideRepresentationOtherRules : Bool
  numberOfEmployers : Nat
  /-- Each representative organization counts members once. The
      numerator is employee members who are owners, officers or executives. -/
  composition : List (Nat × Nat)
  deriving Repr,ToJson,FromJson
def permittedAgreement (p : Bargain) : Option Bool :=
  if !p.composition.all (fun a => a.1≤a.2 && a.2>0) then none
  else some (p.bonaFideAgreement && p.bonaFideRepresentationOtherRules &&
    p.numberOfEmployers>0 && p.composition.all (fun a => 2*a.1≤a.2))
theorem all_representatives (p : Bargain) (v : Bool) :
 permittedAgreement p=some v ↔
  (∀ a∈p.composition, a.1≤a.2 ∧ a.2≠0) ∧
  (v=true ↔ p.bonaFideAgreement ∧ p.bonaFideRepresentationOtherRules ∧ p.numberOfEmployers≥1 ∧
      ¬∃ a∈p.composition,2*a.1>a.2) := by
 have ok : p.composition.all (fun a => a.1≤a.2 && a.2>0)=true ↔
           ∀ a∈p.composition,a.1≤a.2 ∧ a.2≠0 := by simp [Nat.pos_iff_ne_zero]
 have notOut : p.composition.all (fun a => 2*a.1≤a.2)=true ↔
           ¬∃ a∈p.composition,2*a.1>a.2 := by simp
 rw [←ok,←notOut]
 unfold permittedAgreement
 by_cases h : p.composition.all (fun a => a.1≤a.2 && a.2>0)
 · simp only [h,Bool.not_true, Bool.false_eq_true,ite_false,true_and,Option.some.injEq]
   rw [Bool.eq_iff_iff]
   simp only [Bool.and_eq_true,decide_eq_true_eq, and_assoc]; exact iff_comm
 · rw [Bool.eq_false_iff.mpr h];simp
structure Association where
  otherwiseChurchConventionOrAssociation : Bool
  membershipIncludesIndividualsAlongsideChurches : Bool
  individualsMayVote : Bool
  deriving Repr,ToJson,FromJson
inductive UnitOfLaw where
  | title26 | personalPart | corporatePart
  deriving Repr,ToJson,FromJson,DecidableEq
def preserved (j : UnitOfLaw) (p : Association) :=
 if p.otherwiseChurchConventionOrAssociation &&
   (p.membershipIncludesIndividualsAlongsideChurches || p.individualsMayVote) then some j else none
theorem alone_cannot_disqualify (j : UnitOfLaw) (p : Association) (v : UnitOfLaw) :
    preserved j p=some v ↔ v=j ∧ p.otherwiseChurchConventionOrAssociation ∧
       (p.membershipIncludesIndividualsAlongsideChurches ∨ p.individualsMayVote) := by
 simp [preserved];grind

inductive Office where
 | legislativeSenatorRepresentativeDelegateOrResidentCommissioner
 | otherFederalOfficerOrEmployee | privateCitizen
 deriving Repr,DecidableEq,ToJson,FromJson
structure CharityPayment where
  office : Office
  payableButForApplicable13143b : Bool
  paidInsteadOnBehalfTo170cDonee : Bool
  amount : Nat
  deriving Repr,ToJson,FromJson
/-- §7701(k) concerns nonreceipt and nondeduction for all federal,
    state and local tax purposes. Compliance with the ethics statute,
    as applied to this office, is a separate determination. -/
def unreceived (x : CharityPayment) : Option (Nat × Nat) :=
 if x.office != .privateCitizen && x.payableButForApplicable13143b && x.paidInsteadOnBehalfTo170cDonee
 then some (0,0) else none
theorem no_receipt_no_deduction (x : CharityPayment) (v : Nat × Nat) :
 unreceived x=some v ↔ x.office≠.privateCitizen ∧ x.payableButForApplicable13143b ∧
    x.paidInsteadOnBehalfTo170cDonee ∧ v.1=0 ∧ v.2=0 := by
 cases v;simp [unreceived];grind
end TaxLaw.DefinitionLaw
