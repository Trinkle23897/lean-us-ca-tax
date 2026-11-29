import TaxLaw.DependentCases
namespace TaxLaw.OrdinaryBase
open Lean
open PersonalCredit Lists
structure SpousalPayment where
  cash : Bool
  forSpouseUnder121d3CInstrument : Bool
  legallySeparatedUnderDecree : Bool
  sameHouseholdWhenPaid : Bool
  liabilityAfterDeathIncludingSubstitute : Bool
  deriving Repr,ToJson,FromJson
def validHouseholds (a : SpousalPayment) :=
  !a.legallySeparatedUnderDecree || !a.sameHouseholdWhenPaid
def alimony152 (a : SpousalPayment) :=
  a.cash && a.forSpouseUnder121d3CInstrument && validHouseholds a &&
    !a.liabilityAfterDeathIncludingSubstitute
def paidForSupport (a : SpousalPayment) (amountOtherwiseProved : Nat) :=
  if alimony152 a then 0 else amountOtherwiseProved
def attributedSupport (remarried parentOfChild : Bool) (paidByParent paidByNewSpouse : Nat) :=
  paidByParent + (if remarried && parentOfChild then paidByNewSpouse else 0)

theorem alimony_tests (x : SpousalPayment) (cash : x.cash) :
    Lists.read (.logic .allOf) [61,62,63] (evidenceFor [(61,x.forSpouseUnder121d3CInstrument),
      (62,validHouseholds x),(63,!x.liabilityAfterDeathIncludingSubstitute)]) =
      .resolved (.test (.condition (alimony152 x))) := by
  evaluate_group; simp [alimony152,cash,Bool.and_assoc]

theorem parental_sources (x : SpousalPayment) (a b p : Nat) (no : alimony152 x) :
    attributedSupport true true (a+paidForSupport x p) b = a+b ∧
    attributedSupport true false a b = a := by simp [paidForSupport,no,attributedSupport]

def noMajority (s : Shares) := 2*s.mine ≤ s.total && s.others.all (fun c => 2*c.support ≤ s.total)
def waivers152 (s : Shares) := s.others.all (fun c =>
    !c.couldOtherwiseClaim || 10*c.support ≤ s.total || c.writtenWaiver)
theorem support_agreement (s : Shares) (h : fullSupport s) :
    Lists.read (.logic .allOf) [47,48,49,50] (evidenceFor
      [(47,noMajority s),(48,2*groupTotal s>s.total),(49,10*s.mine>s.total),(50,waivers152 s)]) =
      .resolved (.test (.condition (multiple s))) := by
  evaluate_group
  apply Bool.eq_iff_iff.mpr
  simp [multiple,h,noMajority,waivers152,otherSafe]; grind

theorem shared_majority (s : Shares) (yes : multiple s) :
    0 < s.mine ∧ ∃ other ∈ s.others, other.couldOtherwiseClaim ∧ 0 < other.support := by
  have key (xs : List Contributor) :
      0 < ((xs.filter (·.couldOtherwiseClaim)).map (·.support)).sum →
      ∃ c ∈ xs, c.couldOtherwiseClaim ∧ 0 < c.support := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      cases h : a.couldOtherwiseClaim <;> simp [h] <;> grind
  simp [multiple,groupTotal] at yes
  exact ⟨by omega, key s.others (by omega)⟩
end TaxLaw.OrdinaryBase
