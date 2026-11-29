import TaxLaw.UsingOwnerCredits
namespace TaxLaw.ExpenseLaw
open Lean
/-- FTB 3548 lines 9a, 9b. One current-year credit,
    no assignment or prior balance. California adjusts the
    deduction by the credit actually claimed. The federal
    adjustment uses the credit determined under §44. -/
structure AccessibleTrade where
  owner : SoleBusiness
  credit : Incentives.Access
  allCostsImmediatelyDeductible : Bool
  deriving Repr, ToJson, FromJson

def AccessibleTrade.cost (s : AccessibleTrade) :=
  (s.credit.annualCosts.map Incentives.AccessExpense.cost).sum

def AccessibleTrade.current (s : AccessibleTrade) (used : Nat) : AnnualBusiness :=
  let u := Incentives.earnedAccess false s.credit
  let c := Incentives.earnedAccess true s.credit
  ⟨s.cost-u,s.cost-used,u,c,.access⟩

def usableDoor (s : AccessibleTrade) :=
 s.allCostsImmediatelyDeductible && s.credit.businessTypeAggregationAndAllExpensesConfirmed &&
 s.owner.previousCACredit==0 && s.credit.annualCosts.all (fun c => match c.kind with
      | .barrier d => d.valid && d.stamp≤20251231
      | _ => true) &&
 max (s.current 0).usCredit (s.current 0).caCredit ≤ s.cost

/-- Start with the full claim. Each retry replaces its add-back
    with the claim on the computed 540. Return only a tax and
    a claim agreeing on both sides of the equation. -/
def acceptedClaim (s : AccessibleTrade) : Nat → Nat → Except String BusinessReport
 | 0,_ => .error "No consistent full-dollar add-back found on Form 3548."
 | n+1,used =>
   match jointOwner s.owner (s.current used) with
   | .error msg => .error msg
   | .ok a =>
      if a.californiaUsed=used then .ok a else acceptedClaim s n a.californiaUsed

def accessibleTrade (s : AccessibleTrade) :=
 if usableDoor s then
    let c := (s.current 0).caCredit
    acceptedClaim s (c+1) c
 else .error "Check ADA costs, valid dates, sole ownership and prior balances."

theorem reconciled_with_actual_claim (s : AccessibleTrade) (t : BusinessReport) (n start : Nat)
    (ok : acceptedClaim s n start = .ok t) :
    jointOwner s.owner (s.current t.californiaUsed)=.ok t := by
  induction n generalizing start with
  | zero => simp [acceptedClaim] at ok
  | succ n ih =>
    rw [acceptedClaim] at ok
    cases h : jointOwner s.owner (s.current start) with
    | error _ => simp [h] at ok
    | ok a =>
      by_cases yes : a.californiaUsed=start
      · simp [h,yes] at ok
        subst t
        simpa [yes] using h
      · exact ih _ (by simpa [h,yes] using ok)

theorem expense_adjusted_after_claim (s : AccessibleTrade) (v : BusinessReport)
    (ok : accessibleTrade s=.ok v) :
    let r := s.current v.californiaUsed
    r.usCredit+r.usExpense=s.cost ∧ v.californiaUsed+r.caExpense=s.cost ∧
    ∃ f g pre, BookOnForms (formedBook f v.owner g (soleBook s.owner r)) v.owner ∧
               AccountedFor s.owner r pre v := by
  by_cases yes : usableDoor s
  · simp only [accessibleTrade,yes,ite_true] at ok
    obtain ⟨f,g,p,_,_,book,used⟩ :=
      owner_credit_on_both_forms _ _ _ (reconciled_with_actual_claim _ _ _ _ ok)
    have lim := used.2.1
    simp [usableDoor,AccessibleTrade.current] at yes lim
    have bound := of_decide_eq_true yes.2
    refine ⟨?_,?_,f,g,p,book,used⟩ <;> simp [AccessibleTrade.current] <;> omega
  · simp [accessibleTrade,yes] at ok

def shopAccess (profit : Nat) (opened := 5) : AccessibleTrade :=
  ⟨⟨235000,profit,0,true⟩,(doorway opened 30).plan,true⟩
end TaxLaw.ExpenseLaw
