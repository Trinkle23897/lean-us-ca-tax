import TaxLaw.ReplacingTerminatedPlans
namespace TaxLaw.RetirementLaw
open Lean
/-- Ordinary C corporation with a taxable cash reversion.
    §61 includes the cash, §275(a)(6) disallows the federal tax
    deduction. The sponsor separately confirms §24271 inclusion,
    state timing under §24345 and full allocation. -/
structure SponsorReturn where
  companyBefore : Corp.Corporation2025
  termination : EmployeePlan.Termination
  inScopeNoExclusionsAllAllocationsConfirmed : Bool
  cashAndDirectTransferOnlySameInclusionBoth : Bool
  stateExciseDeductionDollarsAsDetermined : Option Nat
  deriving Repr, ToJson, FromJson

structure SponsorResult where
  transferredWithoutIncomeOrDeduction : Nat
  taxableCash : Nat
  federalExciseCents : Nat
  corporation : Corp.Both
  totalCents : Int
  deriving Repr, ToJson

def sponsorIncome (q : SponsorReturn) (d : Nat) : Corp.Corporation2025 :=
  let f := q.companyBefore
  {f with federalAdjustment := f.federalAdjustment + q.termination.netReversion
          stateAdjustmentBeforeSourcing := f.stateAdjustmentBeforeSourcing + q.termination.netReversion - d}

def sponsorScope (q : SponsorReturn) (eligible : Bool) (tax d : Nat) :=
  let t := q.termination
  q.inScopeNoExclusionsAllAllocationsConfirmed && q.cashAndDirectTransferOnlySameInclusionBoth &&
    !Corp.applicable q.companyBefore.us.group && q.companyBefore.us.retained.isNone &&
    q.companyBefore.state.solicitation.isNone &&
    (match q.companyBefore.state.apportionment with | .allHere => true | _ => false) &&
    t.netReversion + t.directReplacementBeforeReversion == t.maximumRevertible &&
    t.timelyAmendmentBenefitPV == 0 && t.proRataQualifiedBenefitPV == 0 &&
    (t.directReplacementBeforeReversion == 0 || eligible) && d ≤ (tax+50)/100

def sponsorTotal (x : SponsorReturn) (t : Nat) (c : Corp.Both) : SponsorResult :=
  ⟨x.termination.directReplacementBeforeReversion,x.termination.netReversion,t,c,100*c.netTax+t⟩

def sponsorBooks (x : SponsorReturn) : Except String SponsorResult :=
  match reversionTax x.termination,x.stateExciseDeductionDollarsAsDetermined with
  | some (ok,cents),some d =>
    if sponsorScope x ok cents d then
      (Corp.calculate (sponsorIncome x d)).map (sponsorTotal x cents)
    else .error "Use an ordinary all-California sponsor. Resolve nonqualifying transfers, other beneficiaries, sourcing and exclusions."
  | _,_ => .error "Determine the state deduction and its timing separately. Check counts and amount bases."

def CompanyPension (x : SponsorReturn) (v : SponsorResult) :=
  ∃ r d, reversionTax x.termination=some (r,v.federalExciseCents) ∧
     x.stateExciseDeductionDollarsAsDetermined=some d ∧ sponsorScope x r v.federalExciseCents d ∧
     Corp.calculate (sponsorIncome x d) = .ok v.corporation ∧
     v.taxableCash=x.termination.netReversion ∧
     v.taxableCash+v.transferredWithoutIncomeOrDeduction=x.termination.maximumRevertible ∧
     v.totalCents=100*v.corporation.netTax+v.federalExciseCents

theorem employer_receipt_once (x : SponsorReturn) (v : SponsorResult) :
    sponsorBooks x = .ok v ↔ CompanyPension x v := by
  have whole (a b c) (p : sponsorScope x a b c) :
      x.termination.netReversion+x.termination.directReplacementBeforeReversion=x.termination.maximumRevertible := by
    simp [sponsorScope] at p;grind
  constructor
  · unfold sponsorBooks
    intro h
    split at h <;> try contradiction
    next a b d ret paid =>
      split at h <;> try contradiction
      next pass =>
        cases g:Corp.calculate (sponsorIncome x d) <;> simp [g,Except.map] at h
        subst v
        exact ⟨a,d,ret,paid,pass,g,rfl,whole _ _ _ pass,rfl⟩
  · rintro ⟨a,d,ret,paid,ok,cash,income,balance,assessed⟩
    simp [sponsorBooks,ret,paid,ok,cash,Except.map]
    have w := whole _ _ _ ok
    cases v
    simp only [sponsorTotal,SponsorResult.mk.injEq] at *
    grind

/-- Illustrative 2025 corporate accounts superimposed on Rev. Rul.
    2003-85. In these examples the verified current-year state
    deduction for the excise is zero. -/
def sponsorM (transfer : Bool) : SponsorReturn :=
  let p := companyM 1000
  let t := if transfer then p else {p with directReplacementBeforeReversion := 0, netReversion := 60000}
  ⟨Cases.company,t,true,true,some 0⟩
end TaxLaw.RetirementLaw
