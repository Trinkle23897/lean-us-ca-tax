import TaxLaw.TaxPaidByPlanRecipient
namespace TaxLaw.RetirementLaw
open Lean
/-- The disallowed amount is attributable to the named *former*
    provision. It is separated from any federal basis already recovered.
    For IRA lots year identifies the taxable year by its beginning.
    For employee trusts and annuities it is the contribution year. -/
inductive CostRule where
  | trust | annuity | ira
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Former where
  | self17503 | self17513 | self17524 | ira17272a | ira17272e | ira17272g | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ContributionCost where
  plan : CostRule
  year : Nat
  disallowedBy : Former
  amountDisallowed : Nat
  deriving Repr, ToJson, FromJson

def before1987 (r : CostRule) (c : ContributionCost) :=
  c.plan == r && c.year < 1987 && match r with
  | .ira => c.year ≥ 1982 && [Former.ira17272a,.ira17272e,.ira17272g].contains c.disallowedBy
  | .annuity | .trust => [Former.self17503,.self17513,.self17524].contains c.disallowedBy

def CostAllowed (r : CostRule) (c : ContributionCost) :=
  r = c.plan ∧ c.year ≤ 1986 ∧
  ((r ∈ [CostRule.trust,.annuity] ∧ c.disallowedBy ∈ [Former.self17503,.self17513,.self17524]) ∨
   (r = .ira ∧ 1982 ≤ c.year ∧ c.disallowedBy ∈ [Former.ira17272a,.ira17272e,.ira17272g]))

def basisIncrement (r : CostRule) (c : ContributionCost) :=
  if before1987 r c then c.amountDisallowed else 0

theorem allowed_by_named_former_law (r : CostRule) (c : ContributionCost) (v : Nat) :
    some (basisIncrement r c) = some v ↔
      (CostAllowed r c ∧ v = c.amountDisallowed) ∨ (¬CostAllowed r c ∧ v = 0) := by
  have eligible : before1987 r c ↔ CostAllowed r c := by
    cases r <;> simp [before1987,CostAllowed] <;> grind
  simp only [basisIncrement,Option.some.injEq]
  grind

structure Unreturned where
  lots : List ContributionCost
  federallyIncludible : Nat
  priorReductions : Nat
  onePlanAndExtraOnly : Bool
  deriving Repr, ToJson, FromJson

deriving instance FromJson for Pension.Recovery
def originalCost (r : CostRule) (p : Unreturned) := (p.lots.map (basisIncrement r)).sum

def extraBalance (r : CostRule) (p : Unreturned) : Option Pension.Recovery :=
  let cost := originalCost r p
  if !p.onePlanAndExtraOnly || cost < p.priorReductions then none
  else some (Pension.recover p.federallyIncludible (cost-p.priorReductions))

def Restored (r : CostRule) (p : Unreturned) (a : Pension.Recovery) :=
  p.onePlanAndExtraOnly ∧ a.used + a.included = p.federallyIncludible ∧
  a.used+a.balance+p.priorReductions = originalCost r p ∧ (a.balance = 0 ∨ a.included = 0)

theorem exhaust_cost_or_income (r : CostRule) (p : Unreturned) (a : Pension.Recovery) :
    extraBalance r p = some a ↔ Restored r p a := by
  cases a
  simp [Restored,extraBalance,Pension.recover]
  grind

def oldCost (r : CostRule) (y : Nat) : ContributionCost :=
  ⟨r,y,if r == .ira then .ira17272a else .self17503,5000⟩
def oldAccount (r : CostRule) : Unreturned :=
  ⟨[oldCost r 1986,oldCost r 1987],80000,1000,true⟩

/-- Link the grant of state cost and its recovery under §17085
    to box 2a before the choice of an averaging schedule. -/
def inheritedBasis (e : PensionMethod) : Unreturned :=
  {(oldAccount .trust) with federallyIncludible := (inheritedCash e).us.boxes.taxableWithoutNUA}

theorem old_basis_in_each_comparison (e : PensionMethod) :
    ((extraBalance .trust (inheritedBasis e)).map Pension.Recovery.included) =
      some (inheritedCash e).state.boxes.taxableWithoutNUA := by
  change ((extraBalance .trust (oldAccount .trust)).map Pension.Recovery.included) = some 76000
  decide +kernel
end TaxLaw.RetirementLaw
