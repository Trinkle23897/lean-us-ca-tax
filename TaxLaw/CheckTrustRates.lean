import TaxLaw.EstateRateSchedule
import TaxLaw.CharitableRemainder
import TaxLaw.CheckAlternatives

namespace TaxLaw.CheckTrustRates
open Lean StatutoryCheck FiduciaryLaw

inductive Filer where
  | estate
  | taxableTrust (allIncomeRequired : Bool) (disability : Option TrustDisability)
  | sPortion | funeral | grantorPortion | taxExempt
  deriving Repr, ToJson, FromJson

structure Return where
  filer : Filer
  agi67e : Int
  tax17041 : Nat
  charge17560d1 : Nat
  charge17560e1 : Nat
  finalDistribution : Bool
  deriving Repr, ToJson, FromJson

def Return.allowances (x : Return) (k : TrustIncome.Kind) : ExemptionFacts :=
  ⟨k,x.agi67e,x.tax17041,x.charge17560d1 + x.charge17560e1,x.finalDistribution⟩

def Replaced (x : ExemptionFacts) (v : Reductions) : Prop :=
  FederalAllowance x.entity v.federalIncomeDeduction ∧ v.stateIncomeDeduction = 0 ∧
  ReplacingBothAllowances x v.stateCreditLimit ∧
  v.stateAllowed + x.charges17560de ≤ x.taxBeforeCredit ∧ v.stateAllowed ≤ v.stateCreditLimit ∧
  (v.stateAllowed + x.charges17560de = x.taxBeforeCredit ∨ v.stateAllowed = v.stateCreditLimit)

def insufficient : Outcome Reductions :=
  .needs "Check disability determinations and taxable amount available for the credit."

def relief (x : Return) (k : TrustIncome.Kind) :=
  liftAnswer (reductionsOnBoth (x.allowances k)) .ordinary insufficient

def ReliefDue (x : Return) (k : TrustIncome.Kind) := liftLaw (Replaced (x.allowances k)) .ordinary insufficient

theorem amounts (x : Return) (k v) : relief x k = v ↔ ReliefDue x k v :=
  lift_agrees _ _ _ _ v (state_replaces_deduction _)

def eligible (p : TrustDisability) : Prop :=
  p.nongrantor ∧ p.forSoleBenefitUnder1396p ∧ p.disabledAtCreation ∧
  p.ageAtCreation ≤ 64 ∧ false ∉ p.ssaFindingsForAllBeneficiariesAtClose

def incomplete (p : TrustDisability) :=
  !p.nongrantor || (disabilityStatus p && p.ssaFindingsForAllBeneficiariesAtClose.isEmpty)

/-- No disability record means an ordinary trust. A claim to qualify
    must give the year's SSA findings for the beneficiaries at closing. -/
def credit (x : Return) : Outcome Reductions :=
  match x.filer with
  | .estate => relief x .estate
  | .taxableTrust all none => relief x (.trust all false)
  | .taxableTrust all (some p) =>
    if incomplete p then insufficient else relief x (.trust all (disabilityStatus p))
  | .funeral | .sPortion => .special ⟨0,0,0,0⟩
  | .grantorPortion | .taxExempt => .outside

def Credit (x : Return) (v : Outcome Reductions) : Prop :=
  match x.filer with
  | .estate => ReliefDue x .estate v
  | .taxableTrust all none => ReliefDue x (.trust all false) v
  | .taxableTrust all (some p) =>
    (incomplete p ∧ v = insufficient) ∨ (¬incomplete p ∧
      ((eligible p ∧ ReliefDue x (.trust all true) v) ∨
       (¬eligible p ∧ ReliefDue x (.trust all false) v)))
  | .funeral | .sPortion => v = .special ⟨0,0,0,0⟩
  | .grantorPortion | .taxExempt => v = .outside

theorem credit_agrees (x : Return) (v) : credit x = v ↔ Credit x v := by
  cases t : x.filer
  case taxableTrust all d =>
    cases d
    · simpa [credit,Credit,t] using amounts x (.trust all false) v
    · rename_i p
      have h : disabilityStatus p ↔ eligible p := by
        simpa [eligible] using all_at_close p true
      simp only [credit,Credit,t,← amounts,← h]
      cases disabilityStatus p <;> grind
  all_goals simp [credit,Credit,t,← amounts,eq_comm]

def tested (agi : Int) : Return :=
  ⟨.taxableTrust false (some disabilityStart),agi,220,40,30,false⟩

theorem last_dollar_at_threshold :
    credit (tested 252203) = .ordinary ⟨5100,0,153,150⟩ ∧
    credit (tested 252204) = .ordinary ⟨5100,0,147,147⟩ := by decide +kernel

def allowances := rule Credit credit credit_agrees (tested 252204)

structure SIncome where
  esbt : Bool
  nonGrantorSPortion : Bool
  otherNetIncome : Nat
  shareNetIncome : Nat
  deriving Repr, ToJson, FromJson

def sTax (q : SIncome) : Outcome (Nat × Nat × Int) :=
  if q.esbt && q.nonGrantorSPortion then .special (sectionS (q.otherNetIncome,q.shareNetIncome))
  else .outside

def Highest (q : SIncome) (v : Outcome (Nat × Nat × Int)) :=
  ((¬q.esbt ∨ ¬q.nonGrantorSPortion) ∧ v = .outside) ∨
  (q.esbt ∧ q.nonGrantorSPortion ∧ ∃ y : Nat × Nat × Int, v = .special y ∧
    1000*y.1 ≤ 123*q.shareNetIncome+500 ∧ 123*q.shareNetIncome < 1000*y.1+500 ∧ y.2.1 = 0 ∧
    y.2.2 = ((q.otherNetIncome+q.shareNetIncome-1000000+50)/100 : Nat))

theorem esbt_agrees (q : SIncome) (v) : sTax q = v ↔ Highest q v := by
  have h := highest_rate_and_zero_credit (q.otherNetIncome,q.shareNetIncome)
  dsimp only at h
  simp only [sTax,Highest,← h,Option.some.injEq]
  grind

def electing := rule Highest sTax esbt_agrees ⟨true,true,980000,50000⟩

inductive Status where
  | annuity | unitrust | otherTrust (exempt17631 taxableButForIt : Bool)
  deriving Repr, ToJson, FromJson

structure Unrelated where
  category : Status
  net23732 : Int
  deriving Repr, ToJson, FromJson

inductive Tax where
  | inLieuOf664c2 (regular : Nat)
  | under17651 (regular : Nat)
  deriving Repr, ToJson, DecidableEq

def ubti (crtOnly : Bool) (q : Unrelated) : Outcome Tax :=
  let tax := TrustIncome.trustUBTI q.net23732.toNat
  match q.category with
  | .annuity | .unitrust => .special (.inLieuOf664c2 tax)
  | .otherTrust exempt chapter =>
    if !crtOnly && exempt && chapter then .ordinary (.under17651 tax) else .outside

def Amount (crtOnly : Bool) (q : Unrelated) (v : Outcome Tax) : Prop :=
  let tax := (California.schedule (California.bands .single) q.net23732.toNat).toNat
  match q.category with
  | .annuity | .unitrust => v = .special (.inLieuOf664c2 tax)
  | .otherTrust exempt chapter =>
    (¬crtOnly ∧ exempt ∧ chapter ∧ v = .ordinary (.under17651 tax)) ∨
    ((crtOnly ∨ ¬exempt ∨ ¬chapter) ∧ v = .outside)

theorem unrelated_agrees (crtOnly : Bool) (q : Unrelated) (v) :
    ubti crtOnly q = v ↔ Amount crtOnly q v := by
  cases t : q.category <;> simp [ubti,Amount,t,TrustIncome.trustUBTI] <;> grind

def unrelated (crtOnly : Bool) : Rule :=
  rule (Amount crtOnly) (ubti crtOnly) (unrelated_agrees crtOnly)
    ⟨if crtOnly then .unitrust else .otherTrust true true,10000⟩

end TaxLaw.CheckTrustRates
