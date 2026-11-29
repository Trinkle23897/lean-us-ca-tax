import TaxLaw.EstateReferencesAsPrinted
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Use the same simple/complex classification for the trust
    deduction and the recipient inclusion. -/
def samePayout (x : InterestReturn) (t : Transfer) :=
  let a := flowLedger false x t.choice
  let s := t.us.classifiedSimple
  Gives (if s then .simpleDNI else .tierDNI) (.payout a) (.payout t.us.passed) ∧
    Gives (if s then .simpleIn else .tierIn) (.payout a) (.payout t.us.passed)

def allInterestEntries (x : InterestReturn) (t : Transfer) :=
   Gives .special (.sixtyFive (electionFrom x)) (.sixtyFive t.choice) ∧
   Gives .election (.sixtyFive (electionFrom x)) (.sixtyFive t.choice) ∧
   Gives .flow (.transfer x) (.transfer t) ∧ samePayout x t

theorem matching_income_tax_readings (x : InterestReturn) (v : BothReturns) :
    beneficiaryTax x=.ok v ↔ Posted x v ∧ allInterestEntries x v.distribution := by
  rw [both_returns_include_distribution]
  refine ⟨fun post => ⟨post,?_⟩,And.left⟩
  have e := (limit_for_both_years ..).mpr post.1.1
  have k := (applied_to_both_k1 ..).mpr post.1
  have u := (receivable_has_priority ..).mpr post.1.2.1.2.1
  refine ⟨(entered ..).mpr (liftRule .sixtyFive e),(entered ..).mpr (liftRule .sixtyFive e),
     (entered ..).mpr (liftRule .transfer k),?_⟩
  unfold samePayout
  dsimp only
  cases h : v.distribution.us.classifiedSimple <;> rw [h] at u <;>
    exact ⟨(entered ..).mpr (liftRule .payout u),(entered ..).mpr (liftRule .payout u)⟩

def exemptionFrom (x : InterestReturn) (t : Transfer) : ExemptionFacts :=
  ⟨x.account,t.retained.adjusted67e,
     (California.schedule (California.bands .single) t.ca.taxableRetained).toNat,0,false⟩

def taxesAfterK1 (x : InterestReturn) (t : Transfer) : Reductions :=
  ⟨TrustIncome.individualDeduction x.account,0,
     TrustIncome.credit x.account t.retained.adjusted67e false,t.retained.stateCredit⟩

def BothExemptions (x : InterestReturn) (t : Transfer) :=
  let credit := taxesAfterK1 x t
  let q := exemptionFrom x t
  q.federalAGI67e + credit.federalIncomeDeduction = t.us.taxableRetained ∧
  Gives .exemption (.allowances q) (.allowances credit) ∧
  Gives .stateDeduction (.allowances q) (.allowances credit) ∧
  Gives .credit (.allowances q) (.allowances credit)

theorem use_federal_agi (x : InterestReturn) (v : BothReturns) (ok : beneficiaryTax x=.ok v) :
    BothExemptions x v.distribution := by
  have k := ((both_returns_include_distribution x v).mp ok).1.2.2.2
  have f : reductionsOnBoth (exemptionFrom x v.distribution) = some (taxesAfterK1 x v.distribution) := by
    simp [exemptionFrom,reductionsOnBoth,taxesAfterK1,←k,TrustIncome.interestTax,Nat.min_comm]
  refine ⟨?_,(entered ..).mpr (liftRule .allowances f),
    (entered ..).mpr (liftRule .allowances f),(entered ..).mpr (liftRule .allowances f)⟩
  simp [exemptionFrom,taxesAfterK1,←k,TrustIncome.interestTax]

theorem owner_or_powerholder (x : TwoPersons) (v : OwnerBills) (ok : grantorAndHolder x=.ok v) :
  PaidOnce x v ∧ Gives .attributed (.split x.powers) (.split v.portions) ∧
  Gives .recover (.split x.powers) (.split v.portions) ∧
  Gives .holder (.split x.powers) (.split v.portions) := by
  have d := only_remainder_stays_in_trust _ _ ok
  have t := (grantor_takes_precedence ..).mpr d.2.1
  exact ⟨d,(entered ..).mpr (liftRule .split t),(entered ..).mpr (liftRule .split t),
         (entered ..).mpr (liftRule .split t)⟩
end TaxLaw.FiduciaryLaw
