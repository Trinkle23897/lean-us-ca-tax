import TaxLaw.InterestOnThreeReturns
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Tax of two taxpayers shown separately. combined is their sum;
    it does not allow offsetting a liability against the other's tax. -/
structure BothReturns where
  distribution : Transfer
  beneficiary : Personal.Output
  combined : Int
  deriving Repr, ToJson

def combinedTax (k : Transfer) (r : Personal.Output) : Int :=
  r.netTax + k.retained.federal + k.retained.stateTax

def beneficiaryTax (x : InterestReturn) : Except String BothReturns :=
  match transfer x with
  | none => .error "Check the beneficiaries, California source, DNI and the amount and date of the 65-day election."
  | some k =>
    match Personal.calculate (receiver x k) with
    | .error err => .error err
    | .ok r =>
      if receivedInFull x k r then .ok ⟨k,r,combinedTax k r⟩
      else .error "Portfolio interest does not reconcile on both K-1s and the beneficiary's returns."

def Posted (x : InterestReturn) (v : BothReturns) :=
  CouponBalance x v.distribution ∧
  Personal.calculate (receiver x v.distribution) = .ok v.beneficiary ∧
  receivedInFull x v.distribution v.beneficiary ∧
  v.combined = v.beneficiary.federal.line.netTax + v.beneficiary.california.netTax +
    v.distribution.retained.federal + v.distribution.retained.stateTax

theorem both_returns_include_distribution (x : InterestReturn) (v : BothReturns) :
    beneficiaryTax x = .ok v ↔ Posted x v := by
  have total (i : Personal.Input) (r : Personal.Output) (h : Personal.calculate i = .ok r) :
      r.netTax = r.federal.line.netTax + r.california.netTax := by
    obtain ⟨_,_,rfl⟩ := Personal.selected_return _ _ h
    rfl
  obtain ⟨k,r,t⟩ := v
  simp only [beneficiaryTax, Posted, ←applied_to_both_k1]
  cases e : transfer x with
  | none => simp
  | some p =>
    by_cases eq : p=k
    · subst p
      cases a : Personal.calculate (receiver x k) with
      | error err => simp [a]
      | ok s =>
        by_cases yes : receivedInFull x k s <;> simp [a,yes,combinedTax,total _ _ a] <;> grind
    · cases a : Personal.calculate (receiver x p) <;> simp [a,eq]
      split <;> simp [eq]

/-- Same $80,000 gross in both jurisdictions. The interest
    classifications and the absence of preferences are external facts. -/
def accountSample (resident moveBack : Bool) : InterestReturn :=
  ⟨.trust false false,⟨40000,20000,10000,10000⟩,10000,10000,65,40000,
    (if moveBack then some 20000 else none),120000,resident,40000,true⟩

def disabilitySample (agi : Nat) : InterestReturn :=
  {accountSample true false with
    account := .trust false true, coupons := ⟨25100+agi,0,0,0⟩, nextPayment := 0}

theorem k1_amounts :
    ((transfer (accountSample true true)).map fun p =>
      (p.us.passed.taxableK1,p.ca.passed.taxableK1,p.choice.remainsNextYear)) =
       some (25000,30000,20000) ∧
    transfer {accountSample true true with nextDay := 66} = none := by decide +kernel
end TaxLaw.FiduciaryLaw
