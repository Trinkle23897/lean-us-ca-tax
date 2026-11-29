import TaxLaw.FosterPayer
namespace TaxLaw.ProtectedLaw
open Lean
open HealthPay
-- A 2025 settlement under revised §104. Compensation for one
-- kind of harm. Separately matched deduction-benefit histories.
-- No election, agency payment, wage or attorney-fee components.
structure Recoveries where
 person : Personal.Input
 injuries : Damages
 payment : Nat
 federalPrior : MatchedBenefit
 statePrior : MatchedBenefit
 confirmedRevised104And111AndOtherClaimantConditions : Bool
 deriving Repr,ToJson,FromJson
def history (ca : Bool) (x : Recoveries) := if ca then x.statePrior else x.federalPrior
def injuryItem (ca : Bool) (x : Recoveries) : Compensation :=
 let j:=toBenefit (history ca x)
 ⟨.damages x.injuries,x.payment,j.amount,unbenefited j⟩
def action (x : Recoveries) : Litigation :=
 let q:=injuryItem true x
 ⟨x.person,injuryItem false x,q.prior213AllowedRecovery,q.under111,
  x.confirmedRevised104And111AndOtherClaimantConditions⟩
def validHistory (x : MatchedBenefit) := x.yearOfRecovery==2025 && (reduction x).isSome
def medicalReturn (x : Recoveries) : Except String Award :=
 if !(validHistory x.federalPrior && validHistory x.statePrior) then
     .error "Check year and separately trace prior benefits, including unexpired carryovers."
 else claimant (action x)
def InjuryReturn (x : Recoveries) (v : Award) : Prop :=
 (∀ ca, let item:=injuryItem ca x
      validHistory (history ca x) ∧ verified item ∧ taxable item=(if ca then v.stateTaxable else v.federalTaxable)) ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem acceptOnly {α : Type} {p : Prop} [Decidable p] {s : String} {b : Except String α} {v : α}
 (h : (if p then .error s else b)=.ok v) : ¬p ∧ b=.ok v := by
 split at h <;> grind
theorem recovered_in_each (x : Recoveries) (v : Award) (r : medicalReturn x=.ok v) :
 InjuryReturn x v := by
 unfold medicalReturn at r
 split at r
 · contradiction
 rename_i hx
 unfold claimant at r
 dsimp only [action,injuryItem] at r
 obtain ⟨w,r⟩:=acceptOnly r
 obtain ⟨y,h,r⟩:=ExclusionLaw.successfulStep r
 cases Except.ok.inj r
 obtain ⟨t,_,e⟩:=Personal.selected_return _ _ h
 refine ⟨?_,e ▸ Personal.net_balance _ t⟩
 intro ca
 cases ca <;> simp [injuryItem,history] at * <;> grind
def billAndAward (throughYear : Nat) : Recoveries :=
 ⟨Cases.baseline,⟨true,false,0,false,false,false,false⟩,22000,carryEnd throughYear,carryEnd 2024,true⟩
def recoveredNet (y : Nat) := (medicalReturn (billAndAward y)).toOption.map fun r =>
 (r.federalTaxable,r.stateTaxable,r.owner.federal.line.netTax,r.owner.california.netTax,r.owner.netTax)
end TaxLaw.ProtectedLaw
