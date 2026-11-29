import TaxLaw.OneBusinessOnBothReturns
namespace TaxLaw.ExpenseLaw
open Lean
def ownerCapacity (out : Personal.Output) (c : CreditSet) :=
  limit38 ⟨false,(out.federal.line.regularTax-out.federal.line.nonrefundableCredits).toNat,
       out.federal.line.incomeTaxAfterCredits.toNat,out.federal.audit.netTentative.toNat,25000⟩ c

/-- No AMT credit or competing business credits. Every
    dollar of taxable income is attributable to this trade.
    Carryover years and carrybacks are resolved separately. -/
def afterUSCredit (out : Personal.Output) (credit : Nat) : Personal.Output :=
 let us := out.federal.line
 let tax := {us with
   nonrefundableCredits:=us.nonrefundableCredits+credit,
   incomeTaxAfterCredits:=us.incomeTaxAfterCredits-credit,
   totalTax:=us.totalTax-credit,netTax:=us.netTax-credit}
 {out with federal:={out.federal with line:=tax},netTax:=tax.netTax+out.california.netTax}

structure BusinessReport where
  amounts : AnnualBusiness
  federalUsed : Nat
  californiaUsed : Nat
  federalUnused : Nat
  californiaCarry : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def useOwner (x : SoleBusiness) (s : AnnualBusiness) (pre : Personal.Output) : BusinessReport :=
 let k := min s.usCredit (ownerCapacity pre s.kind.group)
 let p := pre.california.creditsUsed
 let c := min (s.caCredit+x.previousCACredit) (p.aboveTMT+p.belowTMT).toNat
 ⟨s,k,c,s.usCredit-k,s.caCredit+x.previousCACredit-c,afterUSCredit pre k⟩

def jointOwner (x : SoleBusiness) (s : AnnualBusiness) : Except String BusinessReport :=
 if !ScheduleProfitsValid x s then
    .error "Review Schedule C loss, wages, other income, QBID phase-in or other credits."
 else (solePreCredit x s).map (useOwner x s)

def AccountedFor (x : SoleBusiness) (s : AnnualBusiness) (pre : Personal.Output)
      (t : BusinessReport) :=
 t.federalUsed+t.federalUnused=s.usCredit ∧
 t.californiaUsed+t.californiaCarry=s.caCredit+x.previousCACredit ∧
 t.federalUsed≤pre.federal.line.incomeTaxAfterCredits.toNat ∧
 t.owner.federal.line.totalTax+t.federalUsed=pre.federal.line.totalTax ∧
 t.owner.federal.line.seTax=pre.federal.line.seTax ∧
 t.owner.california=pre.california ∧
 t.owner.netTax=t.owner.federal.line.netTax+t.owner.california.netTax

theorem income_tax_only (x : SoleBusiness) (s : AnnualBusiness) (pre : Personal.Output) :
   AccountedFor x s pre (useOwner x s pre) := by
  have ceiling : ownerCapacity pre s.kind.group≤pre.federal.line.incomeTaxAfterCredits.toNat :=
     Nat.sub_le _ _
  simp only [AccountedFor,useOwner,afterUSCredit,and_true]
  omega

theorem owner_credit_on_both_forms (x : SoleBusiness) (s : AnnualBusiness) (v : BusinessReport)
    (ok : jointOwner x s = .ok v) :
    ∃ f g pre, ScheduleProfitsValid x s ∧ solePreCredit x s=.ok pre ∧
     BookOnForms (formedBook f v.owner g (soleBook x s)) v.owner ∧ AccountedFor x s pre v := by
  unfold jointOwner at ok
  cases h : ScheduleProfitsValid x s <;> simp [h] at ok
  cases done : solePreCredit x s with
  | error _ => simp [done,Except.map] at ok
  | ok pre =>
     simp [done,Except.map] at ok
     subst v
     obtain ⟨f,g,detail,q,usa,ca,_⟩ := sole_deduction_on_form x s pre done
     exact ⟨f,g,pre,rfl,rfl,⟨detail,q,usa,ca,rfl⟩,income_tax_only ..⟩
end TaxLaw.ExpenseLaw
