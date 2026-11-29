import TaxLaw.MarginAndMunicipals
namespace TaxLaw.BondLaw
open Lean
def InvestorFacts (x : PrivateCase) (v : HolderReturn) :=
 let b:=initialDebt x v.population v.qualifiesInClass
 let t:=inputMargin x b
 totals2025 x.state=some (basicLimits v.population) ∧
 x.file.decision=some v.qualifiesInClass ∧ ready x v.population v.qualifiesInClass ∧
 v=finalStatement x v.population v.qualifiesInClass v.owner ∧
 v.us.denied+v.us.investment.allowed+v.us.investment.next=x.borrowingCost ∧
 v.state.denied+v.state.investment.allowed+v.state.investment.next=x.borrowingCost ∧
 (Alt.exempt103 b ↔ v.qualifiesInClass ∧ v.passesCap ∧ v.general147 ∧
      ¬fails148 (x.investment,x.activity.proceeds,false) ∧ Issue.general149 x.process) ∧
 (∃ p,Personal.prepare t=.ok p ∧ Personal.compute t (amendedBooks x b p)=v.owner) ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem charge_and_carry (x : PrivateCase) (v : HolderReturn) (ok : privateIncome x=.ok v) :
 InvestorFacts x v := by
 unfold privateIncome at ok
 cases e:totals2025 x.state <;>simp only [e] at ok <;>try contradiction
 rename_i t
 cases u:x.file.decision <;>simp only [u] at ok <;>try contradiction
 rename_i q
 obtain ⟨h,a⟩:=ProtectedLaw.acceptOnly ok
 obtain ⟨s,b,f⟩:=ExclusionLaw.successfulStep a
 obtain ⟨_,_,z⟩:=ExclusionLaw.successfulStep f
 let debt:=initialDebt x t.1 q
 let input:=inputMargin x debt
 let p:=amendedBooks x debt s
 have last:finalStatement x t.1 q (Personal.compute input p)=v:=Except.ok.inj z
 have good: ready x t.1 q := by simpa using h
 have priv:Alt.isPrivate x.activity:=by simp [ready,withinRequest] at good;grind
 rw [←last]
 refine ⟨?_,u,good,rfl,?_,?_,municipal_tests x t.1 q priv,⟨s,b,rfl⟩,Personal.net_balance _ _⟩
 · change totals2025 x.state=some (basicLimits t.1)
   obtain ⟨_,_,c,d,y⟩:=(which_estimate x.state t).mp e
   rcases t with ⟨a,c',d',y'⟩
   simpa [basicLimits,Issue.ceiling,←c,←d,←y] using e
 · exact (permanent_versus_deferred false _ _ _).2.1
 · exact (permanent_versus_deferred true _ _ _).2.1
def charityInvestor (works : Nat) (whereIssued : String := "California") : PrivateCase :=
 let a:=Issue.rent 100000
 ⟨.charitable (charityLoan works),whereIssued,a.use141,10000000,⟨0,0,0,0,0,0⟩,0,[],
   council true,a.general,a.investment,a.paperwork,22000,24000,120000,true⟩
def renewalInvestor (old : Nat) : PrivateCase :=
 {charityInvestor 0 with file:=.redevelopment (comparable true),conditions:=landDistrict.assessed,
                         allocation:=9500000,reservedYears:=[⟨old,false,.redevelopment,500000⟩],
                         interest:=130000,borrowingCost:=0}
def financingTotals (x : PrivateCase) :=
 (privateIncome x).toOption.map fun v=>
 (v.us.investment.allowed,v.us.investment.next,v.state.denied,v.state.investment.next,v.federalPreference,
 v.owner.federal.line.netTax,v.owner.california.netTax,v.owner.netTax)
end TaxLaw.BondLaw
