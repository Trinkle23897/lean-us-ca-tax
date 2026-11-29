import TaxLaw.RecoveryReturn
namespace TaxLaw.Rebuilding
open Lean
open California
theorem all_three (x : Family) (y : Filed) (ok : combine x = .ok y) :
    let p := x.damaged
    ∃ o b, p.mainHomeOwner = some o ∧ p.reinvestment = [b] ∧
      consistentHome o p b x ∧ insurance p = .ok y.insurance ∧
      appraise p b x.residenceInSameCounty = .ok y.replacementPropertyTax ∧
      Personal.calculate (incomeWithGain x) = .ok y.owner ∧
      y.owner.netTax = y.owner.federal.line.netTax+y.owner.california.netTax ∧
      y.federalNewHomeTaxBasis = b.actualCost-(settle false p).pooled.deferred ∧
      y.californiaNewHomeTaxBasis = b.actualCost-(settle true p).pooled.deferred := by
  unfold combine at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i o h
  split at ok <;> try contradiction
  rename_i b l
  split at ok <;> try contradiction
  rename_i g
  cases v : insurance x.damaged <;> simp only [v,Bind.bind,Except.bind] at ok <;> try contradiction
  cases a : appraise x.damaged b x.residenceInSameCounty <;> simp only [a] at ok <;> try contradiction
  cases r : Personal.calculate (incomeWithGain x) <;> simp only [r] at ok <;> try contradiction
  rw [←Except.ok.inj ok]
  refine ⟨o,b,h,l,?_,v,a,rfl,?_,?_⟩
  · grind
  · obtain ⟨t,_,k⟩ := Personal.selected_return _ _ r
    rw [←k]; exact Personal.net_balance _ _
  · unfold insurance at v
    split at v <;> try contradiction
    rw [←Except.ok.inj v]
    exact ⟨rfl,rfl⟩

theorem tax_independent (x : Family) (y : Option Conditional.SameCounty) (u v : Filed)
    (h : combine x = .ok u) (g : combine {x with residenceInSameCounty := y} = .ok v) :
    u.owner = v.owner ∧ u.insurance = v.insurance ∧
    u.federalNewHomeTaxBasis = v.federalNewHomeTaxBasis ∧
    u.californiaNewHomeTaxBasis = v.californiaNewHomeTaxBasis := by
  obtain ⟨_,b,_,l,_,a,_,f,_,m,n⟩ := all_three _ _ h
  obtain ⟨_,c,_,k,_,e,_,p,_,s,t⟩ := all_three _ _ g
  rw [changing_property_quote] at p
  dsimp only at k e s t
  have same : b = c := by grind
  exact ⟨Except.ok.inj (f.symm.trans p),Except.ok.inj (a.symm.trans e),by rw [m,s,same],
   by rw [n,t,same]⟩

def reglHouse : Policy :=
  let p := policy false
  let o := p.mainHomeOwner.map (fun o => {o with coverage := ⟨400000,0,80000,80000⟩})
  {p with mainHomeOwner := o,federalDisasterAreaAndDamageFromThatEvent := false,
          reinvestment := [⟨⟨2025,8,27⟩,.replacementHome,100000,true,false,false⟩]}

def atEnd (late : Bool) : Policy :=
  let p := policy false
  let d : Date := if late then ⟨2030,1,1⟩ else ⟨2029,12,31⟩
  {p with reinvestment := [⟨d,.replacementHome,650000,true,false,false⟩]}
end TaxLaw.Rebuilding
