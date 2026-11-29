import TaxLaw.CompanyLandCarry
namespace TaxLaw.ConstructionLaw
open Lean
/-- 2025, age 35, unmarried, full-year CA resident, wage and Medicare
    wage amounts equal, no other income, itemization, credits or
    ownership changes. Only returns without any exemption credit. -/
structure EarlierGift where
 wages : Nat
 claim : OneCarry
 deriving Repr,ToJson,FromJson
def wagesAndB (p : EarlierGift) (a : Nat) : Personal.Input :=
  let b := Cases.baseline.base
  let c := b.california
  let household := {b.household with wages:=p.wages}
  let california := {c with claims:={c.claims with businessB:=a}}
  {base:={b with household,california}}
structure WagesCarry where
 applied : Use
 owner : Personal.Output
 deriving Repr,ToJson
def onlyLand (c : California.StateLine) (u : Use) :=
  c.exemptionCredit == 0 && c.creditsUsed.belowTMT == (u.disposition.current:Int) &&
  c.source.regular ≥ u.disposition.current &&
  c.netTax == c.source.regular-u.disposition.current+c.amt+c.behavioralHealthTax
def ownerCarry (p : EarlierGift) : Except String WagesCarry := do
  let some a := available25 false p.claim | throw "Check WCB, state and federal history."
  let t ← Personal.calculate (wagesAndB p a)
  let some u := convertedCarry false p.claim a t.california.source.regular.toNat 0
      | throw "No qualifying blocked credit to convert."
  if !onlyLand t.california u then
    throw "Only wage earners without competing credits or exemption credits in this calculation."
  return ⟨u,t⟩
def PersonalWithLand (p : EarlierGift) (r : WagesCarry) :=
 let t := r.owner
 let c := t.california
 ∃ a, available25 false p.claim=some a ∧ Personal.calculate (wagesAndB p a)=.ok t ∧
    OneAllocation false p.claim a c.source.regular.toNat 0 r.applied ∧
    c.exemptionCredit=0 ∧ c.creditsUsed.belowTMT=r.applied.disposition.current ∧
    c.netTax ≥ c.amt+c.behavioralHealthTax ∧
    t.netTax = t.federal.line.netTax+c.source.regular-r.applied.disposition.current+c.amt+c.behavioralHealthTax
theorem separate_surtaxes (p : EarlierGift) (r : WagesCarry) (h : ownerCarry p=.ok r) :
   PersonalWithLand p r := by
  unfold ownerCarry at h
  cases w : available25 false p.claim <;> simp only [w] at h <;> try contradiction
  rename_i a
  cases t : Personal.calculate (wagesAndB p a) <;>
    simp only [t,Bind.bind,Except.bind] at h <;> try contradiction
  rename_i c
  cases m : convertedCarry false p.claim a c.california.source.regular.toNat 0 <;>
     simp only [m] at h <;> try contradiction
  rename_i u
  split at h <;> try contradiction
  cases h
  obtain ⟨prep,_,same⟩ := Personal.selected_return _ _ t
  have full := Personal.net_balance (wagesAndB p a) prep
  rw [same] at full
  refine ⟨a,w,t,conversion_excludes_unavailable _ _ _ _ _ _ m,?_⟩
  unfold onlyLand at *;grind
def earner (wages : Nat) (convert : Bool) : EarlierGift := ⟨wages,makeCarry convert⟩
end TaxLaw.ConstructionLaw
