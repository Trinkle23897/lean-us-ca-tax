import TaxLaw.InsuranceRelief
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open Replacement (Disaster Quote sameEligible otherEligible estimate prior)
open Conditional (SameCounty localFile)
deriving instance ToJson for Conditional.Vintages

def gates (q : Date × Date × Nat) :=
 if q.1.valid && q.2.1.valid then some (Conditional.amendments q.1 q.2.1 q.2.2) else none
theorem fiscal_amendments (q : Date × Date × Nat) (v : Conditional.Vintages) :
 gates q=some v ↔ q.1.valid ∧ q.2.1.valid ∧
   (v.baseline=true ↔ 19850701≤q.2.1.stamp) ∧
   (v.chapter1053=true ↔ 19911020≤q.1.stamp ∧ q.2.2≥1991) ∧
   (v.chapter317=true ↔ 20030701≤q.1.stamp ∧ q.2.2≥2003) ∧
   (v.from2012Lien=true ↔ q.2.2≥2012) ∧ (v.emergency=true ↔ q.2.2≥2015) ∧ (v.camp=true ↔ q.2.2≥2018) := by
 cases v;simp [gates,Conditional.amendments];grind
def window69 (q : Date × Replacement.Event) :=
 if q.1.valid then some (Replacement.sameYears q.1 q.2) else none
def Butte (p : Date × Replacement.Event) :=
 p.2=.camp ∧ 20181101≤p.1.stamp ∧ p.1.stamp≤20181120
def Seven (q : Date × Replacement.Event) :=
 q.2=.cedarWithSanDiegoOrdinance ∨ Replacement.emergencyWindow q.1 ∨
    Replacement.emergencyWindow (ISO.afterMonths q.1 60)
theorem extra_years (q : Date × Replacement.Event) (n : Nat) :
 window69 q=some n ↔ q.1.valid ∧ (n=5 ∨ n=7 ∨ n=8) ∧
   (n=8 ↔ Butte q) ∧ (n=7 ↔ ¬Butte q ∧ Seven q) := by
 simp [window69,Replacement.sameYears,Butte,Seven];grind
def firstDamage (q : Bool × Conditional.Loss × Conditional.Loss) :=
 Realty.victim (Conditional.damage q.1 q.2.1 q.2.2)
theorem half_separately (q : Bool × Conditional.Loss × Conditional.Loss) (v : Bool) :
 some (firstDamage q)=some v ↔ (v=true ↔ q.1 ∧
 (2*Conditional.loss q.2.1>q.2.1.fullCashBefore ∨ 2*Conditional.loss q.2.2>q.2.2.fullCashBefore)) := by
 simp [firstDamage,Realty.victim,Conditional.damage];grind
def oneParcel (q : SameCounty) :=
 (Conditional.afterFire q).toOption.map (·.replacement)
def ProtectedValue (q : SameCounty) (v : Option Quote) :=
 let p:=localFile q
 let a:=q.originalAdjustedBase
 let n:=p.comparableValue
 (q.route=.entityInterestOnly ↔ v=none) ∧
 ∀ b,v=some b →
   b.grant=sameEligible p ∧ b.reassessOriginalRetainItsBaseBar70c=b.grant ∧
   b.newBaseCents=100*p.dissimilarValue+
     (if !b.grant || n<a then 100*n else 100*a+(100*n-120*(prior p)))
theorem assessment_if_local (q : SameCounty) :
 ProtectedValue q (Conditional.assessment q).replacement := by
 have no:otherEligible (localFile q)=false:=by simp [otherEligible,localFile]
 have yes:(localFile q).sameCounty:=rfl
 have t:(localFile q).originalAdjustedBaseThroughReplacement=q.originalAdjustedBase:=rfl
 by_cases e:q.route=.entityInterestOnly
 · simp [ProtectedValue,Conditional.assessment,e]
 · simp [ProtectedValue,Conditional.assessment,estimate,no,yes,t,e,Replacement.localBase]
   grind
theorem excess_and_cheaper (q : SameCounty) (v : Option Quote) :
 oneParcel q=some v ↔ Conditional.afterFire q=.ok (Conditional.assessment q) ∧
  v=(Conditional.assessment q).replacement ∧ ProtectedValue q v := by
 have ok : ∀ a,Conditional.afterFire q=.ok a → Conditional.assessment q=a:=by
   intro a h;unfold Conditional.afterFire at h
   split at h
   · cases h
   · cases g:Replacement.rebuild (localFile q) <;>
       simp only [g,Bind.bind,Except.bind] at h
     · cases h
     · exact Except.ok.inj h
 unfold oneParcel
 cases w:Conditional.afterFire q
 · simp [Except.toOption]
 · rw [←ok _ w]
   simp only [Except.toOption,Option.map_some,Option.some.injEq,true_and]
   exact ⟨fun e=>⟨e.symm,e ▸ assessment_if_local q⟩, fun h=>h.1.symm⟩
end TaxLaw.ReplacementLaw
