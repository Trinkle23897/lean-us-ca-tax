import TaxLaw.EarlierLandCredits
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Capped)
structure Use where
  disposition : Capped
  elected : Nat
  remainingCarry : Nat
  typicalAnnualCents2028Through2032 : Nat
  deriving DecidableEq,Repr,ToJson
def organize (p : Capped) (n : Nat) : Use := ⟨p,n,p.available-p.current-n,20*n⟩
def convertedCarry (company : Bool) (q : OneCarry) (a r f : Nat) : Option Use := do
 let cap ← checkGroup .chapter42 (alone a r f)
 let elected ← if q.electWholePoolOnTimely3870 then election false company (petition company q a r f)
                else some 0
 return organize cap elected

def OneAllocation (company : Bool) (q : OneCarry) (a r f : Nat) (u : Use) :=
  checkGroup .chapter42 (alone a r f)=some u.disposition ∧
  (q.electWholePoolOnTimely3870 → election false company (petition company q a r f)=some u.elected ∧
     u.elected=u.disposition.solelyBecauseOfCap ∧ u.elected>0) ∧
  (!q.electWholePoolOnTimely3870 → u.elected = 0) ∧
  u.elected+u.remainingCarry+u.disposition.current=a ∧
  u.disposition.unavailableForOtherReasons ≤ u.remainingCarry ∧
  5*u.typicalAnnualCents2028Through2032 = u.elected*100

theorem conversion_excludes_unavailable (company : Bool) (q : OneCarry) (a r f : Nat) (u : Use)
    (h : convertedCarry company q a r f=some u) : OneAllocation company q a r f u := by
  let cap := Conform.capped (alone a r f).unit
  have agree : checkGroup .chapter42 (alone a r f)=some cap := (applies_once ..).1
  have split := ((distinct_denials ..).mp agree).2.2
  have av : Conform.available (alone a r f).unit = a := by simp [Conform.available,alone]
  unfold AccountsFor at split
  unfold convertedCarry at h
  simp only [agree] at h
  by_cases el : q.electWholePoolOnTimely3870
  · cases k:election false company (petition company q a r f) with
    | none => simp [el,k] at h
    | some w =>
      simp [el,k] at h
      cases h
      have proof := (all_or_none ..).mp k
      have size : 0 < w ∧ w=cap.solelyBecauseOfCap := by
        have pc := proof.2.2.2.2.2.2.2
        exact ⟨pc.1,pc.2.2⟩
      simp [OneAllocation,organize,el,k,agree];omega
  · simp [el] at h;cases h
    simp [OneAllocation,organize,el,agree];omega

def makeCarry (elect : Bool) : OneCarry :=
  ⟨⟨.own,.local,true,true,⟨2018,6,30⟩,12000000,10000⟩,0,true,elect⟩
end TaxLaw.ConstructionLaw
