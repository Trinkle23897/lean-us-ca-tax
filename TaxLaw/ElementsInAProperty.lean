import TaxLaw.OlderBuildingAdjustments
namespace TaxLaw.AssetCharacterLaw
open Lean
/-- 36-month and annual inclusion tests under §1250(f)(4).
    Values are computed at the specified beginnings. -/
structure Additions where
 adjustedBasisAtPeriodStart : Nat
 basisIgnoring1016AtPeriodStart : Nat
 yearlyAmountsAndInitialBases : List (Nat × Nat)
 deriving Repr,ToJson,FromJson
def significant (v basis : Nat) := decide (v>2000 ∧ 100*v>basis)
def countForPeriod (x : Additions) :=
 (x.yearlyAmountsAndInitialBases.map (fun (v,b)=>if significant v b then v else 0)).sum
def bigEnough (p : Additions) :=
 let k:=countForPeriod p
 decide (5000<k ∧ p.adjustedBasisAtPeriodStart < 4*k ∧ p.basisIgnoring1016AtPeriodStart<10*k)
theorem beyond_each_test (p : Additions) (v : Bool) :
 some (bigEnough p)=some v ↔
   (v=true ↔ 100*countForPeriod p > max 500000
        (max (25*p.adjustedBasisAtPeriodStart) (10*p.basisIgnoring1016AtPeriodStart))) := by
 cases v <;>simp [bigEnough] <;> omega

/-- Additional depreciation allocated by period and by element,
    with the applicable percentage for each. All amounts in dollars.
    Output keeps fractional cents until the final total is rounded. -/
structure Elements where
 recent : List (Nat × Nat)
 middle : List (Nat × Nat)
 early : List (Nat × Nat)
 gain : Nat
 deriving Repr,FromJson,ToJson
def amount (xs : List (Nat × Nat)) := (xs.map Prod.fst).sum
def portion (xs : List (Nat × Nat)) (g : Nat) :=
 let a:=amount xs
 let w:=(xs.map fun p=>p.1*p.2).sum
 (min a g*w,max 1 a)
def assemble (q : Elements) :=
 let r:=portion q.recent q.gain
 let m:=portion q.middle (q.gain-amount q.recent)
 let e:=portion q.early (q.gain-amount q.recent-amount q.middle)
 let total:=r.1*m.2*e.2 + m.1*r.2*e.2 + e.1*r.2*m.2
 let denom:=r.2*m.2*e.2
 (r,m,e,(total+50*denom)/(100*denom))
def collected (q : Elements) :=
 if (q.recent++q.middle++q.early).all (·.2≤100) then some (assemble q) else none

def PerPeriod (xs : List (Nat × Nat)) (g : Nat) (v : Nat × Nat) :=
 v.2=max 1 (amount xs) ∧
 v.1=min g (amount xs)*(xs.map fun p=>p.1*p.2).sum
theorem exact_element (xs : List (Nat × Nat)) (g : Nat) (v : Nat × Nat) :
 portion xs g = v ↔ PerPeriod xs g v := by
 cases v; simp [PerPeriod,portion,Nat.min_comm];grind

theorem weighted_components (q : Elements) (v : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × Nat) :
 collected q=some v ↔ (∀ a∈(q.recent++q.middle++q.early),a.2≤100) ∧
  PerPeriod q.recent q.gain v.1 ∧
  PerPeriod q.middle (q.gain-amount q.recent) v.2.1 ∧
  PerPeriod q.early (q.gain-amount q.recent-amount q.middle) v.2.2.1 ∧
  v.2.2.2 = (assemble q).2.2.2 := by
 simp only [←exact_element]
 rcases v with ⟨r,m,e,a⟩
 simp [collected,assemble];grind
def withOld : Elements := ⟨[(4500,100),(2000,50)],[(3600,75)],[(4300,10)],7900⟩

/-- Whole-sale modern building before exceptions. §1250(c)
    is exclusive of §1245. Ordinary recapture here excludes
    the separate unrecaptured capital-gain component. -/
def real (q : Bool × Bool × Nat × Bool × Markets.Building) :=
 if q.1 && !q.2.1 then Markets.ordinary1250 q.2.2.1 q.2.2.2.1 q.2.2.2.2 else 0
theorem real_cost (q : Bool × Bool × Nat × Bool × Markets.Building) (v : Nat) :
 some (real q)=some v ↔
   (q.1 ∧ ¬q.2.1 → v=Markets.percentDollars (min q.2.2.1 (Markets.additional q.2.2.2.1 q.2.2.2.2))
                                     (Markets.buildingRate q.2.2.2.2.classification)) ∧
   (¬q.1 ∨ q.2.1 → v=0) := by
 simp [real,Markets.ordinary1250];grind
end TaxLaw.AssetCharacterLaw
