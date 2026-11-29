import TaxLaw.PostproductionResearch
namespace TaxLaw.ExpenseLaw
open Lean
open Research (History asc)

def FullHistory (h : History) := h.first>0 ∧ h.second>0 ∧ h.third>0

def SimplifiedCredit (ca : Bool) (h : History) (v : Nat) :=
 let excess := 6*h.current-(h.first+h.second+h.third)
 (FullHistory h → v=if ca then (3*excess+300)/600 else (14*excess+300)/600) ∧
 (¬FullHistory h → v=if ca then (13*h.current+500)/1000 else (6*h.current+50)/100)

theorem one_gap_changes_rate (ca : Bool) (h : History) (v : Nat) :
    some (asc ca h)=some v ↔ SimplifiedCredit ca h v := by
  have gap : Research.noPrior h ↔ ¬FullHistory h := by simp [Research.noPrior,FullHistory];omega
  cases ca <;> by_cases ok : FullHistory h <;>
    simp [asc,gap,SimplifiedCredit,ok] <;> omega

/-- Annual election applies going forward unless revoked with
    the relevant taxing authority's consent. Earlier California
    alternative incremental elections are outside this function. -/
structure Simplified where
  electedFrom : Nat
  validlyMade : Bool
  firstYearRevokedWithConsent : Option Nat
  currentYear : Nat
  history : History
  deriving Repr,ToJson,FromJson

def effectiveElection (ca : Bool) (x : Simplified) :=
  x.currentYear≥2025 && x.validlyMade && (!ca || x.electedFrom≥2025) &&
  x.electedFrom≤x.currentYear && !x.firstYearRevokedWithConsent.any (·≤x.currentYear)

def alternative41 (ca : Bool) (x : Simplified) :=
 if effectiveElection ca x then some (asc ca x.history) else none

theorem continuing_asc (ca : Bool) (x : Simplified) (v : Nat) :
   alternative41 ca x=some v ↔
    x.currentYear≥2025 ∧ x.validlyMade ∧ x.electedFrom≤x.currentYear ∧
     (ca → x.electedFrom≥2025) ∧ (∀ y, x.firstYearRevokedWithConsent=some y → x.currentYear<y) ∧
       SimplifiedCredit ca x.history v := by
  cases h : x.firstYearRevokedWithConsent <;>
    simp [alternative41,effectiveElection,h,←one_gap_changes_rate] <;> grind

structure RegularBase where
 current : Nat
 fixedBP : Nat
 previousFourAnnualAverage : Nat
 deriving Repr, ToJson, FromJson

def regular41 (ca : Bool) (x : RegularBase) :=
 Research.regular ca x.current x.fixedBP x.previousFourAnnualAverage

theorem regular_floors (ca : Bool) (x : RegularBase) (v : Nat) :
    some (regular41 ca x)=some v ↔
    let usual := min 1600 x.fixedBP * x.previousFourAnnualAverage
    let increase := min (x.current*5000) (x.current*10000-usual)
    v=(increase*(if ca then 15 else 20)+500000)/1000000 := by
   have less (cost base : Nat) : cost*10000 - max (cost*5000) base = min (cost*5000) (cost*10000-base) := by
      omega
   simp [regular41,Research.regular,less,Nat.min_comm,eq_comm]

def labHistory (gap : Bool) : Simplified :=
   ⟨2025,true,none,2025,(Research.lab gap true).usQRE⟩

theorem regular_and_simplified :
   alternative41 false (labHistory false)=some 7000 ∧
   alternative41 true (labHistory false)=some 1500 ∧
   alternative41 false (labHistory true)=some 3600 ∧
   alternative41 true (labHistory true)=some 780 := by decide +kernel
end TaxLaw.ExpenseLaw
