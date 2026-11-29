import TaxLaw.EmployeeSharesOnReturns
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (FormerBasis CompanyOrigin)
deriving instance Repr,ToJson,FromJson for Disposition.PriorAct,FormerBasis,CompanyOrigin

/-- Assume the named Act actually applied and prescribed the basis.
    'none' on the inside means this particular carryover is unavailable. -/
def legalDates (f : FormerBasis) :=
 (readDate f.startAcquisitionYear).valid && (readDate f.acquired).valid &&
 f.startAcquisitionYear≤f.acquired
def listed (ca : Bool) (f : FormerBasis) : Prop :=
 let k:=f.subsection113orStateCode
 f.acquired≥19130301 ∧ match f.fromAct with
 | .act1932=> f.startAcquisitionYear<19340101 ∧ k∈[6,7,9]
 | .act1934=> f.startAcquisitionYear<19360101 ∧ k∈[6,7,8]
 | .act1939=> ¬ca ∧ k∈[6,7,8,13,15,18,19,23]
 | .state1954=> ca ∧ k∈[17747,17751,17755,17756,17757,17758,17788]
def acts (ca : Bool) (f : FormerBasis) :=
 if legalDates f then some (if Disposition.former ca f then some f.prescribed else none) else none
theorem after_february (d : Nat) (h : (readDate d).valid) :
 d>19130228 ↔ d≥19130301 := by
 constructor
 · intro pos; apply Classical.byContradiction; intro fail
   have y:d/10000=1913:=by omega
   have m:(d%10000)/100=2 ∨ (d%10000)/100=3:=by omega
   rcases m with t|t <;>simp [readDate,California.Date.valid,y,t] at h <;> omega
 · omega
theorem earlier_year (ca : Bool) (f : FormerBasis) (v : Option Nat) :
 acts ca f=some v ↔ legalDates f ∧ (listed ca f → v=some f.prescribed) ∧ (¬listed ca f → v=none) := by
 have z:legalDates f → (Disposition.former ca f ↔ listed ca f):=by
   intro d
   simp [legalDates] at d
   have w:=after_february f.acquired d.1.2
   cases e:f.fromAct <;>simp [Disposition.former,listed,e] <;>grind
 simp [acts];grind

def originOK : CompanyOrigin → Bool
 | .earlier f=>legalDates f
 | .corporate1954 _ d _ | .rightsBefore1955 d _ =>(readDate d).valid
def earlyCorp (x : CompanyOrigin) :=
 if originOK x then some (Disposition.earlierCompany x) else none
def sameAs (q : CompanyOrigin) (n : Nat) : Prop :=
 match q with
 | .earlier f=> n=f.prescribed ∧ f.acquired>19130228 ∧
    ((f.fromAct=.act1932 ∧ f.startAcquisitionYear<19340101 ∧ f.subsection113orStateCode∈[6,7,9]) ∨
     (f.fromAct=.act1934 ∧ f.startAcquisitionYear<19370101 ∧ f.subsection113orStateCode∈[6,7,8]))
 | .corporate1954 t d m=>t ∧ d>19130228 ∧ n=m
 | .rightsBefore1955 d m=>19130228<d ∧ d<19550101 ∧ n=m
theorem earlier_corporation (x : CompanyOrigin) (v : Option Nat) :
 earlyCorp x=some v ↔ originOK x ∧ ∀ n,v=some n ↔ sameAs x n := by
 have fact : ∀ n, Disposition.earlierCompany x=some n ↔ sameAs x n:=by
   intro n
   cases x with
   | earlier f=>cases q:f.fromAct <;>simp [Disposition.earlierCompany,Disposition.former,sameAs,q] <;>grind
   | corporate1954 _ _ _ | rightsBefore1955 _ _ =>simp [Disposition.earlierCompany,sameAs];grind
 simp only [←fact]; unfold earlyCorp
 split
 · rename_i a
   simp only [Option.some.injEq,a,true_and]
   constructor
   · intro h; subst v;intro n;rfl
   · intro h;cases v with
     | some n=> exact (h n).mp rfl
     | none=>cases g:Disposition.earlierCompany x with
       | none=>rfl
       | some n=> cases (h n).mpr g
 · simp_all

def began1936 : FormerBasis := ⟨.act1934,6,19360101,19360630,350000⟩
theorem different_year_cut :
 acts false began1936=some none ∧ acts true began1936=some none ∧
 earlyCorp (.earlier began1936)=some (some 350000) := by decide +kernel
end TaxLaw.ExchangeGainLaw
