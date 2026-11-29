import TaxLaw.ResearchPaymentsAndOffsets
namespace TaxLaw.ExpenseLaw
open Lean
/-- IRC §41(c)(3). Each experience row is one successive
    post-1993 year *with QRE*, (QRE, gross receipts).
    Receipts for California are sales delivered/shipped to
    California customers under the statutory definition.
    Omit one of years 5-10 for credit years beyond 10. -/
structure BasePeriod where
  firstYearWithBoth : Nat
  yearsWithBoth1984Through1988 : Nat
  historicalQRE : Nat
  historicalGross : Nat
  priorExperience : List (Nat × Nat)
  omittedYear : Option Nat
  deriving Repr, ToJson, FromJson

def startUp (x : BasePeriod) :=
  x.firstYearWithBoth>1983 || x.yearsWithBoth1984Through1988<3

def ratioBP (qre gross sixths : Nat) :=
   if gross=0 then none
   else some (min 1600 ((qre*10000*sixths+3*gross)/(6*gross)))

def combinedBase (ys : List (Nat × Nat)) (k : Nat) :=
   ratioBP (ys.map Prod.fst).sum (ys.map Prod.snd).sum k

def matureBase (x : BasePeriod) :=
  x.omittedYear.bind fun omitYear =>
  if 5≤omitYear ∧ omitYear≤10 then
    combinedBase (((x.priorExperience.drop 4).take 6).eraseIdx (omitYear-5)) 6 else none

def fixedBase (x : BasePeriod) : Option Nat :=
 if !startUp x then ratioBP x.historicalQRE x.historicalGross 6 else
 let count := x.priorExperience.length
 if count<5 then some 300
 else if count<10 then
     combinedBase (x.priorExperience.drop (if count=5 then 3 else 4)) (count-4)
 else matureBase x

def StartUpYears (x : BasePeriod) (v : Nat) :=
  let year := x.priorExperience.length+1
  (year≤5 ∧ v=300) ∨
  (year=6 ∧ combinedBase (x.priorExperience.drop 3) 1=some v) ∨
  (7≤year ∧ year≤10 ∧ combinedBase (x.priorExperience.drop 4) (year-5)=some v) ∨
  (10<year ∧ ∃ n, x.omittedYear=some n ∧ n≥5 ∧ n≤10 ∧
     combinedBase (((x.priorExperience.drop 4).take 6).eraseIdx (n-5)) 6=some v)

theorem phase_in_windows (x : BasePeriod) (v : Nat) :
   fixedBase x=some v ↔
     (x.firstYearWithBoth≤1983 ∧ x.yearsWithBoth1984Through1988≥3 ∧
       ratioBP x.historicalQRE x.historicalGross 6=some v) ∨
     ((x.firstYearWithBoth≥1984 ∨ x.yearsWithBoth1984Through1988≤2) ∧ StartUpYears x v) := by
  cases h : x.omittedYear <;>
    simp [fixedBase,startUp,StartUpYears,matureBase,h] <;> grind

theorem sixteen_percent (a b k v : Nat) (h : ratioBP a b k=some v) : v≤1600 := by
   simp [ratioBP] at h; omega

theorem no_gross_receipts_CA (cost fixed : Nat) :
   regular41 true ⟨cost,fixed,0⟩ = (cost*75+500)/1000 := by
  simp [regular41,Research.regular];omega

def experience (n : Nat) : BasePeriod :=
  ⟨2005,0,0,0,List.replicate n (6000,100000),some 5⟩
end TaxLaw.ExpenseLaw
