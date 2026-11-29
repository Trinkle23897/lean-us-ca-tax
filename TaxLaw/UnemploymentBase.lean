import TaxLaw.CoveredPayroll
namespace TaxLaw.Payroll
open Lean SourceReading

inductive Sector where | ordinary | agriculture | home
  deriving DecidableEq, Repr, ToJson, FromJson
structure YearTest where
  largestSingleQuarter : Nat
  differentWeeksWithMinimumHeadcountOnSomeDay : Nat
  deriving Repr, ToJson, FromJson
-- Use the employer-level covered quarter amount (cash for household);
-- headcount 10 for agriculture, 1 otherwise. Never combine two years.
def testYear (s : Sector) (u : YearTest) :=
  if s == .home then decide (1000 ≤ u.largestSingleQuarter)
  else decide ((if s == .agriculture then 20000 else 1500) ≤ u.largestSingleQuarter) ||
       u.differentWeeksWithMinimumHeadcountOnSomeDay ≥ 20
structure Employer where
  kind : Sector
  thisYear : YearTest
  lastYear : YearTest
  deriving Repr, ToJson, FromJson
def isEmployer (e : Employer) := testYear e.kind e.thisYear || testYear e.kind e.lastYear
def futaEmployer : Article "US:3306" :=
  ⟨direct (fun _ : Employer × Continuity => true)
     (fun (e,p) => (isEmployer e, if isEmployer e then subjectBase 7000 p else 0))⟩
def charge : Article "US:3301" :=
  ⟨direct (fun x : Employer × List Continuity => isEmployer x.1)
    (fun x => 6*(x.2.map (subjectBase 7000)).sum)⟩
theorem prior_year_trigger (x : YearTest) :
    isEmployer ⟨.home,x,⟨1000,1⟩⟩ = true := by simp [isEmployer,testYear]
theorem count_weeks_by_year :
    isEmployer ⟨.ordinary,⟨1499,19⟩,⟨1499,19⟩⟩ = false ∧
    isEmployer ⟨.ordinary,⟨1499,20⟩,⟨0,0⟩⟩ = true ∧
    isEmployer ⟨.home,⟨999,52⟩,⟨901,52⟩⟩ = false := by decide +kernel

-- One certified state, one experience rate. Base amounts already
-- reflect per-employee ceilings. U.S. Virgin Islands outside this API.
structure UI where
  taxableFederal : Nat
  taxableState : Nat
  taxableFederalAlsoSubjectInCalifornia : Nat
  assignedBP : Nat
  contributedTimelyCents : Nat
  contributedLateCents : Nat
  title11TrusteeLateWithoutFault : Bool
  ordinaryCertifiedOrCaliforniaOnly : Bool
  deriving Repr, ToJson, FromJson
structure FUTA where
  grossCents : Nat
  limitCents : Nat
  experienceCents : Nat
  lateAllowedCents : Nat
  shortfall10Cents : Nat
  creditReductionCents : Nat
  creditCents : Nat
  netCents : Nat
  deriving DecidableEq, Repr, ToJson
def credit (x : UI) : FUTA :=
  let maxCredit := tax x.taxableFederal 540
  let extra := tax x.taxableState (540-x.assignedBP)
  let room := maxCredit - (extra+x.contributedTimelyCents)
  let possible := min room x.contributedLateCents
  let late := if x.title11TrusteeLateWithoutFault then possible else (9*possible+5)/10
  let missed := room-late
  let surcharge := tax x.taxableFederalAlsoSubjectInCalifornia 120
  let final := maxCredit-missed-surcharge
  ⟨6*x.taxableFederal,maxCredit,extra,late,missed,surcharge,final,6*x.taxableFederal-final⟩
def certified (x : UI) :=
  x.ordinaryCertifiedOrCaliforniaOnly &&
  x.taxableFederalAlsoSubjectInCalifornia ≤ x.taxableFederal &&
  x.assignedBP ≤ 10000 &&
  x.contributedTimelyCents+x.contributedLateCents ≤ tax x.taxableState x.assignedBP &&
  (credit x).shortfall10Cents+(credit x).creditReductionCents ≤ (credit x).limitCents
def fundCredit : Article "US:3302" := ⟨direct certified credit⟩
def form940 (x : UI) : Except String FUTA :=
  if certified x then .ok (credit x) else
    .error "Reconcile eligible timely and late employer contributions, rate, bases and CA reduction on Schedule A."
theorem annual_ceiling (x : UI) :
    (credit x).creditCents ≤ (credit x).limitCents ∧
    (credit x).creditCents+(credit x).netCents = 6*x.taxableFederal := by
  simp only [credit,tax]; omega
def irs940 : UI := ⟨21000,8000,0,410,10000,7800,false,true⟩
def paidCA (pay rate : Nat) : UI :=
  let base := min 7000 pay
  ⟨base,base,base,rate,tax base rate,0,false,true⟩
theorem line_ten_irs :
    (credit irs940).shortfall10Cents = 85980 ∧
    (credit irs940).creditCents = 27420 := by decide +kernel
theorem state_credit_lost (r : Nat) :
    (credit (paidCA 7000 r)).creditReductionCents = 8400 ∧
    (credit (paidCA 7000 r)).netCents = 12600 := by
  simp [credit,paidCA,tax]; omega
end TaxLaw.Payroll
