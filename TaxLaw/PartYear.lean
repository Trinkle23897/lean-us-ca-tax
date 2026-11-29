import TaxLaw.PartMeaning

namespace TaxLaw.Conform
open Lean SourceReading
open California (Date)

structure Closing where
  durationMonths : Nat
  last : Date
  deriving Repr, ToJson, FromJson

def closes (p : Closing) :=
  p.last.valid && p.last.month != 12 && !{p.last with day := p.last.day+1}.valid

def fiscal (corporate : Bool) (p : Closing) :=
  closes p && 1 ≤ p.durationMonths && p.durationMonths ≤ 12 && (corporate || p.durationMonths == 12)

def regularFY : Article "CA:17011" := ⟨direct (fun _ => true) (fiscal false)⟩
def shortFY : Article "CA:23032" := ⟨direct (fun _ => true) (fiscal true)⟩

theorem two_lengths (z : Closing) :
    (fiscal false z = true ↔ fiscal true z = true ∧ z.durationMonths = 12) := by simp [fiscal]

inductive Period where
  | calendar | fiscal | shortReturn | payable | computed | earlierIncome
  deriving Repr, ToJson, DecidableEq

def personalPeriod (established partialPeriod : Bool) :=
  if partialPeriod then Period.shortReturn else if established then .fiscal else .calendar

def basicYear : Article "CA:17010" :=
  ⟨direct (fun _ : Bool × Bool => true) (fun x => personalPeriod x.1 x.2)⟩

structure CompanyPeriod where
  regime : TaxPart
  underlyingChapter2 : Bool
  startYear : Nat
  firstYearBeginningAfter1999 : Bool
  partOfYear : Bool
  referenceToComputationPeriod : Bool
  lengthMonths : Nat

def corporateFY (x : CompanyPeriod) :=
  1 ≤ x.lengthMonths && x.lengthMonths ≤ 12 &&
    [.ch1_5,.ch2,.ch2_5,.ch3,.ch4].contains x.regime

def chapter2 (x : CompanyPeriod) :=
  x.regime == .ch2 || (x.regime == .ch2_5 && x.underlyingChapter2)

def corporateYear (x : CompanyPeriod) :=
  if x.startYear < 2000 && x.referenceToComputationPeriod then Period.earlierIncome
  else if chapter2 x then .payable else .computed

def incomeYear (x : CompanyPeriod) :=
  if x.startYear < 2000 || x.firstYearBeginningAfter1999 then
    if chapter2 x && x.partOfYear then Period.shortReturn else .computed
  else corporateYear x

def companyYear : Article "CA:23041" := ⟨direct corporateFY corporateYear⟩
def yearOfIncome : Article "CA:23042" := ⟨direct corporateFY incomeYear⟩

theorem income_year_current (p : CompanyPeriod) (since : 2000 ≤ p.startYear)
    (pastTransition : p.firstYearBeginningAfter1999 = false) :
    incomeYear p = corporateYear p := by simp [incomeYear,Nat.not_lt.mpr since,pastTransition]

inductive Recognition where | cash | accrual | regulated

def paidUnder (k : Recognition) (paid incurred other : Option Date) :=
  match k with | .cash => paid | .accrual => incurred | .regulated => other

def paidOrIncurred : Article "CA:17012" :=
  ⟨direct (fun _ : Recognition × Option Date × Option Date × Option Date => true)
    (fun p => paidUnder p.1 p.2.1 p.2.2.1 p.2.2.2)⟩
def corporationPaid : Article "CA:23033" := ⟨paidOrIncurred.rule⟩
def firstIncome : Article "CA:17026" :=
  ⟨includes (fun receivedOrAccrued : Date => receivedOrAccrued.valid && receivedOrAccrued.year ≥ 1935)
    "apply the Personal Income Tax Law to taxable income"⟩
def consumerSeries : Article "CA:17038" :=
  ⟨direct (fun x : Nat × Bool => !x.2) (fun x => if x.1 < 1984 then "CPI-U old"
    else "CPI-U rental-equivalence homeownership")⟩

/-- Only when the law contains no specific override. The two
    predicates select *different* dates on the taxpayer timeline. -/
structure Dates where
  actEffective : Date
  taxableYearStarts : Date
  occurrence : Date
  impositionComputationPenaltyOrCredit : Bool
  additionsToTaxOnly : Bool
  specificRule : Option Bool
  deriving Repr, ToJson, FromJson

def taxDate (company : Bool) (x : Dates) :=
  x.impositionComputationPenaltyOrCredit || (!company && x.additionsToTaxOnly)

def validDates (x : Dates) :=
  x.actEffective.valid && x.taxableYearStarts.valid && x.occurrence.valid &&
    x.taxableYearStarts.stamp ≤ x.occurrence.stamp

def effective (company : Bool) (x : Dates) : Bool :=
  x.specificRule.getD (if taxDate company x then x.taxableYearStarts.year ≥ x.actEffective.year
    else x.occurrence.stamp ≥ x.actEffective.stamp)

def application : Article "CA:17034" := ⟨direct validDates (effective false)⟩
def companyApplication : Article "CA:23058" := ⟨direct validDates (effective true)⟩

theorem express_controls (c : Bool) (x : Dates) (v : Bool) :
    effective c {x with specificRule := some v} = v := rfl

def october (credit : Bool) : Dates :=
  ⟨⟨2025,10,1⟩,⟨2025,1,1⟩,⟨2025,9,1⟩,credit,false,none⟩

structure InForce where
  effectiveThisYearPIT : Bool
  effectiveThisYearCorporate : Bool
  deriving DecidableEq, Repr, ToJson

def timing (p : Dates) : Except String InForce :=
  if validDates p then .ok ⟨effective false p,effective true p⟩
  else .error "Check effective, taxable-year and event dates"

theorem enactment_within_year :
    effective false (october true) = true ∧ effective false (october false) = false := by decide +kernel

end TaxLaw.Conform
