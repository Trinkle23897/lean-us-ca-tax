import TaxLaw.StockYear
import TaxLaw.RetirementState
import TaxLaw.ServiceStock

namespace TaxLaw.SmallFirm
open Lean SourceReading
open California (Date)

def planReference (part : Nat) :=
  if part == 1 || part == 3 then some "extentApplicableFederallySubjectToExceptions"
  else if part == 2 then some "specifiedDateSubjectToExceptions" else none

def deferred : Article "CA:24601" := ⟨direct (fun _ => true) planReference⟩
def employeeOption : Article "CA:24602" := ⟨Remuneration.qualifiedStateOption.rule⟩
def extraFundingTax : Article "CA:24612" := ⟨Pension.noFundingTax.rule⟩
def esop (year : Nat) (sClass : Bool) :=
  (!(year ≥ 1998 && sClass),year ≥ 1995 && !(year ≥ 1998 && sClass))
def esopLimit : Article "CA:24611" :=
  ⟨direct (fun _ => true) (fun x : Nat × Bool => esop x.1 x.2)⟩

theorem classification_matters (y : Nat) (h : y ≥ 1998) :
    esop y true = (false,false) ∧ esop y false = (true,true) := by
  have k : y ≥ 1995 := by omega
  simp [esop,h,k]

def reclass : Article "CA:23504" :=
  ⟨direct (fun s : Nat × Nat => s.1 ≤ s.2) (fun q => if q.1 == q.2 then 2 else 3)⟩

structure AdjustmentPeriod where
  chapterThree : Nat
  chapterTwoSamePeriod : Nat
  misposted : List (Date × Nat)

def offsetPeriod (s : AdjustmentPeriod) := (s.chapterThree-s.chapterTwoSamePeriod,s.misposted)
def priorPaid : Article "CA:23503" := ⟨direct (fun _ => true) offsetPeriod⟩

def terminationBlocked : Article "CA:23561" := ⟨direct
  (fun s : Bool × Bool => s.1 && s.2) (fun _ => "barDissolutionShorteningOrSurrender")⟩

structure Years where
  fromDay : Date
  throughDay : Date
  statutoryChange : Date
  afterNamedDay : Bool
  isRepeal : Bool
  lawAffectsThisCalculation : Bool
  exceptionIncluding1fOr1i : Bool
  oldYearFull : Nat
  newYearFull : Nat
  paidUnderOld : Nat
  noticeAndDemand : Bool
  deriving Repr, ToJson, FromJson

def effective (y : Years) :=
  if y.afterNamedDay then California.Statute.plusDays 1 y.statutoryChange else y.statutoryChange

def spans (ca : Bool) (s : Years) :=
  let c := effective s
  s.lawAffectsThisCalculation && !s.exceptionIncluding1fOr1i &&
  s.fromDay.valid && s.throughDay.valid && s.statutoryChange.valid &&
  s.fromDay.stamp < c.stamp && c.stamp ≤ s.throughDay.stamp &&
  (!ca || (s.fromDay.year+1 == s.throughDay.year && c.stamp == s.throughDay.year*10000+101))

structure Weighted where
  beforeDays : Nat
  onOrAfterDays : Nat
  numerator : Nat
  weightedTax : Nat
  stateRefundOrCredit : Nat
  stateDueOnDemand : Nat
  deriving Repr, DecidableEq, ToJson

/-- Use liabilities on the ENTIRE income, carry the numerator
    and round the final sum once. Same numerator can weight
    references to the top rate (§15(e)). -/
def weighted (ca : Bool) (s : Years) :=
  let left := civilDay (effective s)-civilDay s.fromDay
  let right := civilDay s.throughDay+1-civilDay (effective s)
  let amounts := left*s.oldYearFull+right*(if s.isRepeal then 0 else s.newYearFull)
  let tax := DRD.ratio 1 (left+right) amounts
  Weighted.mk left right amounts tax (if ca then s.paidUnderOld-tax else 0)
    (if ca && s.noticeAndDemand then tax-s.paidUnderOld else 0)

def rateYear : Article "US:15" := ⟨direct (spans false) (weighted false)⟩
def consecutive : Article "CA:24251" := ⟨direct (spans true) (weighted true)⟩

theorem days_cover (ca : Bool) (s : Years) (i : civilDay s.fromDay ≤ civilDay (effective s))
    (j : civilDay (effective s) ≤ civilDay s.throughDay) :
    (weighted ca s).beforeDays + (weighted ca s).onOrAfterDays =
      civilDay s.throughDay+1-civilDay s.fromDay := by simp only [weighted]; omega

def notice2018 (amt : Bool) : Years :=
  ⟨⟨2017,7,1⟩,⟨2018,6,30⟩,⟨2017,12,31⟩,true,amt,true,false,
    if amt then 400000 else 340000,210000,0,false⟩

theorem statutory_example :
    (weighted false (notice2018 false)).weightedTax = 275534 ∧
    (weighted false (notice2018 true)).weightedTax = 201644 := by decide +kernel

end TaxLaw.SmallFirm
