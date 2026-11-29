import TaxLaw.Market
import TaxLaw.Procedure

namespace TaxLaw.SalesAct
open California SourceReading Lean

-- In each pair, sale acts on gross receipts for the privilege of
-- retailing. Use acts on the sales price for storage, use or
-- consumption. Facts concern the relevant transaction only.
-- Unless otherwise stated rates are parts per million.
def temporary5 (d : Date) := 19891201 ≤ d.stamp && d.stamp < 19910101
def earlySale : Article "CA:6051.1" := ⟨direct temporary5 (fun _ => 50000)⟩
def earlyUse : Article "CA:6201.1" := ⟨direct temporary5 (fun _ => 50000)⟩

def nextQuarter (d : Date) : Date :=
  if d.quarter == 4 then ⟨d.year+1,1,1⟩ else ⟨d.year,3*d.quarter+1,1⟩

structure RevenueFund where
  transactionDate : Date
  directorFindsExcess2011Through2016 : Bool
  noticeOfFinalAdverseDecision : Option Date
  netAt10625PPM : Nat
  newTaxDeposited : Nat

def freezeAllocation (z : RevenueFund) :=
  z.directorFindsExcess2011Through2016 && 20110701 ≤ z.transactionDate.stamp &&
    z.transactionDate.stamp ≤ 20160630

def publicSafety (z : RevenueFund) := if freezeAllocation z then none else
  some (z.netAt10625PPM-z.newTaxDeposited)

-- §.15 allocates proceeds already in the §6051/6201 rate.
-- The additional .2 revenues are a separate deposit to §17600.
def earmarkSale : Article "CA:6051.15" := ⟨direct (fun _ => true) publicSafety⟩
def earmarkUse : Article "CA:6201.15" := ⟨direct (fun _ => true) publicSafety⟩

def realignment (z : RevenueFund) :=
  19910715 ≤ z.transactionDate.stamp && !z.noticeOfFinalAdverseDecision.any
    (fun day => (nextQuarter day).stamp ≤ z.transactionDate.stamp)
def localFund (z : RevenueFund) := (5000,"W&I §17600",freezeAllocation z)

def localSale : Article "CA:6051.2" := ⟨direct realignment localFund⟩
def localUse : Article "CA:6201.2" := ⟨direct realignment localFund⟩

-- November 1 certifications take effect the following Jan 1.
-- The estimate excludes designated quarter-cent receipts.
-- The §.45 determination is annual and supersedes §.4.
structure Reserve where
  yearOfCertificate : Nat
  operativeThisNov : Bool
  formerBalance : Nat
  formerGeneral : Nat
  forecastBalanceExcludingQuarterCent : Nat
  forecastGeneral : Nat
  directorFoundThreePercentExcludingTax : Bool
  mayThroughSeptemberActual : Nat
  mayRevisionForecast : Nat

def switchOff (x : Reserve) :=
  x.yearOfCertificate ≥ 2001 && x.directorFoundThreePercentExcludingTax &&
    x.mayThroughSeptemberActual ≥ x.mayRevisionForecast

def nextJan (x : Reserve) :=
  let prior := 25*x.formerBalance > x.formerGeneral
  let current := 25*x.forecastBalanceExcludingQuarterCent > x.forecastGeneral
  !switchOff x && (if x.operativeThisNov then !(prior && current) else !current)

def coveredQuarter (p : Date × Bool) := p.1.stamp ≥ 19910715 && p.2
def quarterSale : Article "CA:6051.3" := ⟨direct coveredQuarter (fun _ => 2500)⟩
def quarterUse : Article "CA:6201.3" := ⟨direct coveredQuarter (fun _ => 2500)⟩
def certificateSale : Article "CA:6051.4" := ⟨direct (fun x => x.yearOfCertificate ≥ 1993) nextJan⟩
def certificateUse : Article "CA:6201.4" := ⟨direct (fun x => x.yearOfCertificate ≥ 1993) nextJan⟩
def overrideSale : Article "CA:6051.45" := ⟨direct switchOff (fun x => (x.yearOfCertificate+1,0))⟩
def overrideUse : Article "CA:6201.45" := ⟨direct switchOff (fun x => (x.yearOfCertificate+1,0))⟩

theorem annual_overrides (x : Reserve) (h : switchOff x = true) :
    nextJan x = false := by simp [nextJan,h]

theorem strict_four_percent (x : Reserve) (h : switchOff x = false)
    (z : 25*x.forecastBalanceExcludingQuarterCent = x.forecastGeneral) :
    nextJan x = true := by simp [nextJan,h,z]

structure Flight where
  petroleumOrFuel : Bool
  principallyOutsideSaleCounty : Bool
  directExclusiveAuthorizedCommonCarrier : Bool

def air (x : Flight) := !x.petroleumOrFuel && x.principallyOutsideSaleCounty &&
  x.directExclusiveAuthorizedCommonCarrier
def recovery (p : Date × Date × Option Flight) :=
  let endDate := nextQuarter (Statute.plusDays 90 p.2.1)
  p.1.stamp ≥ 20040701 && p.1.stamp < endDate.stamp && !p.2.2.any air
def fiscal := direct recovery (fun _ =>
  (2500,"Net of refunds to Fiscal Recovery Fund. Excluded from specified General Fund appropriations."))

def recoverySale : Article "CA:6051.5" := ⟨fiscal⟩
def recoveryUse : Article "CA:6201.5" := ⟨fiscal⟩
def airSale : Article "CA:6051.6" := ⟨direct air (fun _ => 0)⟩
def airUse : Article "CA:6201.6" := ⟨direct air (fun _ => 0)⟩
def recession (d : Date) (extended : Bool) :=
  20090401 ≤ d.stamp && d.stamp < (if extended then 20120701 else 20110701)
def bridge : Article "CA:6201.7" := ⟨direct
  (fun p : Date × Bool => recession p.1 p.2) (fun _ => 10000)⟩

theorem expired (d : Date) (fy : d.year = 2025) (extension : Bool) :
    temporary5 d = false ∧ recession d extension = false := by
  simp [temporary5,recession,Date.stamp,fy]; split <;> omega

def composite (localRevenue quarterActive : Bool) :=
  47500 + (if quarterActive then 2500 else 0) + (if localRevenue then 5000 else 0) + 5000 + 12500

theorem no_second_earmark : composite true true = Sales.statewide := by decide +kernel

end TaxLaw.SalesAct
