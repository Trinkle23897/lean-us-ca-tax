import TaxLaw.NetworkEarnings
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
inductive Source where
  | service | directResale | fixedOther | dividend | patronage | interest | royalty | mortgageInterest | discharged
  deriving Repr,DecidableEq,ToJson,FromJson
def amountRequired (paymentYear : Nat) : Source → Nat
  | .fixedOther | .service => if paymentYear==2025 then 600 else 2000
  | .directResale => 5000
  | .dividend | .patronage | .interest | .royalty => 10
  | .mortgageInterest | .discharged => 600
def parent : Source → String
  | .service | .directResale => "6041A"
  | .fixedOther => "6041"
  | .dividend => "6042"
  | .patronage => "6044"
  | .interest => "6049"
  | .royalty => "6050N"
  | .mortgageInterest => "6050H"
  | .discharged => "6050P"
structure Aggregate where
  source : Source
  paymentYear : Nat
  eligiblePersonsAndItemAfterRegulations : Bool
  reportingUnitDollars : Nat
  overlapOrExempt : Bool
  otherwiseOrderedForSubthresholdDividendsOrPatronage : Bool
  deriving Repr,ToJson,FromJson
def within (a : Aggregate) := a.paymentYear==2025 || a.paymentYear==2026
def basic (a : Aggregate) :=
  a.eligiblePersonsAndItemAfterRegulations && !a.overlapOrExempt &&
   (a.reportingUnitDollars ≥ amountRequired a.paymentYear a.source ||
     (a.otherwiseOrderedForSubthresholdDividendsOrPatronage && (a.source==.dividend || a.source==.patronage)))
def needs (s : String) := direct (fun x : Aggregate => parent x.source==s && within x) basic
def services : Article "US:6041A" := ⟨needs "6041A"⟩
def fixedData : Article "US:6041" := ⟨needs "6041"⟩
def dividends : Article "US:6042" := ⟨needs "6042"⟩
def patrons : Article "US:6044" := ⟨needs "6044"⟩
def investments : Article "US:6049" := ⟨needs "6049"⟩
def nonActive : Article "US:6050N" := ⟨needs "6050N"⟩
def housing : Article "US:6050H" := ⟨needs "6050H"⟩
def discharged : Article "US:6050P" := ⟨needs "6050P"⟩
theorem independent_years (w : Aggregate) (service : w.source = .service)
    (a : w.eligiblePersonsAndItemAfterRegulations) (b : !w.overlapOrExempt)
    (l : 600 ≤ w.reportingUnitDollars) (h : w.reportingUnitDollars<2000) :
    basic {w with paymentYear := 2025} = true ∧ basic {w with paymentYear := 2026} = false := by
  simp [basic,amountRequired,service,a,b,l,Nat.not_le.mpr h]
end TaxLaw.ReturnsData
