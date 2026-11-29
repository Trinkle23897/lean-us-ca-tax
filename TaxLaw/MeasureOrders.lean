import TaxLaw.MeasuringBasis
namespace TaxLaw.EnterpriseLaw
open Lean
open Franchise (Industry)
structure MeasureCase where
   kind : Kind
   doingBusiness : Bool
   exemptOrProtectedAsToNetMeasure : Bool
   chapterTwoShortExclusion : Bool
   ratePeriod : MeasuringYear
   calendar : Accounting
   confirmedUniformRatePeriodForMeasures : Bool
   bases : Bases
   deriving Repr,ToJson,FromJson
def annualFacts (x : MeasureCase) :=
   x.confirmedUniformRatePeriodForMeasures && annualPeriod x.ratePeriod &&
    (x.calendar.taxYearStarts ≥ 1973 ||
       (x.calendar.taxYearStarts == 1972 && x.calendar.startsHere && !x.calendar.endsHere)) &&
    (!x.calendar.straddles1999ToFirstPost1999Year || x.calendar.taxYearStarts == 2000) &&
    if x.calendar.taxYearStarts ≥ 2000 then x.ratePeriod.begins.year == x.calendar.taxYearStarts
    else x.ratePeriod.begins.year ≤ x.calendar.taxYearStarts &&
      x.calendar.taxYearStarts ≤ x.ratePeriod.ends.year+1
def taxableHere (k : Industry) (x : MeasureCase) :=
    k == classify x.kind && x.doingBusiness &&
       !x.exemptOrProtectedAsToNetMeasure && !x.chapterTwoShortExclusion
structure AmountDue where
  companyRate : Rate
  yearsCounted : Measure
  regularIncludingMinimum : Nat
  deriving Repr,ToJson,DecidableEq
def annualDecision (k : Industry) (special : Bool) (x : MeasureCase) : Option (Option AmountDue) :=
   if !annualFacts x then none else
   if !taxableHere k x || (special && x.calendar.straddles1999ToFirstPost1999Year) then some none
   else (rateFor (k != .operating) x.ratePeriod).map fun y =>
       let t := basis k x.calendar
       some ⟨y,t,annualBill x.bases y.basisPoints t⟩
def Chargeable (k : Industry) (sub : Bool) (x : MeasureCase) :=
    IsIndustry x.kind k ∧ x.doingBusiness ∧ ¬x.exemptOrProtectedAsToNetMeasure ∧
     ¬x.chapterTwoShortExclusion ∧ ¬(sub ∧ x.calendar.straddles1999ToFirstPost1999Year)
def TaxMeasure (k : Industry) (sub : Bool) (x : MeasureCase) (v : Option AmountDue) :=
   annualFacts x ∧ match v with
   | none => ¬Chargeable k sub x
   | some c => Chargeable k sub x ∧ RateApplies (k != .operating) x.ratePeriod c.companyRate ∧
       Uses k x.calendar c.yearsCounted ∧
        c.regularIncludingMinimum = annualBill x.bases c.companyRate.basisPoints c.yearsCounted
theorem imposed_for_year (k : Industry) (sub : Bool) (x : MeasureCase) (v : Option AmountDue) :
   annualDecision k sub x = some v ↔ TaxMeasure k sub x v := by
   have h : (!taxableHere k x || (sub && x.calendar.straddles1999ToFirstPost1999Year)) ↔
       ¬Chargeable k sub x := by
     simp [taxableHere,Chargeable,←classified_as];grind
   unfold TaxMeasure annualDecision
   cases v with
   | none =>
     simp only [h]; cases rateFor (k != .operating) x.ratePeriod <;> grind
   | some c =>
     rcases c with ⟨p,t,m⟩
     simp only [h,←selected_rate,←basis_by_year]
     cases rateFor (k != .operating) x.ratePeriod <;> grind
end TaxLaw.EnterpriseLaw
