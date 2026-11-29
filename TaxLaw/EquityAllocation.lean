import TaxLaw.PensionRate
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
structure TaxAreas where
  beforeRedevelopment : Nat
  paidToAgency : Nat
  qualifyingReturnToOthers : Nat
  deriving Repr,ToJson,FromJson
def allocable (x : TaxAreas) := x.beforeRedevelopment + x.qualifyingReturnToOthers - x.paidToAgency
structure City where
  county : String
  name : String
  incorporated : Date
  existedAndDidNotLevy1977 : Bool
  year1988 : TaxAreas
  received1988 : Nat
  current : TaxAreas
  at1988NoListedServicesNorRevenueProjects : Bool
  countyGeneralShareJan1988PPM : Nat
  yearsDistributedIncludingNow : Nat
  withoutFormula : Nat
  permittedReductions : Nat
  excessAppropriations : Nat
  schools19116 : Nat
  barredFacility98l : Bool
  areaCostsReductionsAndOtherAdjustmentsSettled : Bool
  deriving Repr,ToJson,FromJson
def ventura (x : City) := x.county == "Ventura"
def orange (x : City) := x.county == "Orange" && x.existedAndDidNotLevy1977
def qualifies (x : City) := !orange x && x.name != "Foster City" && x.incorporated.stamp < 19870605 &&
    100*x.received1988 < (if ventura x then 4 else 7)*allocable x.year1988
def accelerated (x : City) := qualifies x && x.county == "Los Angeles" &&
  x.at1988NoListedServicesNorRevenueProjects && x.countyGeneralShareJan1988PPM > 650000
def nominal (x : City) := allocable x.current * 3 *
    min (if ventura x then 4 else 7) x.yearsDistributedIncludingNow
def quick (x : City) := allocable x.current * 7 * min 3 x.yearsDistributedIncludingNow
def aidAmount (x : City) :=
  if accelerated x && quick x > (x.withoutFormula+x.permittedReductions)*300 then quick x else nominal x
def eligibleFormula (x : City) := qualifies x && (ventura x || !x.barredFacility98l)
def allocation (x : City) :=
  let add := if ventura x then 0 else x.schools19116
  if eligibleFormula x then
     max (300*x.withoutFormula) (aidAmount x + 300*add - 300*(x.permittedReductions+x.excessAppropriations))
  else 300*x.withoutFormula
theorem protected_city (x : City) : x.withoutFormula*300 ≤ allocation x := by
  by_cases h : eligibleFormula x <;> simp only [allocation,h,Bool.false_eq_true, ↓reduceIte] <;> omega
theorem exact_cutoff (x : City) (same : 100*x.received1988 = (if ventura x then 4 else 7)*allocable x.year1988) :
    qualifies x = false := by simp [qualifies,same]
def taxEquity : Article "CA:98" :=
  ⟨direct (fun x : City => !ventura x && eligibleFormula x) (fun x => (allocation x,300))⟩
def independentLA : Article "CA:98.01" :=
  ⟨direct accelerated (fun x => (aidAmount x,300))⟩
def venturaEquity : Article "CA:98.02" :=
  ⟨direct (fun x : City => ventura x && eligibleFormula x) (fun x => (allocation x,300))⟩
def exceptionFoster : Article "CA:98.03" :=
  ⟨direct (fun c : City => c.name == "Foster City") (fun _ => "Excluded from §98")⟩
def orangeCities : Article "CA:98.1" :=
  ⟨direct (fun x : City × Nat => orange x.1)
     (fun x => (x.2,1000,"1983 assessed value for 1984. Carry modified prior year amounts."))⟩
def passthrough : Article "CA:98.2" :=
  ⟨direct (fun fy : Nat => decide (fy ≥ 2011)) (fun _ => "In §§98, 98.1 recognize continuing Part 1.85 passthroughs")⟩
structure Allocation where
  qualifying : Bool
  expedited : Bool
  periodsIncludingNow : Nat
  amountWithoutFormula : Nat
  finalDollarsTimes300 : Nat
  deriving ToJson,DecidableEq,Repr
def equity (x : City) : Except String Allocation := do
  if !x.incorporated.valid || orange x || !x.areaCostsReductionsAndOtherAdjustmentsSettled ||
    !(allocable x.year1988 > 0) || x.yearsDistributedIncludingNow == 0 ||
    ![x.year1988,x.current].all (fun y => y.paidToAgency ≤ y.beforeRedevelopment) ||
    x.countyGeneralShareJan1988PPM > 1000000 || x.yearsDistributedIncludingNow > 37 then
    throw "Check the ordinary 2025 §98 or §98.02 rule, historical distribution count, excluded Ventura areas and city exceptions."
  return ⟨eligibleFormula x,eligibleFormula x && accelerated x && aidAmount x > nominal x,
      x.yearsDistributedIncludingNow,x.withoutFormula,allocation x⟩
def charterCity (v : Bool) (amount : Nat) : City :=
  ⟨if v then "Ventura" else "Kern","Example",⟨1970,5,30⟩,false,⟨110000,12000,2000⟩,
    amount,⟨12000000,2400000,400000⟩,false,0,37,300000,50000,0,0,false,true⟩
end TaxLaw.Allot
