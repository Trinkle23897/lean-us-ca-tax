import TaxLaw.FarmingAndLandCosts
namespace TaxLaw.ExpenseLaw
open Lean
/-- §175(c)(1)(ii),(f). One assessment for district
    depreciable property, paid in full once. Amounts of the
    decision are in cents, without rounding either 10% test
    (input is whole dollars). Deferred excess runs over nine
    successor taxable years. Deductible portions still pass
    through the §175(b) limit. -/
structure DrainageShare where
 districtCharge : Nat
 assessedTaxpayer : Nat
 deriving Repr, ToJson, FromJson

structure DistrictCost where
 addToLand : Nat
 paidNow : Nat
 eachOfNextNine : Nat
 deriving Repr, DecidableEq, ToJson

def assessment (x : DrainageShare) : Option DistrictCost :=
 if x.assessedTaxpayer>x.districtCharge then none else
 let tenth := min (10*x.assessedTaxpayer) x.districtCharge
 let split := 9*tenth>50000
 some ⟨100*x.assessedTaxpayer-10*tenth,if split then tenth else 10*tenth,
       if split then tenth else 0⟩

def DistrictRule (x : DrainageShare) (d : DistrictCost) :=
 let eligible := d.paidNow+9*d.eachOfNextNine
 x.assessedTaxpayer≤x.districtCharge ∧
 d.addToLand+eligible=100*x.assessedTaxpayer ∧
 eligible≤10*x.districtCharge ∧ (d.addToLand>0 → eligible=10*x.districtCharge) ∧
 (9*eligible>500000 → 10*d.paidNow=eligible) ∧ (9*eligible≤500000 → d.eachOfNextNine=0)

theorem both_ten_percent_tests (x : DrainageShare) (v : DistrictCost) :
   assessment x=some v ↔ DistrictRule x v := by
  obtain ⟨a,b,c⟩ := v
  simp [assessment,DistrictRule];grind

/-- Succeeding years already credited. At sale include years
    ending on/before transfer; at death only years ending
    strictly before death. Returns immediate land basis and
    amounts deemed paid this year, in cents. -/
structure FinalPeriod where
 eachInCents : Nat
 yearsCredited : Nat
 died : Bool
 deriving Repr, ToJson, FromJson

def releasesTo (x : FinalPeriod) :=
 if x.yearsCredited>9 then none else
 let n := x.eachInCents*(9-x.yearsCredited)
 some (if x.died then (0,n) else (n,0))

theorem death_or_disposition (x : FinalPeriod) (v : Nat × Nat) :
   releasesTo x=some v ↔ x.yearsCredited≤9 ∧
       v.1+v.2=x.eachInCents*(9-x.yearsCredited) ∧
       (x.died → v.1=0) ∧ (¬x.died → v.2=0) := by
  obtain ⟨a,b⟩ := v
  simp [releasesTo];grind

def drain (cost : Nat) : DrainageShare := ⟨50000,cost⟩
def lastYears (death : Bool) : FinalPeriod := ⟨50000,4,death⟩

theorem assessment_excess :
  assessment (drain 555)=some ⟨0,55500,0⟩ ∧
  assessment (drain 556)=some ⟨0,5560,5560⟩ ∧
  assessment (drain 6000)=some ⟨100000,50000,50000⟩ := by decide +kernel
end TaxLaw.ExpenseLaw
