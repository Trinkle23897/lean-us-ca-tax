import TaxLaw.ProtectedAcres
namespace TaxLaw.RestrictedLand
open SourceReading Procedure Merchants Lean
structure Comparable where
 acres : Nat
 adjustedToWholeDollars : Nat
 undividedQualifyingInterest : Bool
 recentSameCountyAndContractQualifies : Bool
 deriving Repr,ToJson,FromJson
def relevant (x : Comparable) := x.recentSameCountyAndContractQualifies &&
 (x.acres ≥ 150 || x.undividedQualifyingInterest)
theorem small_whole_sale (x : Comparable) (h : x.acres < 150)
 (w : x.undividedQualifyingInterest = false) : relevant x = false := by
 simp [relevant,w,Nat.not_le.mpr h]
structure Wetland where
 ordinaryHabitatContract : Bool
 salesListFourYearsDisclosed : Bool
 sales : List Comparable
 noPriorQualifyingCountySales : Bool
 ownAcres : Nat
 full1101 : Nat
 forbidCeiling : Bool
 yearsLeft : Nat
 phaseYearsAtStart : Nat
 deriving Repr,ToJson,FromJson
def weighted (w : Wetland) :=
 let samples := w.sales.filter relevant
 Value.mk (w.ownAcres * (samples.map (·.adjustedToWholeDollars)).sum)
  (samples.map (·.acres)).sum
def phase (v : Value) (full elapsed total : Nat) : Value :=
 ⟨v.top*total + (full*v.bottom-v.top)*elapsed,v.bottom*total⟩
theorem full_phase (v : Value) (full n : Nat) (h : v.top ≤ full*v.bottom) :
 (phase v full n n).top = full * (phase v full n n).bottom := by
 simp only [phase]
 rw [←Nat.add_mul, Nat.add_sub_of_le h, Nat.mul_assoc]
def wetlands (w : Wetland) : Option Value := do
 guard (w.ordinaryHabitatContract && w.salesListFourYearsDisclosed && w.yearsLeft > 0)
 let v := weighted w
 if w.noPriorQualifyingCountySales then
  guard (v.bottom == 0)
  return ⟨w.full1101,1⟩
 guard (v.bottom>0 && w.sales.all fun sale => sale.acres>0)
 let b := if w.forbidCeiling then v else capped v w.full1101
 if w.yearsLeft ≥ 10 then return b
 guard (w.yearsLeft ≤ w.phaseYearsAtStart && w.phaseYearsAtStart ≤ 10)
 -- BOE AH 521, II-61 uses elapsed years in the ten-year termination period.
 return phase b w.full1101 (10-w.yearsLeft) 10
def cancellationCents (applied consent : Bool) (nextLienDollars : Nat) :=
 if applied && consent then 6*nextLienDollars else 0
def wildlife : Article "CA:423.7" := ⟨onFacts (fun q : Wetland × Bool × Bool × Nat =>
 let (w,canceledOnOwnerApplication,consented,nextLien) := q
 (wetlands w, cancellationCents canceledOnOwnerApplication consented nextLien))⟩
def marsh (interestSale : Bool) : Wetland :=
 ⟨true,true,[⟨250,500000,false,true⟩,⟨100,340000,interestSale,true⟩],false,175,620000,false,10,9⟩
example : (wetlands {marsh false with yearsLeft := 9}).map displayCents = some 37700000 := rfl
structure WetQuote where
 comparableAcres : Nat
 assessedCents : Nat
 deriving Repr,DecidableEq,ToJson
def annualQuote (w : Wetland) : Except String WetQuote :=
 match wetlands w with
 | none => .error "核对通常生境合同、四年销售记录、合格可比交易及剩余年期"
 | some v => .ok ⟨(weighted w).bottom,displayCents v⟩
end TaxLaw.RestrictedLand
