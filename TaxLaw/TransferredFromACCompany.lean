import TaxLaw.ProofOfBuiltInValue
namespace TaxLaw.SubSLaw
open Lean
open SmallFirm
/-- 2025 amount, ordinary nonnegative taxable ceiling. For installment
    years, "sold" is the date of sale. Separate transfer pool under
    (d)(8). Use limits from the controlling year, after other law.
    Evidence includes allocation to CA and any regulatory exception. -/
structure SpecialPool where
 latestUS : California.Date
 latestCA : California.Date
 becameSBy2002Chapter35 : Bool
 previouslyCIncludingPredecessor : Bool
 transferredCBasisOn : Option California.Date
 noSuccessorOrRegulatoryIssues : Bool
 sold : California.Date
 amount593e : Bool
 values : EntryValues
 gainsAndCarry : Nat
 losses : Nat
 taxableLimit : Nat
 cYearLossAndCapitalUsable : Nat
 credit34 : Nat
 cYear39Allowance : Nat
 financial : Bool
 operatingDatesBasisAndSourcingChecked : Bool
 deriving Repr,ToJson,FromJson
def starts (ca : Bool) (x : SpecialPool) :=
 x.transferredCBasisOn.getD (if ca && !x.becameSBy2002Chapter35 then x.latestCA else x.latestUS)
def lastC (ca : Bool) (x : SpecialPool) : Limit :=
 ⟨starts ca x,x.sold,x.amount593e,x.previouslyCIncludingPredecessor || x.transferredCBasisOn.isSome,
  ceiling x.values,x.gainsAndCarry,x.losses,x.taxableLimit,x.cYearLossAndCapitalUsable,
  x.credit34+x.cYear39Allowance⟩
def untilDay (ca : Bool) (x : SpecialPool) :=
 ISO.afterMonths (starts ca x) (if ca then 120 else 60)
def checkedPool (ca : Bool) (q : SpecialPool) :=
 q.operatingDatesBasisAndSourcingChecked && q.noSuccessorOrRegulatoryIssues &&
 (starts ca q).valid && (untilDay ca q).valid && q.sold.valid && q.sold.year≤2025
def withinPeriod (ca : Bool) (x : SpecialPool) :=
 (x.previouslyCIncludingPredecessor ∨ x.transferredCBasisOn.isSome) ∧
 (starts ca x).stamp≤x.sold.stamp ∧ (x.amount593e ∨ x.sold.stamp<(untilDay ca x).stamp)
def corporateGains (ca : Bool) (q : SpecialPool) :=
 if checkedPool ca q then some (gains ca q.financial (lastC ca q)) else none
def PoolClaim (ca : Bool) (q : SpecialPool) (v : Special) :=
 let positive:=if v.withinPeriod then q.gainsAndCarry-q.losses else 0
 checkedPool ca q ∧ (v.withinPeriod=true ↔ withinPeriod ca q) ∧
 v.recognized=min (min positive (ceiling q.values)) q.taxableLimit ∧
 v.usedNOL=min v.recognized q.cYearLossAndCapitalUsable ∧
 v.taxable+v.usedNOL=v.recognized ∧
 v.deferredByIncomeLimit=(if (starts ca q).stamp<19941227 ∨ v.recognized=q.taxableLimit
   then positive-q.taxableLimit else 0) ∧
 v.imposed=DRD.ratio (cRate ca q.financial) 10000 v.taxable-
     (if ca then 0 else q.credit34+q.cYear39Allowance)
theorem two_periods (ca : Bool) (q : SpecialPool) (v : Special) :
 corporateGains ca q=some v ↔ PoolClaim ca q v := by
 have m:period ca (lastC ca q)=true ↔ withinPeriod ca q:=by simp [period,lastC,withinPeriod,untilDay,and_assoc];grind
 unfold PoolClaim;dsimp only
 rw [←m]
 rcases v with ⟨a,k,l,t,d,x⟩
 simp only [corporateGains,gains]
 generalize period ca (lastC ca q)=b
 cases h:checkedPool ca q <;>cases b <;>cases a <;>simp [lastC]
 all_goals constructor <;> rintro ⟨rfl,m,n,o,p⟩ <;>grind
def windowFrom (t : Option California.Date) : SpecialPool :=
 ⟨⟨2020,1,1⟩,⟨2020,1,1⟩,false,true,t,true,⟨2025,2,17⟩,false,
  ⟨360000,210000,-15000,12000⟩,160000,22000,98000,13000,200,400,false,true⟩
def oldYears (x : Nat × Nat) : Bool × Bool :=
 (x.1<20180101 && x.2<20250101,x.1≥20020101)
theorem historic_coordination (x : Nat × Nat) (v : Bool × Bool) :
 some (oldYears x)=some v ↔
 (v.1=true ↔ x.1<20180101 ∧ x.2<20250101) ∧ (v.2=true ↔ 20020101≤x.1) := by
 rcases v with ⟨a,b⟩
 simp [oldYears];grind
end TaxLaw.SubSLaw
