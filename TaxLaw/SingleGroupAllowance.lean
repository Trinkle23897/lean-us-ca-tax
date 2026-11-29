import TaxLaw.AffiliateIncome
import TaxLaw.Affiliated
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
structure Component where
   companyKey : Nat
   personalService535c2B : Bool
   agreedDollars : Nat
   deriving Repr,ToJson,FromJson
structure ApportionLimit where
   period : MeasuringYear
   shortYear : Bool
   separateFilersComponentStatusDeterminedIncluding1563b : Bool
   rosterAsOf : Date
   group : List Component
   authorizedUnequalPlanInForce : Bool
   deriving Repr,ToJson,FromJson
def endDec (x : ApportionLimit) : Date := ⟨x.period.begins.year,12,31⟩
def inDecember (x : ApportionLimit) :=
    decide ((endDec x).stamp ≤ x.period.ends.stamp)
def limitFor (x : ApportionLimit) := Elections.oneGroupLimit (x.group.any Component.personalService535c2B)
def usePlan (x : ApportionLimit) := x.authorizedUnequalPlanInForce && inDecember x
def completeGroup (x : ApportionLimit) :=
    annualPeriod x.period && x.period.ends.stamp < (x.period.begins.year+1)*10000+1231 &&
    (inDecember x || x.shortYear) && x.separateFilersComponentStatusDeterminedIncluding1563b &&
    x.rosterAsOf == (if inDecember x then endDec x else x.period.ends) &&
    !x.group.isEmpty && decide (x.group.map Component.companyKey).Nodup &&
    (!usePlan x || (x.group.map Component.agreedDollars).sum == limitFor x)
structure Allotted where
   for1563b : Date
   singleAmount : Nat
   planUsed : Bool
   commonDenominator : Nat
   numeratorByCompany : List (Nat × Nat)
   deriving Repr,ToJson,DecidableEq
def allotment (x : ApportionLimit) : Allotted :=
  let plan := usePlan x
  let g := limitFor x
  ⟨x.rosterAsOf,g,plan,if plan then 1 else x.group.length,
    x.group.map fun u => (u.companyKey,if plan then u.agreedDollars else g)⟩
def shared (x : ApportionLimit) := if completeGroup x then some (allotment x) else none
def AsOf (x : ApportionLimit) (y : Allotted) :=
    completeGroup x ∧ y.for1563b = (if (endDec x).stamp ≤ x.period.ends.stamp then endDec x else x.period.ends) ∧
    y.singleAmount = (if ∃ u ∈ x.group, u.personalService535c2B then 150000 else 250000) ∧
    (y.planUsed ↔ (endDec x).stamp ≤ x.period.ends.stamp ∧ x.authorizedUnequalPlanInForce) ∧
    y.commonDenominator = (if y.planUsed then 1 else x.group.length) ∧
    y.numeratorByCompany = x.group.map (fun u => (u.companyKey,if y.planUsed then u.agreedDollars else y.singleAmount))
theorem one_allowance (x : ApportionLimit) (y : Allotted) :
    shared x = some y ↔ AsOf x y := by
   have t (q : completeGroup x) :
    x.rosterAsOf = if (endDec x).stamp ≤ x.period.ends.stamp then endDec x else x.period.ends := by
     simp [completeGroup,inDecember] at q;grind
   by_cases h : completeGroup x
   · have L : limitFor x = if ∃ u ∈ x.group, u.personalService535c2B then 150000 else 250000 := by
       simp [limitFor,Elections.oneGroupLimit]
     have R : usePlan x ↔ (endDec x).stamp ≤ x.period.ends.stamp ∧ x.authorizedUnequalPlanInForce := by
       simp [usePlan,inDecember,and_comm]
     rcases y with ⟨a,b,c,d,m⟩
     simp only [AsOf,shared,h,allotment,←L,←R,←t h,↓reduceIte,Option.some.injEq,
                Allotted.mk.injEq,true_and]
     grind
   · simp [shared,AsOf,h]
theorem fully_distributed (x : ApportionLimit) (y : Allotted) (ok : shared x = some y) :
    y.commonDenominator > 0 ∧ (y.numeratorByCompany.map Prod.snd).sum =
     y.singleAmount*y.commonDenominator := by
    simp [shared] at ok
    obtain ⟨h,rfl⟩ := ok
    simp [completeGroup] at h
    have many (us : List Component) (g : Nat) : (us.map fun _ => g).sum = g*us.length := by
       induction us with
       | nil => simp
       | cons a r ih => simp [ih,Nat.mul_succ,Nat.add_comm]
    cases p : usePlan x <;> simp [allotment,p,Function.comp_def,many] <;> grind
end TaxLaw.EnterpriseLaw
