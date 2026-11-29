import TaxLaw.LossTimeline
namespace TaxLaw.CarryLaw
open Lean
open Loss
/-- §24416.21(f)–(g). Facts include the year end for the gain
    transaction. An amended return claiming this relief is deemed
    a timely filed original. Strict date cutoffs. -/
structure Chapter11 where
 endedBusinessOrFinalYear : California.Date
 yearOfTransferEnded : California.Date
 gainOnSubstantiallyAllAssets : Bool
 offsetWithExistingNOL : Bool
 underTitle11Chapter11Plan : Bool
 amendedClaim : Bool
 deriving Repr,FromJson,ToJson
def qualified11 (x : Chapter11) :=
 x.endedBusinessOrFinalYear.valid && x.yearOfTransferEnded.valid &&
 x.endedBusinessOrFinalYear.stamp<20080828 && x.yearOfTransferEnded.stamp<20080828 &&
 x.gainOnSubstantiallyAllAssets && x.offsetWithExistingNOL && x.underTitle11Chapter11Plan
def oldAmendment (x : Chapter11) := (qualified11 x,qualified11 x && x.amendedClaim)
theorem timely_original (x : Chapter11) (v : Bool × Bool) :
 some (oldAmendment x)=some v ↔
 (v.1=true ↔ x.endedBusinessOrFinalYear.valid ∧ x.yearOfTransferEnded.valid ∧
   x.endedBusinessOrFinalYear.stamp<20080828 ∧ x.yearOfTransferEnded.stamp<20080828 ∧
   x.gainOnSubstantiallyAllAssets ∧ x.offsetWithExistingNOL ∧ x.underTitle11Chapter11Plan) ∧
 (v.2=true ↔ v.1 ∧ x.amendedClaim) := by
 have h : qualified11 x=true ↔ x.endedBusinessOrFinalYear.valid ∧ x.yearOfTransferEnded.valid ∧
   x.endedBusinessOrFinalYear.stamp<20080828 ∧ x.yearOfTransferEnded.stamp<20080828 ∧
   x.gainOnSubstantiallyAllAssets ∧ x.offsetWithExistingNOL ∧ x.underTitle11Chapter11Plan:=by
     simp [qualified11,and_assoc]
 rw [←h];cases v; simp [oldAmendment];grind

-- Choose the provision being tested. Other prohibitions apply
-- independently. MAGI is before any §172 deduction. Partnerships
-- and S corporations include direct and indirect interests.
structure Incomes where
 tradeDirectAndThroughPS : Int
 rentalNet : Int
 farmingNet : Int
 adjustedGrossBeforeNOL : Int
 incomeSubjectToCompanyTax : Int
 preapportionedAllMembersAfterStateChanges : List Int
 deriving Repr,FromJson,ToJson
def meansTest (corp : Bool) (a : Incomes) : Int × Int :=
 if corp then (a.incomeSubjectToCompanyTax,a.preapportionedAllMembersAfterStateChanges.sum)
 else (a.tradeDirectAndThroughPS+a.rentalNet+a.farmingNet,a.adjustedGrossBeforeNOL)
theorem right_taxpayer (corp : Bool) (a : Incomes) (v : Int × Int) :
 some (meansTest corp a)=some v ↔
 (corp → v.1=a.incomeSubjectToCompanyTax ∧ v.2=a.preapportionedAllMembersAfterStateChanges.sum) ∧
 (¬corp → v.1=a.tradeDirectAndThroughPS+a.rentalNet+a.farmingNet ∧ v.2=a.adjustedGrossBeforeNOL) := by
 cases v;cases corp <;> simp [meansTest, eq_comm]

inductive Freeze where
 | first | recession | pandemic | recent
 deriving Repr,DecidableEq
def within (f : Freeze) (n : Nat) : Bool :=
 match f with
 | .first => 2002≤n && n<2004
 | .recession => 2008≤n && n<2012
 | .pandemic => 2020≤n && n<2022
 | .recent => 2024≤n && n<2027
structure PauseYear where
 claimYear : Nat
 origin : Nat
 incomes : Incomes
 availableWithoutSuspension : Nat
 protectedDisaster : Bool
 sufficientFundsDeterminedByMay14 : Bool
 annualBudgetRelease : Bool
 relief11 : Option Chapter11
 deriving Repr,ToJson,FromJson
def exempt08 (corp : Bool) (x : PauseYear) :=
 (2013≤x.origin && x.origin≤2018 && x.claimYear<x.origin) ||
 (corp && x.relief11.any qualified11)
def holdFor (f : Freeze) (corp : Bool) (x : PauseYear) :=
 let t:=meansTest corp x.incomes
 within f x.claimYear && !(f==.recession && exempt08 corp x) &&
 blocked x.claimYear x.protectedDisaster
   ⟨corp,t.1,t.2,x.sufficientFundsDeterminedByMay14,x.annualBudgetRelease⟩
def Meets (f : Freeze) (corp : Bool) (x : PauseYear) :=
 let a:=meansTest corp x.incomes
 let high:=a.1≥1000000 ∧ (corp ∨ a.2≥1000000)
 ¬x.protectedDisaster ∧
 match f with
 | .first => 2002≤x.claimYear ∧ x.claimYear≤2003
 | .recession => ¬exempt08 corp x ∧
       ((2008≤x.claimYear ∧ x.claimYear≤2009 ∧ a.1≥500000) ∨
        (2010≤x.claimYear ∧ x.claimYear≤2011 ∧ a.2≥300000))
 | .pandemic => 2020≤x.claimYear ∧ x.claimYear≤2021 ∧ high
 | .recent => 2024≤x.claimYear ∧ x.claimYear≤2026 ∧ high ∧
       (x.claimYear=2024 ∨ ¬x.sufficientFundsDeterminedByMay14 ∨ ¬x.annualBudgetRelease)
theorem all_thresholds (f : Freeze) (corp : Bool) (x : PauseYear) :
 holdFor f corp x=true ↔ Meets f corp x := by
 cases f <;>simp [holdFor,Meets,within,blocked,jointTest] <;>grind

def yearsExtra (f : Freeze) (origin : Nat) :=
 match f with
 | .first=>historical origin true false false
 | .recession=>historical origin false true false
 | .pandemic=>historical origin false false true
 | .recent=>Corp.extensionYears origin true
-- Report the extension for this ENTIRE suspension if triggered in
-- this year. Never sum these numbers across years in the same freeze.
def stay (f : Freeze) (corp : Bool) (x : PauseYear) :=
 if holdFor f corp x && 0<x.availableWithoutSuspension
 then (x.availableWithoutSuspension,yearsExtra f x.origin) else (0,0)
def extra (f : Freeze) (n : Nat) :=
 match f with
 | .first=>min 2 (2003-n)
 | .recession=>min 4 (2011-n)
 | .pandemic=>min 3 (2022-n)
 | .recent=>min 3 (2026-n)
theorem extension_table (f : Freeze) (n : Nat) : yearsExtra f n=extra f n:=by
 cases f <;>simp [yearsExtra,extra,historical,Corp.extensionYears];grind
theorem no_denial_no_extension (f : Freeze) (corp : Bool) (x : PauseYear) (r : Nat × Nat) :
 some (stay f corp x)=some r ↔
 (Meets f corp x ∧ 0<x.availableWithoutSuspension ∧ r.1=x.availableWithoutSuspension ∧ r.2=extra f x.origin) ∨
 ((¬Meets f corp x ∨ x.availableWithoutSuspension=0) ∧ r=(0,0)) := by
 rw [← all_thresholds]
 cases r;cases e:holdFor f corp x <;>simp [stay,e,extension_table] <;>grind
def recovery11 : Chapter11 := ⟨⟨2008,8,27⟩,⟨2008,7,31⟩,true,true,true,true⟩
def nearOne (n : Nat) : PauseYear :=
 ⟨n,n-2,⟨970000,20000,10000,1000000,1000000,[180000,120000]⟩,60000,false,true,false,none⟩
end TaxLaw.CarryLaw
