import TaxLaw.PeriodElections
import TaxLaw.MethodChanges
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr,ToJson,FromJson for Accounts.Method, Accounts.Practice, Accounts.Control, Accounts.Correction

/-- Evaluate each separately kept business. If the ordinary method
    fails, the authority must choose one reflecting income. -/
structure KeepingBooks where
   books : Accounts.Practice
   numberOfSeparateTrades : Nat
   authorityFindsSoughtMethodClearlyReflectsIncome : Bool
   otherMethodRestrictionsAllowIt : Bool
   deriving Repr,ToJson,FromJson

structure BookTreatment where
   agencyDeterminesMethod : Bool
   methodPermissible : Bool
   lackOfConsentCannotPreventOrDiminishPenalty : Bool
   separateMethodsPossible : Bool
   deriving Repr,ToJson,DecidableEq

def businessMethod (x : KeepingBooks) : BookTreatment :=
   let a := Accounts.regularAdvice x.books
   let agency := a.1
   let p := if agency && x.authorityFindsSoughtMethodClearlyReflectsIncome then
     {x.books with separateAuthority := true} else x.books
   ⟨agency,x.otherMethodRestrictionsAllowIt && (!agency || x.authorityFindsSoughtMethodClearlyReflectsIncome) &&
       (Accounts.regularAdvice p).2.1,a.2.2,x.numberOfSeparateTrades>1⟩

def eligibleBooks (s : Accounts.Practice) :=
   match s.sought with
   | .cash => !s.cashBanned
   | .accrual => true
   | _ => s.permittedSpecial

theorem separate_books_and_change (x : KeepingBooks) (v : BookTreatment) :
   some (businessMethod x)=some v ↔
     let p := x.books
     (v.agencyDeterminesMethod ↔ p.previous.isNone ∨ ¬p.clearlyReflects) ∧
     (v.methodPermissible ↔
       eligibleBooks p ∧ x.otherMethodRestrictionsAllowIt ∧
       ((v.agencyDeterminesMethod ∧ x.authorityFindsSoughtMethodClearlyReflectsIncome) ∨
       (¬v.agencyDeterminesMethod ∧ (p.previous=some p.sought ∨ p.previousConsentToChange ∨ p.separateAuthority)))) ∧
     (v.lackOfConsentCannotPreventOrDiminishPenalty ↔ ¬p.previousConsentToChange ∧ ¬p.requestFiled) ∧
     (v.separateMethodsPossible ↔ 2≤x.numberOfSeparateTrades) := by
    have advice (a : Accounts.Practice) : Accounts.regularAdvice a =
         (a.previous.isNone || !a.clearlyReflects, eligibleBooks a &&
         (a.previous == some a.sought || a.previousConsentToChange || a.separateAuthority),
            !a.requestFiled && !a.previousConsentToChange) := by rfl
    have authorized : eligibleBooks {x.books with separateAuthority := true} =
        eligibleBooks x.books := by rfl
    have prop : ∀ b c : Bool, (b=c) ↔ (c ↔ b) := by decide +kernel
    rcases v with ⟨a,b,c,d⟩
    simp only [businessMethod, advice, Option.some.injEq, BookTreatment.mk.injEq]
    rw [prop _ a,prop _ b, prop _ c, prop _ d]
    clear prop
    split <;> cases hv : x.books.previous <;> cases hr : x.books.clearlyReflects <;>
       simp_all <;> grind

def movingToAccrual (consent : Bool) : KeepingBooks :=
    ⟨⟨some .cash,true,.accrual,consent,false,false,false,consent⟩,2,false,true⟩

def allocationApplies (ca : Bool) (c : Accounts.Control) :=
   Accounts.controlled c && !(ca && c.waterEdgeOverride)
def relatedAccounts (ca : Bool) (c : Accounts.Control) :=
   if allocationApplies ca c then some (Accounts.allocation c) else none

theorem control_and_valuation (ca : Bool) (p : Accounts.Control) (v : Bool × Bool × Bool) :
   relatedAccounts ca p=some v ↔
     2 ≤ p.persons ∧ p.commonDirectOrIndirect ∧ (¬ca ∨ ¬p.waterEdgeOverride) ∧
     v.1=p.requiredPreventEvasionOrReflect ∧ v.2.1=p.intangibleTransferredOrLicensed ∧
     (v.2.2 ↔ v.2.1 ∧ p.bestIsAggregateOrRealisticAlternative) := by
   rcases v with ⟨_,_,_⟩
   simp [relatedAccounts,allocationApplies,Accounts.controlled,Accounts.allocation]; grind

def correctiveAmounts (ca : Bool) (x : Accounts.Correction) :=
   if x.differentMethod && x.regulatedPeriod>0 then some (Accounts.catchup ca x) else none

theorem conversion_period (ca : Bool) (s : Accounts.Correction) (v : Int × Nat) :
    correctiveAmounts ca s=some v ↔ s.differentMethod ∧ 0<s.regulatedPeriod ∧
     v.1 = s.omittedLessDuplicate+(if s.taxpayerInitiated then s.preStatuteAmount else 0) ∧
     let special := ¬ca ∧ s.revocationEligible ∧ s.attributableToRevocation
     (special ∧ v.2=6) ∨ (¬special ∧ v.2=s.regulatedPeriod) := by
    rcases v with ⟨_,_⟩
    simp [correctiveAmounts,Accounts.catchup]; grind

structure HistoricalAdjustment where
   electedLastPre1990 : Bool
   compelledByAmendments : Bool
   netChapter13Adjustment : Int
   suspenseAtClose : Nat
   ordinaryPeriod : Nat
   deriving Repr,ToJson,FromJson

def fromSuspense (p : HistoricalAdjustment) : Option (Int × Nat) :=
   if p.electedLastPre1990 && p.compelledByAmendments && p.ordinaryPeriod>0 then
    some (p.netChapter13Adjustment-p.suspenseAtClose,min 2 p.ordinaryPeriod)
   else none

/-- A result entails deemed taxpayer initiation and FTB consent.
    Divide the numerator by its denominator for each period,
    commencing in the year following the last pre-1990 year. -/
theorem annual_adjustment (s : HistoricalAdjustment) (v : Int × Nat) :
    fromSuspense s=some v ↔
    s.electedLastPre1990 ∧ s.compelledByAmendments ∧
       v.1+s.suspenseAtClose=s.netChapter13Adjustment ∧
       ((s.ordinaryPeriod=1 ∧ v.2=1) ∨ (s.ordinaryPeriod≥2 ∧ v.2=2)) := by
    cases v; simp [fromSuspense]; grind
end TaxLaw.EntityIncomeLaw
