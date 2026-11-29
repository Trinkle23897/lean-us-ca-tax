import TaxLaw.DelayingInstallments
namespace TaxLaw.DamageLaw
open Lean
open Parcel California
structure OnSupplement where
 eligibleCountyWithDeferralOrdinance : Bool
 qualifyingOwnerAndProperty : Bool
 supplementalReassessed75 : Bool
 inCurrentFiscalYear : Bool
 unpaidAndNotDelinquent : Bool
 lastDateDamaged : Date
 february1986StormOrFlood : Bool
 resultingDamage : Nat
 claimWithAssessor : Option Date
 correctedBillMailed : Option Date
 delinquentOnOriginalNextOrSecondIf1986 : Date
 deriving Repr,FromJson,ToJson
def fileBy (past : Bool) (s : OnSupplement) : Date :=
 if past then ⟨1986,4,10⟩ else nextPay s.lastDateDamaged
def grantedSupplement (past : Bool) (s : OnSupplement) :=
 s.eligibleCountyWithDeferralOrdinance && s.qualifyingOwnerAndProperty && s.supplementalReassessed75 &&
 s.unpaidAndNotDelinquent && submittedBy (fileBy past s) s.claimWithAssessor &&
 (if past then s.february1986StormOrFlood && s.resultingDamage≥10000 else s.inCurrentFiscalYear)
def supplemental (past : Bool) (s : OnSupplement) :=
 let g:=grantedSupplement past s
 (g,if g then s.correctedBillMailed.map (fun m=>later (Procedure.monthEndAfter m 1) s.delinquentOnOriginalNextOrSecondIf1986)
    else none)
theorem optional_ordinance (past : Bool) (s : OnSupplement) (v : Bool × Option Date) :
 some (supplemental past s)=some v ↔
 (v.1 ↔ s.unpaidAndNotDelinquent ∧ s.eligibleCountyWithDeferralOrdinance ∧ s.supplementalReassessed75 ∧
    s.qualifyingOwnerAndProperty ∧ (if past then s.resultingDamage≥10000 ∧ s.february1986StormOrFlood=true
                                       else s.inCurrentFiscalYear=true) ∧
    submittedBy (if past then ⟨1986,4,10⟩ else nextPay s.lastDateDamaged) s.claimWithAssessor) ∧
 v.2=(if ¬v.1 then none else s.correctedBillMailed.map
    (fun m=>later (Procedure.monthEndAfter m 1) s.delinquentOnOriginalNextOrSecondIf1986)) := by
 rcases v with ⟨g,d⟩
 cases past <;>simp [supplemental,grantedSupplement,fileBy] <;>grind
def addRoll (past : Bool) : OnSupplement :=
 let n:=if past then 1986 else 2025
 ⟨true,true,true,true,true,⟨n,2,21⟩,past,10000,some ⟨n,4,10⟩,some ⟨n,5,24⟩,⟨n,4,10⟩⟩
-- Both objectives stated in §190, no independent grant of relief.
def objectives (x : Bool × Nat) := (x.1,x.2==1985)
theorem flooding_fiscal_year (x : Bool × Nat) (v : Bool × Bool) :
 some (objectives x)=some v ↔ v.1=x.1 ∧ (v.2 ↔ x.2=1985) := by
 rcases v with ⟨a,b⟩;simp [objectives];grind
structure SecondDeferred where
 eligibleCounty : Bool
 localOrdinancePostponesSecondRegular : Bool
 includesPreceding : Bool
 precedingDeferredUnder194point1 : Bool
 secondConsecutiveRegular : Date
 governorReimbursementInSameEmergencyProclamation : Bool
 deriving Repr,FromJson,ToJson
def afterSecond (x : SecondDeferred) :=
 let b:=x.eligibleCounty && x.localOrdinancePostponesSecondRegular
 (if b then some (nextPay x.secondConsecutiveRegular) else none,
 b && x.includesPreceding && x.precedingDeferredUnder194point1,
 b && x.governorReimbursementInSameEmergencyProclamation)
theorem also_previous (x : SecondDeferred) (v : Option Date × Bool × Bool) :
 some (afterSecond x)=some v ↔
 if ¬x.eligibleCounty ∨ ¬x.localOrdinancePostponesSecondRegular then v=(none,false,false) else
 v.1=some (nextPay x.secondConsecutiveRegular) ∧
 (v.2.1 ↔ x.precedingDeferredUnder194point1 ∧ x.includesPreceding) ∧
 v.2.2=x.governorReimbursementInSameEmergencyProclamation := by
 rcases v with ⟨a,b,c⟩;simp [afterSecond];grind
end TaxLaw.DamageLaw
