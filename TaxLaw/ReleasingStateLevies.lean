import TaxLaw.AgencyCosts
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights Procedure
deriving instance Repr, FromJson, ToJson for TraderRights.Demand,IncomeLevy

inductive LevyQuestion where
 | sales (q : TraderRights.Demand)
 | income (q : IncomeLevy)
 | returnProperty (levied jeopardy unlawful payingUnder6832 levyAllowedByAgreement facilitateOrMutualInterest : Bool)
 | annualCap (year computedAfterIndexCents presentOperativeDollars : Nat)
 | adjustExemptions (indexAtAdjustment newIndex : Nat)
 | reimbursement (boardErrorQualifiedPaidCost respondedOrWaived : Bool)
      (mistake charge filed received : Date) (ftbExtensionThrough : Option Date)
      (reasonableCustomaryCents unreimbursedCents : Nat)
 deriving Repr, FromJson, ToJson

inductive LevyOrder where
 | outside
 | action (mustRelease advocateMayRelease saleMustWaitForWrittenExemptionNotice : Bool) (returnCeilingCents : Nat)
 | restorePropertyOrProceeds (alsoApply7096 : Bool)
 | julyCapDollars (cap : Nat)
 | indexAdjustment (due : Bool)
 | feeClaim (fileBy replyBy : Date) (eligibleMaxCents : Option Nat) (writtenReasonOnDenial : Bool)
 deriving Repr, ToJson, DecidableEq

/-- Computed amount is after applying the verified DIR inflation
    factor per §17041(h)(2). Money input at cent precision. -/
def operateNewCap (computedCents presentDollars : Nat) : Nat :=
  let operative := max 2300 presentDollars
  if computedCents≥100*(operative+100) then ((computedCents+5000)/10000)*100 else operative

theorem trigger_before_rounding (c d : Nat) (small : c<100*(max 2300 d+100)) :
  operateNewCap c d=max 2300 d := by simp [operateNewCap,Nat.not_le.mpr small]

def wageOrPropertyRelease (q : IncomeLevy) :=
  q.appropriateOrNoReasonableReductionOrProceduralError ||
  q.common.saleCostsCents > q.common.liabilityCents ||
  (q.orderOfAdvocate && q.common.advocateWelfareFinding) ||
  (q.agreedInstallments && !q.agreementAllowsLevy) ||
  q.releaseFacilitatesOrJointBestInterests ||
  (q.salaryAgreedNotCollectible && !q.discharged16301_6AndUnsatisfied)

def levyRule (k : String) : ProcedureRule LevyQuestion LevyOrder
 | .sales q => do
   guard (k=="7094")
   return ⟨true,q.jeopardy,.outside,
     .action (q.saleCostsCents>q.liabilityCents) q.advocateWelfareFinding
       (!q.writtenExemptionNoticeGiven) (maxRefund q),
     .action false false false (maxRefund q)⟩
 | .income q => do
   guard (k=="21016")
   return .onlyWhen (!q.common.jeopardy) .outside
     (.action (wageOrPropertyRelease q) q.common.advocateWelfareFinding (!q.common.writtenExemptionNoticeGiven) 0)
 | .returnProperty levied risk illegal current permission beneficial => do
   guard (k=="7094.1")
   let wrong := illegal || (current && !permission)
   return ⟨levied && !risk && (wrong || beneficial),wrong,.outside,
      .restorePropertyOrProceeds false,.restorePropertyOrProceeds true⟩
 | .annualCap year computed present => do
   guard (k=="7094" && present≥2300 && present%100==0)
   return .onlyWhen (year≥2016) .outside (.julyCapDollars (operateNewCap computed present))
 | .adjustExemptions before now => do
   guard ((k=="7095" || k=="21017") && before>0)
   return .onlyWhen (now*100>before*105) (.indexAdjustment false) (.indexAdjustment true)
 | .reimbursement qualifies answered errorDay charged filed received extension customary unpaid => do
   guard ((k=="7096" || k=="21018") && [errorDay,charged,filed,received].all (·.valid) &&
      errorDay.stamp≤charged.stamp && charged.stamp≤filed.stamp && filed.stamp≤received.stamp &&
      !extension.any (fun d => !d.valid || k != "21018"))
   let start := if k="7096" then charged else errorDay
   let deadline := later (California.Statute.plusDays 90 start) extension
   let receipt := California.Statute.plusDays 30 received
   let timely := filed.stamp≤deadline.stamp
   return .onlyWhen (timely && qualifies && answered && unpaid>0)
     (.feeClaim deadline receipt none true) (.feeClaim deadline receipt (some (min customary unpaid)) true)

def levyCosts (extra : Bool) := LevyQuestion.reimbursement true true
  ⟨2025,4,1⟩ ⟨2025,4,4⟩ ⟨2025,7,2⟩ ⟨2025,7,2⟩ (if extra then some ⟨2025,7,2⟩ else none) 3500 3500

theorem different_ninety_day_clocks :
  resolve (levyRule "7096") (levyCosts false)=some (.feeClaim ⟨2025,7,3⟩ ⟨2025,8,1⟩ (some 3500) true) ∧
  resolve (levyRule "21018") (levyCosts false)=some (.feeClaim ⟨2025,6,30⟩ ⟨2025,8,1⟩ none true) ∧
  resolve (levyRule "21018") (levyCosts true)=some (.feeClaim ⟨2025,7,2⟩ ⟨2025,8,1⟩ (some 3500) true) :=
  by decide +kernel

def welfareLevy (riskEnded : Bool) : TraderRights.Demand :=
  ⟨true,1200000,8000,true,riskEnded,198000,90,300000,260000,false⟩

theorem unused_monthly_capacity :
  maxRefund (welfareLevy false)=0 ∧ maxRefund (welfareLevy true)=40000 ∧
  maxRefund {welfareLevy true with afterReceiptDays:=91}=0 ∧
  operateNewCap 309999 3000=3000 ∧ operateNewCap 310000 3000=3100 := by decide +kernel

theorem levy_or_restore (k : String) (x : LevyQuestion) (v : LevyOrder) :
    resolve (levyRule k) x=some v ↔ permits (levyRule k) x v :=
  prescribed_effect (levyRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
