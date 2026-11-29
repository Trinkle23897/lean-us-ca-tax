import TaxLaw.BoardProperty
namespace TaxLaw.BoardRoll
open SourceReading Procedure Merchants Lean
-- One assessed component under §830. An ordinary late filing
-- and an escape penalty under §862 require separate findings.
def firstLimit (unitDevelopment : Bool) := if unitDevelopment then 45 else 30
def canExtend (unitDevelopment orderGoodCause unusual : Bool) (first supplemental : Nat) :=
 (first+supplemental==0) || (orderGoodCause && first>0 &&
 first≤firstLimit unitDevelopment && (supplemental==0 || (supplemental≤15 && unusual)))
def suspended (priorOrdinary timelyRefund timelySuit sameIssue subsequent afterDecisionPeriod : Bool) :=
 priorOrdinary && timelyRefund && timelySuit && sameIssue && subsequent && !afterDecisionPeriod
structure Missing where
 requestOn : Date
 unitDevelopment : Bool
 grantedGoodCause : Bool
 extraordinary : Bool
 firstDays : Nat
 extraDays : Nat
 closedDays : List Date
 filedOn : Option Date
 failureWillfulOrFraud : Bool
 relevantUnreportedValue : Nat
 estimatedAssessmentDollars : Nat
 sameIssueSuspension830c5 : Bool
 timelyAbatementWithBoardFinding : Bool
 deriving Repr,ToJson,FromJson
def addition (x : Missing) :=
 min 2000000000 (if x.failureWillfulOrFraud then 25*x.estimatedAssessmentDollars
                 else 10*x.relevantUnreportedValue)
theorem late_penalty_ceiling (x : Missing) : addition x ≤ 2000000000 :=
 Nat.min_le_left _ _
def statementDue (x : Missing) :=
 let base := if x.requestOn.stamp<20250101 then California.Date.mk 2025 3 1
             else California.Statute.plusDays 60 x.requestOn
 Returns.following (California.Statute.plusDays (x.firstDays+x.extraDays) base) x.closedDays
structure Late where
 deadline : Date
 filedTimely : Bool
 suspended : Bool
 addedValueBeforeReliefCents : Nat
 abatementInWholeOrPart : Bool
 deriving Repr,ToJson,DecidableEq
def late (x : Missing) : Except String Late := do
 if !x.requestOn.valid || ![2024,2025].contains x.requestOn.year || !x.closedDays.all (·.valid) ||
  !canExtend x.unitDevelopment x.grantedGoodCause x.extraordinary x.firstDays x.extraDays ||
  x.filedOn.any (fun d => !d.valid || d.stamp<x.requestOn.stamp) ||
  (x.failureWillfulOrFraud && x.timelyAbatementWithBoardFinding) then throw "核对申请、获批延期、送达、故意及减免条件"
 let some d := statementDue x | throw "找不到下一个营业日"
 let timely := x.filedOn.any (fun f => f.stamp ≤ d.stamp)
 let penalty := if timely || x.sameIssueSuspension830c5 then 0 else addition x
 return ⟨d,timely,x.sameIssueSuspension830c5,penalty,penalty>0 && x.timelyAbatementWithBoardFinding⟩
def valuationSource (day : Nat) : Missing :=
 ⟨⟨2024,12,13⟩,true,false,false,0,0,[],some ⟨2025,3,day⟩,false,350000000,360000000,false,false⟩
def penalty : Article "CA:830" :=
  ⟨onFacts late⟩
def extendFiling : Article "CA:830.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (unitDevelopment,orderGoodCause,extraordinary,first,additional) := q
    canExtend unitDevelopment orderGoodCause extraordinary first additional)⟩
end TaxLaw.BoardRoll
