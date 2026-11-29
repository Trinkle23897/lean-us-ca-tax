import TaxLaw.JointBoards
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
def perClass (values : List (List Nat)) :=
 let amounts := values.map List.sum
 (amounts,amounts.sum)
structure RollHistory where
 fiscalStart : Nat
 asOf : Date
 debtLimit2052 : Bool
 aug20Total : Nat
 lastStateNotice : Option Date
 correctedAllAtNotice : Nat
 finalLocalAdjournment : Option Date
 correctedAllAfterAdjournment : Nat
 lastEventsAndTotalsConfirmed : Bool
 deriving Repr,ToJson,FromJson
structure Current where
 since : Date
 total : Nat
 deriving Repr,ToJson,DecidableEq
def replaceBy (asOf : Date) (base : Current) (newDate : Option Date) (value : Nat) :=
 match newDate with
 | none => base
 | some d => if d.stamp>base.since.stamp && d.stamp≤asOf.stamp then ⟨d,value⟩ else base
def boardDate (h : RollHistory) := h.finalLocalAdjournment.map (California.Statute.plusDays 3)
def august (h : RollHistory) := Current.mk ⟨h.fiscalStart,8,20⟩ h.aug20Total
def effective (h : RollHistory) :=
 let base := august h
 if h.debtLimit2052 then base else
 let tmp := replaceBy h.asOf base h.lastStateNotice h.correctedAllAtNotice
 replaceBy h.asOf tmp (boardDate h) h.correctedAllAfterAdjournment
theorem unchanged_debt_basis (h : RollHistory) (b : h.debtLimit2052) :
 effective h = august h := by simp [effective,b]
def current (h : RollHistory) : Except String Current := do
 let base := august h
 let first := base.since
 let nextYear := months first 12
 let covered (d : Date) := d.valid && d.stamp>first.stamp && d.stamp<nextYear.stamp
 if !h.lastEventsAndTotalsConfirmed || !first.valid || !h.asOf.valid ||
   h.asOf.stamp<first.stamp || h.asOf.stamp≥nextYear.stamp || !h.lastStateNotice.all covered ||
   !h.finalLocalAdjournment.all (·.valid) || !(boardDate h).all covered ||
   (h.lastStateNotice.isSome && h.lastStateNotice == boardDate h &&
     h.correctedAllAtNotice != h.correctedAllAfterAdjournment) then throw "核对完整评税册、同日更正、财政年和日次"
 return effective h
def newTotals (bond : Bool) : RollHistory :=
 ⟨2025,⟨2025,12,3⟩,bond,800000000,some ⟨2025,11,20⟩,820000000,some ⟨2025,11,30⟩,815000000,true⟩
def valuationTotals : Article "CA:1646" :=
  ⟨onFacts perClass⟩
def applyChanges : Article "CA:1646.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (received1614,immediateCorrection) := q
    !received1614 || immediateCorrection)⟩
def verified : Article "CA:1647" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (augustDeadlineMet,swornDuplicate,julyUpdates,yearlyCorrectionsDaysAfterClose) := q
    augustDeadlineMet && swornDuplicate && julyUpdates && yearlyCorrectionsDaysAfterClose≤60)⟩
def showBoard : Article "CA:1648" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (required,reported) := q
    required.all reported.contains)⟩
def send : Article "CA:1649" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (prepared,promptlyController,promptlyBoard) := q
    !prepared || (promptlyController && promptlyBoard))⟩
def auditorPenalty : Article "CA:1650" :=
  ⟨onFacts (fun failsRequiredTransmission : Bool => if failsRequiredTransmission then 1000 else 0)⟩
def unsecuredRoll : Article "CA:1651" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (completed1646,immediatelyCollector) := q
    !completed1646 || immediatelyCollector)⟩
def commission : Article "CA:1716" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (necessaryBoth,certifiedToStateBoard) := q
    if necessaryBoth && certifiedToStateBoard then some ["assessor","chair","district BOE member"] else none)⟩
def technical : Article "CA:1717" :=
  ⟨onFacts (fun necessaryCommissionStaff : Bool => if necessaryCommissionStaff then some (true,false) else none)⟩
def applyStaffRules : Article "CA:1717.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (employee,staff670671673,disclosed672) := q
    !employee || (staff670671673 && disclosed672))⟩
def authority : Article "CA:1718" :=
  ⟨onFacts (fun inArticle : Bool => if inArticle then some "county board equalization" else none)⟩
def countyCharge : Article "CA:1719" :=
  ⟨onFacts (fun commissionCost : Nat => ("county charge and authority to appropriate",commissionCost))⟩
def noDelegation : Article "CA:1720" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (delegatesAppraisal,toPrivate) := q
    !(delegatesAppraisal && toPrivate))⟩
def soleRoutes : Article "CA:1721" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (byAssessor,boardAuthorizedIndividual,underThisArticle) := q
    byAssessor || boardAuthorizedIndividual || underThisArticle)⟩
def stateComparable : Article "CA:1815" :=
  ⟨onFacts CountyMarket.supports⟩
def mirrorMethods : Article "CA:1816" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (state108,sameAsAssessors) := q
    state108 || sameAsAssessors)⟩
def publishedRatios : Article "CA:1817" :=
  ⟨onFacts (fun q : Nat × Bool × Nat × Nat =>
    let (fy,localCommercialIndustrial,assessed,fair) := q
    if fy≥1987 && localCommercialIndustrial && fair>0 then some (assessed,fair) else none)⟩
def municipalReview : Article "CA:1840" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Option Date =>
    let (eligible,written,year,atypicalMail) := q
    if eligible && written then some ((atypicalMail.map (California.Statute.plusDays 60)).getD (California.Date.mk year 11 30)) else none)⟩
def correctNow : Article "CA:1841" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (properNotice,receivedByAuditor,corrected) := q
    (properNotice,if receivedByAuditor then some corrected else none))⟩
def ascertain : Article "CA:2050" :=
  ⟨direct (fun q : Bool × RollHistory => q.1) (fun q => current q.2)⟩
def fullRoll : Article "CA:2051" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (all109,subset) := q
    all109 == subset)⟩
def lastRoll : Article "CA:2052" :=
  ⟨onFacts current⟩
def after1841 : Article "CA:2053" :=
  ⟨direct (fun h : RollHistory => h.lastStateNotice.isSome) current⟩
def afterAdjournment : Article "CA:2055" :=
  ⟨direct (fun h : RollHistory => h.finalLocalAdjournment.isSome) current⟩
def publicProperty : Article "CA:2056" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (publicOrExempt,required,absent,noOtherMethod,writtenEstimate) := q
    if publicOrExempt && required && absent && noOtherMethod then some writtenEstimate else none)⟩
def excludeWaterRights : Article "CA:2125" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (officialValueAllocation,courtImpoundment,localTotal,disputedValue) := q
    if officialValueAllocation && courtImpoundment then localTotal-disputedValue else localTotal)⟩
end TaxLaw.CountyEqualization
