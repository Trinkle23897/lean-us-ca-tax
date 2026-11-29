import TaxLaw.SaleSurplus
namespace TaxLaw.SaleProceeds
open SourceReading Procedure Merchants Lean
def adoptedBy (fy : Nat) : Date :=
 ⟨fy,if fy=1993 || fy=1994 then 10 else 7,15⟩
def requireEnd (beforeFY : Bool) (districts joint : Nat) :=
 beforeFY && districts>0 && joint≤districts && 3*joint≥2*districts
structure Teeter where
 leviedSecured : Nat
 delinquent : Nat
 reserve : Nat
 recommendedOctoberElection : Bool
 yearEnd : Bool
 agencyDelinquent : Nat
 agencySecuredTaxesAndAssessments : Nat
 resolutionAndPublicHearing : Bool
 validPlanAndApplicabilityConfirmed : Bool
 deriving Repr,ToJson,FromJson
def exceeds (due levy : Nat) : Bool := due*100>levy*3
theorem no_stop_at_three (x y : Nat) (h : x*100=y*3) : exceeds x y=false := by
 simp [exceeds,h]
def atLeastQuarter (n : Nat) := (n+3)/4
def transferable (reserve n : Nat) := reserve-atLeastQuarter n
theorem alternative_adequate (reserve n : Nat) (h : reserve≥atLeastQuarter n) :
 4*(reserve-transferable reserve n)≥n := by unfold transferable atLeastQuarter at *; omega
structure Reserve where
 mayStopAgency : Bool
 redirectFurtherCredits : Bool
 alternativeFloor : Option Nat
 alternativeDeficiency : Nat
 mayShiftToGeneral : Nat
 deriving Repr,ToJson,DecidableEq
def reserve (t : Teeter) : Except String Reserve := do
 if !t.validPlanAndApplicabilityConfirmed || t.agencyDelinquent>t.agencySecuredTaxesAndAssessments ||
   t.delinquent>t.leviedSecured then throw "Check secured base, period and county election."
 let agency := t.resolutionAndPublicHearing && exceeds t.agencyDelinquent t.agencySecuredTaxesAndAssessments
 if !t.recommendedOctoberElection then
   return ⟨agency,t.reserve*100≥t.leviedSecured,none,0,0⟩
 if !t.yearEnd then throw "Review alternative fund at fiscal year end."
 let threshold := atLeastQuarter t.delinquent
 return ⟨agency,false,some threshold,threshold-t.reserve,transferable t.reserve t.delinquent⟩
def disposition (approvedPlanResolution secured : Bool) (tax paid : Nat)
 (insufficient defaultDay today : Date) (cured : Option Date) (collectorTakesFull : Bool)
 : Option (Date × String × Nat) :=
 if !approvedPlanResolution || tax≤paid then none else
 let limit := if secured then defaultDay else months insufficient 6
 if collectorTakesFull && tax-paid≤2000 then some (limit,"paid in full",0)
 else if cured.any (fun d => d.stamp≤limit.stamp && d.stamp≤today.stamp) then
    some (limit,"late penalty base if penalty attaches",tax-paid)
 else if today.stamp≤limit.stamp then some (limit,"hold in trust and notify now",paid)
 else some (limit,if secured then "return, usual default" else "credit unsecured",paid)
def securedRoll : Article "CA:4701" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (ordinary,supplemental,accepted) := q
    ordinary || (supplemental && accepted))⟩
def adopt : Article "CA:4702" :=
  ⟨onFacts (fun q : Nat × Date × Bool × Bool × Nat × Nat =>
    let (firstFY,resolution,generalOrder,priorYearPetition,districts,petitioners) := q
    (decide (resolution.stamp≤(adoptedBy firstFY).stamp),generalOrder || requireEnd priorYearPetition districts petitioners))⟩
def extend : Article "CA:4702.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (validElection,validResolution,includeAssessment) := q
    validElection && validResolution && includeAssessment)⟩
def stopAgency : Article "CA:4702.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (procedure,hearing,resolution,overdue,agencyTotal) := q
    procedure && hearing && resolution && exceeds overdue agencyTotal)⟩
def ordinaryReserve : Article "CA:4703" :=
  ⟨direct (fun t : Teeter => !t.recommendedOctoberElection) reserve⟩
def alternativeReserve : Article "CA:4703.2" :=
  ⟨direct Teeter.recommendedOctoberElection reserve⟩
def orangeReserve : Article "CA:4703.3" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (orange,gov262205JPA,boardElected,bondsWithinAgreement) := q
    let ok := orange && gov262205JPA && boardElected
    (ok,ok && bondsWithinAgreement))⟩
def stillExtend : Article "CA:4704" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (adopted,defaulted) := q
    adopted && defaulted)⟩
def fullAdvance : Article "CA:4705" :=
  ⟨onFacts (fun q : Nat × Nat × Bool =>
    let (tax,assessments,extended) := q
    if extended then tax+assessments else tax)⟩
def firstSecond : Article "CA:4706" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (receivable,firstPenalty,secondPenalty,secondCosts) := q
    receivable+firstPenalty+secondPenalty+secondCosts)⟩
def correctionShares : Article "CA:4707" :=
  ⟨onFacts (fun q : Nat × List Nat =>
    let (proRataAmount,applicableWeights) := q
    distribute proRataAmount applicableWeights)⟩
def currentRolled : Article "CA:4708" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (apportioned,levy,costs,penalty) := q
    (if apportioned then 0 else levy,if apportioned then levy else 0,costs,penalty))⟩
def matchAccounts : Article "CA:4709" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (delinquent,corresponding,defaultList,related) := q
    delinquent==corresponding && defaultList==related)⟩
def reservePortion : Article "CA:4710" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (redemptionPenaltiesInterest,unapportionedShare,delinquentPenalty) := q
    redemptionPenaltiesInterest-unapportionedShare+delinquentPenalty)⟩
def proRataFund : Article "CA:4711" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (portion,apportioned,remainingTax,remainingAssessment) := q
    distribute portion [apportioned,remainingTax,remainingAssessment])⟩
def advanceDelinquent : Article "CA:4713" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (elected,approvedAnalyzed,taxLevy) := q
    if elected && approvedAnalyzed then some (distribute taxLevy [95,5]) else none)⟩
def advanceAssessment : Article "CA:4713.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (bothElections,approved,assmnt) := q
    if bothElections && approved then some assmnt else none)⟩
def limitsOnWithdrawal : Article "CA:4714" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (notTreasury,levyAndCollect,proportional) := q
    if notTreasury && levyAndCollect then some proportional else none)⟩
def depository : Article "CA:4715" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (legalDepositary,districtAndCountyProperResolution) := q
    legalDepositary || districtAndCountyProperResolution)⟩
def floorMandatory : Article "CA:4716" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (ordinary,constitutional) := q
    max ordinary constitutional)⟩
def deficient : Article "CA:4717" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Date × Date × Date × Option Date × Bool =>
    let (localAuthorized,secured,tax,paid,first,defaultDay,today,cured,accepts) := q
    disposition localAuthorized secured tax paid first defaultDay today cured accepts)⟩
-- One sale for $50,000. Sale costs, old and current taxes leave $38,600 gross.
def fundExample : Trust :=
 ⟨5000000,20000,4850,0,1000000,640000,[160000],[70,30],100000,true⟩
def proceedsExample (process : Proceedings) : Proceeds :=
 ⟨fundExample,⟨2025,9,2⟩,⟨2025,9,8⟩,⟨2026,9,17⟩,process,10000,
   [[1050000],[500000,300000]],[3,1],true⟩
def shortage : Proceeds :=
 {proceedsExample .clear with lienClaimsInPriorityOrderEqualWithinGroups:=[[3000000],[2000000,2000000]]}
def postExample (marked : Bool) : Claim :=
 ⟨⟨2025,9,8⟩,.postal true (if marked then some ⟨2026,9,8⟩ else none) ⟨2026,9,10⟩,
    true,true,false,false,false,false,false,none⟩
def defectiveAgent : Claim :=
 {postExample true with assigned:=true,datedExplicitPostSaleWriting:=true}
def finance (elected plusOne : Bool) : Teeter :=
 ⟨300000000,10000000,3000000,elected,true,if plusOne then 300001 else 300000,10000000,true,true⟩
end TaxLaw.SaleProceeds
