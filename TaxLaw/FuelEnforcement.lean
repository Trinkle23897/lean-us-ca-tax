import TaxLaw.FuelRecords
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
structure OrderDebt where
 action : Date
 dueToRelevantOfficeUnderCompetentCriminalOrder : Bool
 restitution : Bool
 recorded : Date
 imposed : Nat
 interest : Nat
 satisfied : Nat
 otherwiseBP : Nat
 adjustedBP : Nat
structure CriminalBalance where
 collector : String
 noChapterTimeLimit : Nat
 dueWhenRestitution : Option Date
 interestFrom : Date
 mayAccrueBP : Nat
 balance : Nat
 lienMayExtend : Bool
 creditOrRefund : Bool
 deriving Repr, DecidableEq
def criminalBalance (collector : String) (chapter : Nat) (x : OrderDebt) : CriminalBalance :=
 let balance := x.imposed+x.interest-x.satisfied
 ⟨collector, chapter, if x.restitution then some x.recorded else none, x.recorded,
  max x.otherwiseBP x.adjustedBP,balance,balance>0,false⟩
def debtAuthority (collector : String) (chapter : Nat) :=
 direct (fun q : OrderDebt => q.action.valid && q.action.stamp≥20120101 &&
  q.dueToRelevantOfficeUnderCompetentCriminalOrder) (criminalBalance collector chapter)
theorem lien_until_satisfied (c : String) (n : Nat) (x : OrderDebt) :
 (criminalBalance c n x).lienMayExtend = true ↔ x.satisfied < x.imposed+x.interest := by
 simp [criminalBalance]; omega
def felony (requisiteIntent : Bool) (greatestRolling12TaxDollars : Nat) :=
 requisiteIntent && greatestRolling12TaxDollars ≥ 25000
def felonySanctions := (5000,20000,[16,24,36])
def ordinarySanctions := (1000,5000,6)
def maxExtra (milligallons : Nat) := 2*((milligallons+999)/1000)
theorem any_portion (g r : Nat) (pos : 0<r) (lt : r<1000) :
 maxExtra (1000*g+r) = 2*(g+1) := by unfold maxExtra; omega
def extraAssessment (milligallons imposed prosecutionCosts countyCost : Nat) :=
 (maxExtra milligallons,imposed ≤ maxExtra milligallons,imposed-prosecutionCosts-countyCost)
def falseDocument (returnDuty fraudulentReturn taxIntent willfulAssistance materiallyFalseOrFraud : Bool) :=
 (returnDuty && fraudulentReturn && taxIntent) || (willfulAssistance && materiallyFalseOrFraud)
inductive IllegalShipment where
 | exportFailed | divertedTransit
 | returnedForSaleOrUse (complied supplierNotified : Bool)
 | taxAvoidingConspiracy | other
def shipmentViolation (includeConspiracy : Bool) : IllegalShipment → Bool
 | .exportFailed | .divertedTransit => true
 | .returnedForSaleOrUse complies notified => !complies && !notified
 | .taxAvoidingConspiracy => includeConspiracy
 | .other => false
def shipments_8401 : Article "CA:8401" :=
  ⟨onFacts (fun units : List IllegalShipment => ((units.filter (shipmentViolation true)).length,ordinarySanctions))⟩
def shipments_60701 : Article "CA:60701" :=
  ⟨onFacts (fun units : List IllegalShipment => ((units.filter (shipmentViolation false)).length,ordinarySanctions))⟩
def misdemeanor_8402 : Article "CA:8402" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (nonpayment,missedStatement,falseOrConcealed,otherViolation,declaredFelony) := q
    if (nonpayment || missedStatement || falseOrConcealed || otherViolation) && !declaredFelony then some ordinarySanctions else none)⟩
def licenseOffense_8403 : Article "CA:8403" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (actsRequiringLicense,currentLicense) := q
    if actsRequiringLicense && !currentLicense then some ordinarySanctions else none)⟩
def falsehood_8404 : Article "CA:8404" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (duty,falseOrFraud,intent,aids,falseMaterial,_consents) := q
    if falseDocument duty falseOrFraud intent aids falseMaterial then some ordinarySanctions else none)⟩
def falsehood_60705 : Article "CA:60705" :=
  ⟨falsehood_8404.rule⟩
def paymentEvasion_8405 : Article "CA:8405" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Nat =>
    let (willfulOrAttempt,convicted,eligibleVolume,courtImposed,prosecution,county) := q
    if willfulOrAttempt then some (5000,20000,if convicted then some (extraAssessment eligibleVolume courtImposed prosecution county) else none) else none)⟩
def courtDebt_8407 : Article "CA:8407" :=
  ⟨debtAuthority "Controller" 6⟩
def courtDebt_60709 : Article "CA:60709" :=
  ⟨debtAuthority "board" 7⟩
def conspiracy_60702 : Article "CA:60702" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (statutoryConspiracy,separateShipments) := q
    if statutoryConspiracy then some (max 1 separateShipments,ordinarySanctions) else none)⟩
def crossing_60703 : Article "CA:60703" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (outOfState,qualifiedInterstateOperation,interstateUser,licensed,trip) := q
    if outOfState && qualifiedInterstateOperation && !(interstateUser && (licensed || trip)) then some ordinarySanctions else none)⟩
def refundClaim_60704 : Article "CA:60704" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (makesIssuesOrSigns,falseOrFraudulent) := q
    if makesIssuesOrSigns && falseOrFraudulent then some ordinarySanctions else none)⟩
def general_60706 : Article "CA:60706" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (violation,overridden) := q
    if violation && !overridden then some ordinarySanctions else none)⟩
def aggravated_60707 : Article "CA:60707" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (willfulOrAttempt,rolling) := q
    if felony willfulOrAttempt rolling then some felonySanctions else none)⟩
def additional_60706_1 : Article "CA:60706.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (convictedEligibleAction,volume,imposed,prosecution,county) := q
    if convictedEligibleAction then some (extraAssessment volume imposed prosecution county) else none)⟩
def additional_60707_1 : Article "CA:60707.1" :=
  ⟨additional_60706_1.rule⟩
def useOffense_9351 : Article "CA:9351" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (placedOrAcquiredOutsideAndUsed,vendorCollects,actualUser,licensed,exempt) := q
    if placedOrAcquiredOutsideAndUsed && !(vendorCollects || actualUser && (licensed || exempt)) then some (100,1000,6) else none)⟩
def reports_9352 : Article "CA:9352" :=
  ⟨onFacts (fun failuresOrRefusals : Nat => 1000*failuresOrRefusals)⟩
def falseReturn_9353 : Article "CA:9353" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (duty,falseOrFraud,intent) := q
    if duty && falseOrFraud && intent then some (300,5000,12) else none)⟩
def residual_9354 : Article "CA:9354" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (violation,otherwiseProvided) := q
    violation && !otherwiseProvided)⟩
def aggravated_9354_5 : Article "CA:9354.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (violation,intent,approval,rolling) := q
    if violation && approval && felony intent rolling then some felonySanctions else none)⟩
end TaxLaw.FuelSale
