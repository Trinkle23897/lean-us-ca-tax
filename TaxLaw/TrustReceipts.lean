import TaxLaw.AdverseTitle
namespace TaxLaw.SaleProceeds
open SourceReading Procedure Merchants Lean
-- Entries in the denominator must refer to the same fiscal year.
def distribute (amount : Nat) (weights : List Nat) : Except String (List Nat) := do
 if amount=0 then return weights.map (fun _ => 0)
 if weights.sum=0 then throw "Missing distribution shares."
 let some v := weights.mapM (fun w => OwnerRedemption.allocated amount w weights.sum)
   | throw "Fractional shares require a local convention."
 if v.sum != amount then throw "Distribution mismatch."
 return v
def distributeAt (year required amount : Nat) (rates : List Nat) :=
 if year=required then distribute amount rates else .error "Wrong fiscal year for fund rates."
theorem earlier_year (fy amount : Nat) (rates : List Nat) :
 distributeAt (fy+1) fy amount rates = .error "Wrong fiscal year for fund rates." := by
 simp [distributeAt]
def countyGeneral (proceeds : Nat) := ("county general",proceeds)
def redeemFee (atDefault : Date) :=
 (OwnerRedemption.fee atDefault).map (fun n =>
   if atDefault.stamp<19840101 then (n/2,n/2) else (500,1000))
structure Trust where
 saleCents : Nat
 recordingAndAdvertising : Nat
 lawful3701Notice : Nat
 lawfulContact : Nat
 redeemExcludingExtraCosts : Nat
 taxesOwed : Nat
 assessmentsOwed : List Nat
 priorTaxRates : List Nat
 currentTaxesWithPenalties : Nat
 completeSingleOrdinarySaleNoAgencyPostponementOrOtherCharges : Bool
 deriving Repr,ToJson,FromJson
structure Funds where
 stateGeneral : Nat
 countyCosts : Nat
 assessmentFunds : List Nat
 priorTaxFunds : List Nat
 currentLiabilities : Nat
 excessBefore4676 : Nat
 deriving Repr,ToJson,DecidableEq
def stateFee (sale : Nat) := min sale 150
def countyFee (afterState : Nat) := min afterState 15000
def saleExpenses (t : Trust) := t.recordingAndAdvertising + 15000+t.lawful3701Notice+t.lawfulContact
def required (t : Trust) := 150+saleExpenses t+t.redeemExcludingExtraCosts+t.currentTaxesWithPenalties
def excess (t : Trust) := t.saleCents-required t
theorem exact_excess (t : Trust) (h : required t≤t.saleCents) :
 excess t+required t=t.saleCents := by unfold excess; omega
def divide (t : Trust) : Except String Funds := do
 if !t.completeSingleOrdinarySaleNoAgencyPostponementOrOtherCharges || required t>t.saleCents ||
   t.taxesOwed+t.assessmentsOwed.sum>t.redeemExcludingExtraCosts then
   throw "Verify all amounts, no duplicate costs and a sufficient ordinary sale."
 let each ← distribute t.redeemExcludingExtraCosts (t.taxesOwed::t.assessmentsOwed)
 let taxes::rest := each | throw "Missing allocation."
 let taxFunds ← distribute taxes t.priorTaxRates
 return ⟨150,saleExpenses t,rest,taxFunds,t.currentTaxesWithPenalties,excess t⟩
def districtIncluded : Article "CA:4651" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (contrary,revenueOrLevyAgency,annualRollInstallment) := q
    !contrary && (revenueOrLevyAgency || annualRollInstallment))⟩
def statePortion : Article "CA:4651.2" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (amount,override) := q
    if override then none else some amount)⟩
def accounts : Article "CA:4651.4" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (treasurerAndAuditorAccurate,detailedVerifiedToControllerAtSettlement) := q
    treasurerAndAuditorAccurate && detailedVerifiedToControllerAtSettlement)⟩
def current : Article "CA:4653" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (securedCurrentTaxOrAssessment,usLieu) := q
    securedCurrentTaxOrAssessment || usLieu)⟩
def federalLieu : Article "CA:4653.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (usExempt,city,contraryAgency) := q
    (usExempt && !city,usExempt && !city && !contraryAgency))⟩
def currentFunds : Article "CA:4653.4" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × List Nat =>
    let (securedYear,rateYear,tax,rates) := q
    distributeAt rateYear securedYear tax rates)⟩
def currentPenalties : Article "CA:4653.6" :=
  ⟨onFacts countyGeneral⟩
def ownershipFailurePenalty : Article "CA:4653.7" :=
  ⟨onFacts countyGeneral⟩
def delinquentListCost : Article "CA:4653.8" :=
  ⟨onFacts (fun charge : Nat => ("county delinquent list fund",charge))⟩
def currentMovable : Article "CA:4655" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (onCurrentUnsecured,taxOrAssessment) := q
    onCurrentUnsecured && taxOrAssessment)⟩
def movableFunds : Article "CA:4655.2" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × List Nat =>
    let (unsecuredYear,rateYear,tax,rates) := q
    distributeAt rateYear unsecuredYear tax rates)⟩
def movablePenalty : Article "CA:4655.4" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (penalty,stateJudgmentInterest) := q
    countyGeneral (penalty+stateJudgmentInterest))⟩
def priorTax : Article "CA:4656" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (chargedOrWouldSecured,adValorem) := q
    chargedOrWouldSecured && adValorem)⟩
def priorAssessment : Article "CA:4656.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (chargedOrWouldSecured,adValorem) := q
    chargedOrWouldSecured && !adValorem)⟩
def priorFunds : Article "CA:4656.2" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × List Nat =>
    let (distributed,basis,withCharges,rates) := q
    distributeAt basis (distributed-1) withCharges rates)⟩
def specialFunds : Article "CA:4656.3" :=
  ⟨onFacts (fun q : Nat × List Nat =>
    let (withCharges,dueNow) := q
    distribute withCharges dueNow)⟩
def listedCosts : Article "CA:4656.4" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (authorized,amount) := q
    if authorized then (0,amount) else (amount,0))⟩
def redeemFeePortions : Article "CA:4656.5" :=
  ⟨onFacts redeemFee⟩
def holdPlan : Article "CA:4656.6" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (planDeposits,distributedNow) := q
    if distributedNow≤planDeposits then some (planDeposits-distributedNow) else none)⟩
def distributionOnTermination : Article "CA:4656.7" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (terminated,defaultedPlans,previouslyDistributed) := q
    if terminated then defaultedPlans-previouslyDistributed else 0)⟩
def delinquentMovable : Article "CA:4658" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxOrAssessment,onUnsecuredOrAbstract) := q
    taxOrAssessment && onUnsecuredOrAbstract)⟩
def arrearsMovable : Article "CA:4658.2" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × List Nat =>
    let (distributed,basis,tax,rates) := q
    distributeAt basis (distributed-1) tax rates)⟩
def lateMovablePenalty : Article "CA:4658.4" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (penalty,stateJudgmentInterest) := q
    countyGeneral (penalty+stateJudgmentInterest))⟩
def trustTax : Article "CA:4671" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (includedThen,adValorem) := q
    includedThen && adValorem)⟩
def trustAssessment : Article "CA:4671.3" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (includedThen,otherThanTax) := q
    includedThen && otherThanTax)⟩
def stateAfterSale : Article "CA:4672" :=
  ⟨onFacts stateFee⟩
def conduct : Article "CA:4672.1" :=
  ⟨onFacts (fun sale : Nat => countyFee (sale-stateFee sale))⟩
def notifyCost : Article "CA:4672.2" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (afterStateAndCounty,actual) := q
    min afterStateAndCounty actual)⟩
def visitCost : Article "CA:4672.3" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (afterState,actual) := q
    min afterState actual)⟩
def advertising : Article "CA:4673" :=
  ⟨onFacts countyGeneral⟩
def redemptionPlusCurrent : Article "CA:4673.1" :=
  ⟨onFacts divide⟩
end TaxLaw.SaleProceeds
