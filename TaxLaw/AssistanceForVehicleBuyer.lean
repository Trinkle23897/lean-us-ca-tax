import TaxLaw.ReadingEveryParagraph
import TaxLaw.UsedCarAndPriceCeiling
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
def factoryPlan (sale : Receipt8936) (car : FactoryReport)
    (dealerFailureDetermined : Bool) : Plan VehicleLawEffect :=
  let p := sale.owner
  let arrived := sale.dates.delivery
  let year := arrived.year
  let v := car.factory
  let materials := car.breakdown
  let seller := sale.seller
  let result := assemblyGrant sale car
  let pay := result.getD zeroCar
  let done := result.isSome
  let grant := newCarGrant arrived car
  let tentative := grant.getD 0
  let existsGrant := grant.isSome && eligibleNew car arrived
  let tested := (batteryTests arrived car).getD (false,false)
  let mineralPassed := tested.1
  let componentPassed := tested.2
  let minerals := !deemedCell v && materials.mineralsTotal>0
  let rate := applicableShares arrived
  let someRates := rate.isSome && !deemedCell v
  let shares := rate.getD (0,0)
  let introYear := year==2023 && someRates
  let joint := p.current.status == .mfj || p.current.status == .qss
  let transfer := p.transfer.isSome
  let validTransfer := transfer && done && pay.transferredToSeller>0
  let e := p.transfer.getD (transferToSeller 0)
  let listedTribe := match seller.license with | .tribal recognized => recognized | _ => false
  ⟨"US:30D",[
    [clause True False (.computed result)],
    [clause existsGrant False (.dollars tentative)],
    [clause (existsGrant ∧ mineralPassed) False (.dollars 3750)],
    [clause (existsGrant ∧ componentPassed) False (.dollars 3750)],
    [clause done False (.dollars pay.toSection38)],
    [clause (done ∧ ¬transfer) False (.dollars pay.nonrefundableApplied)],
    [clause True False (.instruction "Apply the new-vehicle tests to each vehicle independently.")],
    [clause True False (.passes (eligibleNew car arrived && reports8936 true seller && p.forUseOrForNewCarLease && !p.buyingToResell))],
    [clause True False (.passes (car.originalUser))],
    [clause True False (.passes (p.forUseOrForNewCarLease && !p.buyingToResell))],
    [clause True False (.passes (maker8936 v))],
    [clause True False (.passes (v.vehicleTitleIICleanAir))],
    [clause True False (.passes (v.ratedPounds<14000))],
    [clause True False (.passes (batteryForEV v))],
    [clause True False (.passes (v.usableFromFullChargeWh≥7000))],
    [clause True False (.passes (v.externallyRechargeable))],
    [clause True False (.passes (v.northAmericanFinalAssembly))],
    [clause True False (.passes (reports8936 true seller))],
    [clause True False (.passes (seller.nameAndTIN))],
    [clause True False (.passes (seller.vinOrNoAssignmentRule))],
    [clause True False (.passes (seller.batteryCapacity))],
    [clause True False (.passes (seller.verifiedOriginalUse))],
    [clause True False (.passes (seller.maximumCredit))],
    [clause True False (.passes (seller.dealerBenefitIfAny))],
    [clause True False (.passes (roadVehicle v))],
    [clause True False (.passes (maker8936 v))],
    [clause True False (.wattHours v.usableFromFullChargeWh)],
    [clause True False (.instruction "Locate the final production at a factory or other place delivering the vehicle with all parts necessary for mechanical operation included, even if some parts are not installed.")],
    [clause True False (.passes (deemedCell v && car.originalUser && p.forUseOrForNewCarLease && !p.buyingToResell && v.northAmericanFinalAssembly && reports8936 true seller))],
    [clause True False (.passes (!forbiddenMaterial year car))],
    [clause (year>2024 ∧ materials.entityOfConcernMinerals ∧ ¬deemedCell v) False (.dollars 0)],
    [clause (year>2023 ∧ materials.entityOfConcernComponent ∧ ¬deemedCell v) False (.dollars 0)],
    [clause True False (.passes (mineralPassed))],
    [clause minerals False (.proportion (materials.extractedOrProcessedUS+materials.extractedOrProcessedFTA) materials.mineralsTotal)],
    [clause minerals False (.proportion materials.extractedOrProcessedUS materials.mineralsTotal)],
    [clause minerals False (.proportion materials.extractedOrProcessedFTA materials.mineralsTotal)],
    [clause minerals False (.proportion materials.recycledNorthAmerica materials.mineralsTotal)],
    [clause minerals False (.passes (materials.certifiedMinerals ∧ mineralPassed))],
    [clause someRates False (.percentage shares.1)],
    [clause introYear False (.percentage 40)],
    [clause (year=2024) False (.percentage 50)],
    [clause (year=2025) False (.percentage 60)],
    [clause (year=2026) False (.percentage 70)],
    [clause True False (.passes (componentPassed)),
     clause (¬deemedCell v ∧ materials.componentsTotal>0) False (.proportion materials.manufacturedOrAssembledNorthAmerica materials.componentsTotal)],
    [clause someRates False (.percentage shares.2)],
    [clause introYear False (.percentage 50)],
    [clause (year=2024 ∨ year=2025) False (.percentage 60)],
    [clause (year=2026) False (.percentage 70)],
    [clause True False (.instruction "Secretary prescribes necessary compliance and certification rules.")],
    [clause True False (.instruction "Statutory target for proposed guidance was December 31, 2022. Actual publication governs the transition.")],
    [clause done False (.dollars pay.netBasisReduction)],
    [clause done False (.dollars pay.determinedVehicleCredit)],
    [clause True False (.instruction "§30D(f)(3) was repealed by Pub. L. 117-169.")],
    [clause p.abroad50b1 False (.dollars 0),
     clause p.selected179Expense False .review],
    [clause True False (.computed result)],
    [clause p.electedOut validTransfer (.dollars 0)],
    [clause True False (.passes (v.compliantEmissionsAndApplicableStateRules && v.compliesWithFederalSafety))],
    [clause True False (.passes (v.compliantEmissionsAndApplicableStateRules))],
    [clause True False (.passes (v.compliesWithFederalSafety))],
    [clause True False (.passes (p.singleClaimForVIN))],
    [clause True False (.passes (p.returnIncludesVIN || (validTransfer && e.sentVINToSecretary)))],
    [clause True False (.passes (buyerMAGI sale true))],
    [clause True False (.income (min p.current.income.withExclusions p.previous.income.withExclusions))],
    [clause True False (.income p.current.income.withExclusions)],
    [clause True False (.income p.previous.income.withExclusions)],
    [clause True False (.limits (autoLimit true p.current.status) (autoLimit true p.previous.status))],
    [clause True False (.instruction "If status changed apply each year's own threshold and accept either qualifying year.")],
    [clause joint False (.dollars 300000)],
    [clause (p.current.status = .hoh) False (.dollars 225000)],
    [clause (¬joint ∧ p.current.status ≠ .hoh) False (.dollars 150000)],
    [clause True False (.income p.current.income.withExclusions)],
    [clause True False (.passes (car.stickerCents≤stickerLimit car.classification))],
    [clause True False (.priceCents (stickerLimit car.classification))],
    [clause (car.classification = .van) False (.dollars 80000)],
    [clause (car.classification = .sportUtility) False (.dollars 80000)],
    [clause (car.classification = .pickup) False (.dollars 80000)],
    [clause (car.classification = .ordinary) False (.dollars 55000)],
    [clause True False (.instruction "Use Secretary's classifications applying similar EPA and Department of Energy criteria.")],
    [clause validTransfer False (.dollars pay.transferredToSeller)],
    [clause transfer False (.passes (eligibleDealer e seller tentative))],
    [clause transfer False (.passes (e.sellerRegisteredAndCompliant))],
    [clause transfer False (.passes (fullDisclosure e))],
    [clause transfer False (.passes (e.disclosedPrice))],
    [clause transfer False (.passes (e.disclosedCreditAndIncentives))],
    [clause transfer False (.passes (e.disclosedPayment))],
    [clause transfer False (.passes (e.amountPaidToBuyerBySale == tentative))],
    [clause transfer False (.passes (noInterference e))],
    [clause transfer False (.passes (e.otherIncentivesDoNotBlockElection))],
    [clause transfer False (.passes (e.electionDoesNotCutOtherIncentives))],
    [clause transfer False (.passes (e.electionByPurchaseWithRequiredAttestations))],
    [clause (transfer ∧ ¬eligibleDealer e seller tentative ∧ dealerFailureDetermined) False .mayRevoke],
    [clause validTransfer False (.dollars e.amountPaidToBuyerBySale)],
    [clause validTransfer False (.instruction "Buyer excludes payment from gross income.")],
    [clause validTransfer False (.instruction "Dealer may not deduct payment.")],
    [clause validTransfer False (.instruction "Basis, anti-duplication, election and VIN rules follow §30D(g)(6).")],
    [clause validTransfer False (.dollars pay.netBasisReduction)],
    [clause validTransfer False (.instruction "The §30D(f)(6) opt-out does not apply.")],
    [clause validTransfer False (.passes (e.sentVINToSecretary))],
    [clause validTransfer False (.dollars pay.transferredToSeller)],
    [clause (transfer ∧ done) False (.priceCents pay.dealerExcessPlusAdditionCents)],
    [clause validTransfer False (.instruction "Treat advance as refunded credit under 31 USC 1324.")],
    [clause True False (.passes (licensed seller.license))],
    [clause True False (.passes (listedTribe))],
    [clause (validTransfer ∧ ¬buyerMAGI sale true) False (.dollars pay.purchaserRecapture)],
    [clause True False (.date (acquired sale.dates)),
     clause ((acquired sale.dates).stamp>20250930) False (.dollars 0)]]⟩

inductive VehicleQuestion where
  | drivenPreviously (sale : Receipt8936) (history : PreviousCar)
  | factorySale (sale : Receipt8936) (report : FactoryReport) (secretaryFoundDealerNoncompliance : Bool)
  deriving Repr,FromJson,ToJson

def cleanVehicle : VehicleQuestion → Plan VehicleLawEffect
  | .drivenPreviously s v => previouslyOwned s v
  | .factorySale s v revoke => factoryPlan s v revoke

def oneYearOverLimit (formerlyJoint : Bool) : VehicleQuestion :=
  let d := factoryOrder false
  let high := wageBuyer 299999 299999
  let prev := {high.previous with status := if formerlyJoint then .mfj else .single}
  let p := {high with previous := prev, transfer := some (transferToSeller 7500)}
  .factorySale {d with owner:=p} madeAtThreshold false

theorem status_follows_year :
  claimAt (decidePlan (cleanVehicle (oneYearOverLimit true))) 103 0=some .unmet ∧
  claimAt (decidePlan (cleanVehicle (oneYearOverLimit false))) 103 0=some (.enacted (.dollars 7500)) :=
  by decide +kernel

abbrev VehicleQuestionOutcome := Judgments VehicleLawEffect
abbrev cleanVehicleTermsRule := readPlan cleanVehicle

theorem cleanVehicleTerms_cases (k : String) (x : VehicleQuestion) (v : VehicleQuestionOutcome) :
    resolve (cleanVehicleTermsRule k) x=some v ↔ permits (cleanVehicleTermsRule k) x v :=
  prescribed_effect (cleanVehicleTermsRule k) x v
end TaxLaw.HouseholdCreditsLaw
