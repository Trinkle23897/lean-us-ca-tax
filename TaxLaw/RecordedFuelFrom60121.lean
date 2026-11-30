import TaxLaw.SingleRuleBinding
import TaxLaw.FlightAndStorage
import TaxLaw.FuelClassification
import TaxLaw.FuelEnforcement
import TaxLaw.FuelNetwork
import TaxLaw.FuelPermit
import TaxLaw.FuelRecords
import TaxLaw.InterstateFuels
import TaxLaw.TransportAccounts

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedFuelFrom60121Question where
  | nontransferableCA60121 («samePerson» : Bool) («canceled» : Bool) («revoked» : Bool)
  | useIftaCA60130 («interstateUser» : Bool) («day» : Date)
  | nontransferableCA60133 («securityRequired» : Bool) («deposited» : Bool) («issuedToSamePerson» : Bool) («canceled» : Bool) («revoked» : Bool)
  | carrierCA60135 («pipelineOrVessel» : Bool) («trainTransportsCovered» : Bool) («day» : Date) («licensed» : Bool) («alternativeTrainPermit» : Bool)
  | nontransferableCA60143 («securityRequired» : Bool) («deposited» : Bool) («issuedToSamePerson» : Bool) («canceled» : Bool) («revoked» : Bool)
  | governmentPermitCA60146 («gov» : Bool) («paid» : Bool) («roadOnly» : Bool) («operatesHere» : Bool) («licensed» : Bool)
  | historyCA60153 («meetsRequirements» : Bool) («filing» : Bool) («deposit» : Bool) («payment» : Bool) («claims» : Bool)
  | nontransferableCA60163 («securityRequired» : Bool) («deposited» : Bool) («issuedToSamePerson» : Bool) («canceled» : Bool) («revoked» : Bool)
  | serviceCA60173 («recordAddress» : Bool) («servedAsDeficiency» : Bool)
  | permitCauseCA60180 («noncompliantRuleOrStatute» : Bool) («dueProcedure» : Bool)
  | showCauseCA60182 («noticeAsDeficiency» : Bool) («day» : Date)
  | opportunityCA60183 («surrendered» : Bool) («cause» : Bool) («opportunity» : Bool)
  | remainingStockCA60184 («revoked» : Bool) («canceled» : Bool) («ceased» : Bool) («necessaryForPayment» : Bool) («gallonsPossessedOrOwned» : Nat)
  | restorePermitCA60185 («revoked» : Bool) («arrearsPaid» : Bool) («compliant» : Bool) («feePaid» : Nat) («refundException» : Bool)
  | revokedCA60186 («operatesHere» : Bool) («revoked» : Bool)
  | listAgentsCA60190 («licensingRequired» : Bool)
  | personnelCA60602 («necessary» : Bool)
  | receiptsCA60604 («listedPerson» : Bool) («failureToKeep» : Bool)
  | booksCA60606 («officialOrAuthorizedAgent» : Bool) («coveredPerson» : Bool) («forCompliance» : Bool)
  | transferWithScheduleCA60651 («received» : Nat) («specifiedReinstatementOverpayment» : Nat)
  | costsCA60654 («partAdministration» : Bool) («legislativelyAppropriated» : Bool)
  | crossingCA60703 («outOfState» : Bool) («qualifiedInterstateOperation» : Bool) («interstateUser» : Bool) («licensed» : Bool) («trip» : Bool)
  | refundClaimCA60704 («makesIssuesOrSigns» : Bool) («falseOrFraudulent» : Bool)
  | generalCA60706 («violation» : Bool) («overridden» : Bool)
  | aircraftCA7303 («poweredDesignedForAir» : Bool) («statutoryExclusion» : Bool)
  | alcoholCA7304 («ethanol» : Bool) («methanol» : Bool)
  | approvedCA7305 («terminalOrRefinery» : Bool) («licensedSupplierOperator» : Bool)
  | aviationCA7306 («specialGrade» : Bool) («suitableReciprocatingAircraft» : Bool)
  | blendedCA7307 («taxedWithUntaxed» : Bool) («different» : Bool) («outside» : Bool) («heldOut» : Bool)
  | blenderCA7308 («makesOrConvertsBlend» : Bool) («outside» : Bool)
  | entryQtyCA7312 («tank» : Bool) («air» : Bool) («ownOperationOnly» : Bool) («imported» : Nat) («taxFreeForExportOrRefundClaimed» : Nat)
  | finishedCA7313 («known» : Bool) («soldAsGasoline» : Bool)
  | tankCA7314 («onVehicle» : Bool) («suppliesOperation» : Bool)
  | gallonCA7315 («correctedInvoice» : Bool) («correctedSettlement» : Bool) («adjusted60F» : Nat) («gallons231CubicInches» : Nat)
  | gasolineClassCA7316 («finished» : Bool) («blendstock» : Bool)
  | componentCA7317 («petroleumProduct» : Bool) («inGasoline» : Bool)
  deriving Repr, ToJson, FromJson

def recordedFuelFrom60121Plan : RecordedFuelFrom60121Question → Plan Finding
  | .nontransferableCA60121 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.nontransferable_60121.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60121",[[predicate d]]⟩
  | .useIftaCA60130 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.useIfta_60130.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60130",[[predicate d]]⟩
  | .nontransferableCA60133 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.nontransferable_60133.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60133",[[computed d]]⟩
  | .carrierCA60135 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.carrier_60135.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60135",[[predicate d]]⟩
  | .nontransferableCA60143 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.nontransferable_60143.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60143",[[computed d]]⟩
  | .governmentPermitCA60146 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.governmentPermit_60146.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60146",[[predicate d]]⟩
  | .historyCA60153 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.history_60153.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60153",[[predicate d]]⟩
  | .nontransferableCA60163 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.nontransferable_60163.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60163",[[computed d]]⟩
  | .serviceCA60173 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.service_60173.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60173",[[predicate d]]⟩
  | .permitCauseCA60180 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.permitCause_60180.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60180",[[predicate d]]⟩
  | .showCauseCA60182 a0 a1 =>
    let d : SourceReading.Decision (Option Date) := FuelSale.showCause_60182.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60182",[[optional d]]⟩
  | .opportunityCA60183 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.opportunity_60183.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60183",[[computed d]]⟩
  | .remainingStockCA60184 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := FuelSale.remainingStock_60184.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60184",[alternative d ((a0 || a1 || a2) && a3) (a4) (0) rfl]⟩
  | .restorePermitCA60185 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.restorePermit_60185.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60185",[[computed d]]⟩
  | .revokedCA60186 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.revoked_60186.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60186",[[predicate d]]⟩
  | .listAgentsCA60190 a0 =>
    let d : SourceReading.Decision String := FuelSale.listAgents_60190.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"60190",[[computed d]]⟩
  | .personnelCA60602 a0 =>
    let d : SourceReading.Decision String := FuelSale.personnel_60602.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"60602",[[computed d]]⟩
  | .receiptsCA60604 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool × Nat) := FuelSale.receipts_60604.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60604",[[computed d]]⟩
  | .booksCA60606 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.books_60606.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60606",[[predicate d]]⟩
  | .transferWithScheduleCA60651 a0 a1 =>
    let d : SourceReading.Decision Nat := FuelSale.transferWithSchedule_60651.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60651",[[computed d]]⟩
  | .costsCA60654 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.costs_60654.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60654",[[predicate d]]⟩
  | .crossingCA60703 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := FuelSale.crossing_60703.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60703",[[optional d]]⟩
  | .refundClaimCA60704 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := FuelSale.refundClaim_60704.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60704",[[optional d]]⟩
  | .generalCA60706 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat)) := FuelSale.general_60706.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60706",[[optional d]]⟩
  | .aircraftCA7303 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.aircraft_7303.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7303",[[qualified d (a0) a1 rfl]]⟩
  | .alcoholCA7304 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.alcohol_7304.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7304",[[predicate d]]⟩
  | .approvedCA7305 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.approved_7305.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7305",[[predicate d]]⟩
  | .aviationCA7306 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.aviation_7306.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7306",[[predicate d]]⟩
  | .blendedCA7307 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.blended_7307.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"7307",[[predicate d]]⟩
  | .blenderCA7308 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.blender_7308.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7308",[[predicate d]]⟩
  | .entryQtyCA7312 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := FuelSale.entryQty_7312.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"7312",[[computed d]]⟩
  | .finishedCA7313 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.finished_7313.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7313",[[predicate d]]⟩
  | .tankCA7314 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.tank_7314.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7314",[[predicate d]]⟩
  | .gallonCA7315 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := FuelSale.gallon_7315.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"7315",[alternative d (a0 && a1) (a2) (a3) rfl]⟩
  | .gasolineClassCA7316 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.gasolineClass_7316.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7316",[[predicate d]]⟩
  | .componentCA7317 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.component_7317.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7317",[[predicate d]]⟩

def recordedFuelFrom60121Rule := readPlan recordedFuelFrom60121Plan
theorem recordedFuelFrom60121_cases (k : String) (x : RecordedFuelFrom60121Question) (v : Judgments Finding) :
    resolve (recordedFuelFrom60121Rule k) x = some v ↔ permits (recordedFuelFrom60121Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
