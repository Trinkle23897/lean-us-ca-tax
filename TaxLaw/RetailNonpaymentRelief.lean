import TaxLaw.ExciseReliance
import TaxLaw.SellerDefense

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure SalesInterestError where
  delay : StaffDelay
  stateAgencyCollectingForDepartment : Bool
  itsErrorOrDelayDirectlyCausedNonpayment : Bool
  deriving Repr, ToJson, FromJson
def salesErrorRows (src : String) (p : SalesInterestError) : Plan Effect :=
  let x := p.delay
  let employee := staffAtFault x
  let collecting := x.failedPayment && p.stateAgencyCollectingForDepartment && p.itsErrorOrDelayDirectlyCausedNonpayment
  let window := x.periodBegan.valid && x.periodBegan.stamp ≥ 19990701
  let permitted := window && !x.payerMateriallyContributedByActOrOmission && (employee || collecting)
  ⟨src,[directRow permitted "CDTFA may relieve all or part of this interest." ++
      [clause permitted False (.cents x.imposedInterestCents)],
    directRow employee "Official's unreasonable error or delay caused nonpayment at least in part.",
    directRow collecting "Collecting agency error or delay directly caused nonpayment.",
    directRow x.payerMateriallyContributedByActOrOmission "Significant taxpayer contribution defeats relief.",
    directRow (x.reliefRequested && !(x.swornGroundsSubmitted && x.additionalRequestedDetailsSupplied))
      "Submit sworn grounds and all additional information required.",
    directRow window "Period within statutory window."]⟩
structure SalesReliance where
  advice : WrittenReliance
  chargedOrCollectedDesignatedSalesReimbursementOrUseTax : Bool
  paidUseTaxOnSubjectConsumption : Bool
  deriving Repr, ToJson, FromJson
def salesRelianceConduct (x : SalesReliance) :=
  !x.chargedOrCollectedDesignatedSalesReimbursementOrUseTax && !x.paidUseTaxOnSubjectConsumption
def salesRelianceFacts (x : SalesReliance) : WrittenReliance :=
  {x.advice with agencyFoundReasonableRelianceCausingFailure :=
    x.advice.agencyFoundReasonableRelianceCausingFailure && salesRelianceConduct x}
def salesRelianceRows (src : String) (x : SalesReliance) : Plan Effect :=
  let common := relianceRows src "§6051 or §6201 tax" [.taxReturn,.payment] (salesRelianceFacts x)
  -- §6596(b)(3) interrupts the shared paragraphs before the two invalidation tests.
  ⟨src,common.rows.take 4 ++ [
    directRow (salesRelianceConduct x) "Both noncollection and nonpayment requirements met.",
    directRow x.chargedOrCollectedDesignatedSalesReimbursementOrUseTax "Customer charge or collection defeats relief.",
    directRow x.paidUseTaxOnSubjectConsumption "Payment of use tax defeats relief."] ++ common.rows.drop 4⟩

inductive CoveredCollection where
  | salesReimbursement1656_1 | chapter3Use | taxHeldOutAsAbsorbed | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure UnremittedSales where
  article : Nat
  determination : Date
  kind : CoveredCollection
  knowinglyCollected : Bool
  monthsCovered : Nat
  collectedTaxLiability : Nat
  timelyRemitted : Nat
  missedOn : Date
  inBusinessSince : Date
  historyOfEarlierMisses : Option (List Date)
  deathOrSeriousIllnessSelfOrNextKinCaused : Bool
  emergency8558Caused : Bool
  disasterDirectlyAffectedBusinessAndCaused : Bool
  agencySentToWrongAddressOrFailedToSendAndCaused : Bool
  voluntarilyCorrectedPriorPeriodAndPaid : Option Date
  firstAgencyDiscrepancyContact : Option Date
  otherReasonableCauseOrBeyondControl : Bool
  ordinaryCare : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def onlyMiss (x : UnremittedSales) :=
  x.inBusinessSince.valid && x.missedOn.valid && x.inBusinessSince.stamp ≤ x.missedOn.stamp &&
    x.historyOfEarlierMisses.any (fun days => days.all fun d =>
      d.valid && d.stamp ≤ x.missedOn.stamp &&
        (d.stamp < x.inBusinessSince.stamp || (Procedure.months d 36).stamp ≤ x.missedOn.stamp))
def correctedBeforeContact (x : UnremittedSales) :=
  x.voluntarilyCorrectedPriorPeriodAndPaid.any fun d => d.valid && d.stamp ≤ x.determination.stamp &&
    x.firstAgencyDiscrepancyContact.all (fun t => t.valid && d.stamp < t.stamp)
def remittanceExcuse (x : UnremittedSales) :=
  x.deathOrSeriousIllnessSelfOrNextKinCaused || x.emergency8558Caused || x.disasterDirectlyAffectedBusinessAndCaused ||
    x.agencySentToWrongAddressOrFailedToSendAndCaused || onlyMiss x || correctedBeforeContact x ||
    x.otherReasonableCauseOrBeyondControl
def unremittedAccount (x : UnremittedSales) : Merchants.Retained :=
  ⟨[2,3,4].contains x.article,x.determination,x.knowinglyCollected && x.kind != .other,
    x.monthsCovered,x.collectedTaxLiability,x.collectedTaxLiability-x.timelyRemitted,
    if remittanceExcuse x then .otherReasonableCauseOrBeyondControl else .none,x.ordinaryCare,x.willfulNeglect⟩
def remittancePenaltyRows (src : String) (x : UnremittedSales) : Plan Effect :=
  let q := unremittedAccount x
  let valid := x.determination.valid && x.missedOn.valid && x.missedOn.stamp ≤ x.determination.stamp &&
    x.monthsCovered > 0 && x.timelyRemitted ≤ x.collectedTaxLiability
  let reach := valid && Merchants.keepRule.trigger q
  let excluded := Merchants.small q
  let relief := Merchants.failureExcused q
  let uncertain := !excluded && !relief && x.ordinaryCare && !x.willfulNeglect &&
    (x.historyOfEarlierMisses.isNone || !x.inBusinessSince.valid || x.inBusinessSince.stamp > x.missedOn.stamp ||
      x.historyOfEarlierMisses.any (fun days => days.any (fun d => !d.valid || d.stamp > x.missedOn.stamp)) ||
      x.firstAgencyDiscrepancyContact.any (fun d => !d.valid) || x.voluntarilyCorrectedPriorPeriodAndPaid.any (fun d => !d.valid))
  let cause := fun b => directRow b "Enumerated reasonable cause or circumstance beyond control."
  ⟨src,[[clause (reach && !uncertain) False (.cents (Procedure.branch Merchants.keepRule q)),
         clause (!valid || (reach && uncertain)) False (.review "Check dates, amounts and complete remittance history.")],
    directRow (reach && excluded) "Within the larger monthly or relative-size exclusion.",
    directRow (reach && !excluded && relief) "Relief from the 40 percent charge is mandatory.",
    directRow true "Apply cause and collection definitions.",directRow (remittanceExcuse x) "Cause established. Check ordinary care and neglect.",
    cause x.deathOrSeriousIllnessSelfOrNextKinCaused,cause x.emergency8558Caused,
    cause x.disasterDirectlyAffectedBusinessAndCaused,cause x.agencySentToWrongAddressOrFailedToSendAndCaused,
    cause (onlyMiss x),cause (correctedBeforeContact x),
    directRow (x.kind == .taxHeldOutAsAbsorbed) "Assumed or absorbed tax counts as reimbursement.",
    directRow q.assessedArts2to4 "Covered article.",
    [clause (x.determination.year < 2025) False (.review "Apply historical thresholds and prior version.")]]⟩
def missedReimbursement (n : Nat) : UnremittedSales :=
  ⟨2,⟨2025,2,1⟩,.taxHeldOutAsAbsorbed,true,3,2400000,2400000-n,⟨2024,10,31⟩,⟨2017,1,1⟩,
    some [⟨2022,11,1⟩],false,false,false,false,none,some ⟨2025,1,1⟩,false,true,false⟩
theorem sales_penalty_and_reliance :
    Merchants.small (unremittedAccount (missedReimbursement 600000)) = true ∧
    Procedure.branch Merchants.keepRule (unremittedAccount (missedReimbursement 600001)) = 240000 ∧
    onlyMiss {(missedReimbursement 600001) with historyOfEarlierMisses := some []} = true ∧
    writtenCeiling [.taxReturn,.payment] (salesRelianceFacts ⟨paymentAdvice,true,false⟩) = none := by decide +kernel

structure SalesRewardProgram where
  startedUnderRegulations : Option Date
  employedByOrUnderContractWithStateOrFederalCollectionAgency : Bool
  informationIdentifiedUnreportedOrUnderreportedTaxes : Bool
  associatedTaxCollected : Nat
  unspentAppropriation : Nat
  lettersReceived : List Date
  callsReceived : List Date
  additionalTaxesAssessedAndCollected : Nat × Nat
  penaltiesAssessedAndCollected : Nat × Nat
  rewardsDistributed : Nat
  administrationCosts : Nat
  deriving Repr, ToJson, FromJson
inductive SalesReward where
  | boardMayEstablishUnderRegulations
  | discretionaryAwardLimitCents (amount : Nat)
  | reportToLegislatureBy (last : Date)
  | reportsReceived (start endExclusive : Date) (letters calls : Nat)
  | amountsInCents (taxAssessedAndCollected penaltyAssessedAndCollected : Nat × Nat) (rewardsDistributed : Nat)
  | administrationCostCents (amount : Nat)
  | onlyFromLegislativeAppropriation (availableCents : Nat)
  | checkDates
  deriving Repr, DecidableEq, ToJson
def rewardLimit (p : SalesRewardProgram) :=
  if p.startedUnderRegulations.any Date.valid && p.informationIdentifiedUnreportedOrUnderreportedTaxes &&
     !p.employedByOrUnderContractWithStateOrFederalCollectionAgency then
    min (p.associatedTaxCollected/10) p.unspentAppropriation else 0
def salesRewardRows (src : String) (x : SalesRewardProgram) : Plan SalesReward :=
  let valid := x.startedUnderRegulations.all Date.valid
  let start := Procedure.later ⟨1993,1,1⟩ x.startedUnderRegulations
  let stop := Procedure.months start 24
  let complete := valid && x.lettersReceived.all Date.valid && x.callsReceived.all Date.valid
  let count := fun (days : List Date) => (days.filter (fun d => start.stamp ≤ d.stamp && d.stamp < stop.stamp)).length
  ⟨src,[[clause True False .boardMayEstablishUnderRegulations,clause valid False (.discretionaryAwardLimitCents (rewardLimit x))],
    [clause valid False (.reportToLegislatureBy (Procedure.months start 30))],
    [clause complete False (.reportsReceived start stop (count x.lettersReceived) (count x.callsReceived)),
      clause (!complete) False .checkDates],
    [clause valid False (.amountsInCents x.additionalTaxesAssessedAndCollected x.penaltiesAssessedAndCollected x.rewardsDistributed)],
    [clause valid False (.administrationCostCents x.administrationCosts)],
    [clause True False (.onlyFromLegislativeAppropriation x.unspentAppropriation)]]⟩
def tipsReceived : SalesRewardProgram :=
  ⟨some ⟨1994,1,1⟩,false,true,100900,8500,[⟨1995,10,31⟩],[],(110000,100900),(900,400),5000,2000⟩
theorem reward_never_exceeds_tax_tenth (p : SalesRewardProgram) :
    10 * rewardLimit p ≤ p.associatedTaxCollected ∧ rewardLimit p ≤ p.unspentAppropriation := by
  unfold rewardLimit
  split <;> omega
end TaxLaw.StateProcedureLaw
