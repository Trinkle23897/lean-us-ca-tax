import TaxLaw.ValuedPartsOfTaxBill

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open OwnerRedemption (monthIndex)
open Secured (Moment)

structure PartialTender where
  cash : Nat
  penaltiesInterestAndCosts : Nat
  unpaidTaxes : Nat
  requested : Bool
  supervisorsApproved : Bool
  collectorAccepted : Bool
  feeOrdinanceAndCompliantChange54985 : Bool
  requestForFee : Nat
  initialOrdinanceCeiling : Nat
  reasonableSetupAndMaintenanceCosts : Nat
  regularPublicMeetingWithOralAndWrittenAccess : Bool
  deriving Repr, ToJson, FromJson
def tenderCeiling (x : PartialTender) :=
  if x.feeOrdinanceAndCompliantChange54985 && x.regularPublicMeetingWithOralAndWrittenAccess
    then min x.reasonableSetupAndMaintenanceCosts x.initialOrdinanceCeiling else 0
def partialTenderRows (src : String) (x : PartialTender) : Plan RegionalEffect :=
  let fee := x.requestForFee
  let accept := x.supervisorsApproved && fee ≤ tenderCeiling x && x.cash > 0 &&
    x.unpaidTaxes+x.penaltiesInterestAndCosts > 0 && x.cash < fee+x.unpaidTaxes+x.penaltiesInterestAndCosts
  let paid := accept && x.collectorAccepted
  let (setup,charges,taxes) := OwnerRedemption.partialBalance x.cash fee x.penaltiesInterestAndCosts x.unpaidTaxes
  ⟨src,[regionalRow accept "Collector may accept. Pay charges then taxes. Unpaid deficiency remains delinquent." ++
    regionalAmount paid charges ++ regionalAmount paid taxes,
    regionalRow paid "Neither redemption nor installment. Preserve default and power-of-sale dates.",
    regionalRow paid "Preserve published defaulted amount.",
    regionalRow paid "May elect Chapter 3 installments based on remaining redemption balance." ++ regionalAmount paid (charges+taxes),
    regionalRow (x.requested || x.cash>0) "Inform taxpayer of subdivision (b) by return mail.",
    regionalRow x.feeOrdinanceAndCompliantChange54985 "Ordinance may authorize cost recovery within Article XIII C.",
    regionalAmount true (tenderCeiling x) ++ seek (fee > tenderCeiling x) "Correct unauthorized or excessive fee.",
    regionalRow paid "Fee has priority." ++ regionalAmount paid setup]⟩
theorem small_partial_tender_leaves_tax (x : PartialTender) (h : x.cash ≤ x.requestForFee+x.penaltiesInterestAndCosts) :
    (OwnerRedemption.partialBalance x.cash x.requestForFee x.penaltiesInterestAndCosts x.unpaidTaxes).2.2 = x.unpaidTaxes :=
  OwnerRedemption.charges_first _ _ _ _ h

structure RedemptionInstallment where
  defaultDate : Date
  powerDateWithoutPlan : Date
  closures : List Date
  election : Moment
  earlierFailedOn : Option Date
  powerDateAbsentFailedPlan : Option Date
  boardProcessingFee54985 : Option Nat
  rollTaxesIncludingAssessments : Nat
  assessments1915Covenant8830 : Nat
  melloRoos53356_1Covenant : Nat
  otherRedemptionAmounts : Nat
  paidTowardRedemption : Nat
  priorCredits : Nat
  interestPaid : Nat
  precedingPayment : Date
  nextPrincipalAndInterestPayment : Moment
  nowPaidCents : Nat
  lastCurrentInstallmentDelinquency : Moment
  currentTaxesPenaltiesPaidInFull : Option Moment
  costsPaidWithLateElection : Bool
  supplementalDelinquencyAndPayment : List (Date × Option Moment)
  reinstatedAfterNoFaultShowingAndPhysicalTender : Bool
  inGoodStandingUntilThisFiscalYear : Bool
  evaluated : Moment
  inLosAngelesCounty : Bool
  paidThroughJan7_2025 : Bool
  feetFromLandfillCenter : Nat
  deriving Repr, ToJson, FromJson
def momentOk (d : Moment) := d.day.valid && d.minute < 1440
def startsInstallments (x : RedemptionInstallment) :=
  let bar := x.earlierFailedOn.any fun day => x.powerDateAbsentFailedPlan.any (fun p => p.year == day.year)
  x.defaultDate.valid && momentOk x.election && x.powerDateWithoutPlan.valid &&
    x.defaultDate.stamp ≤ x.election.day.stamp && x.closures.all Date.valid &&
    x.earlierFailedOn.all (fun d => d.valid && x.powerDateAbsentFailedPlan.any Date.valid) &&
    (OwnerRedemption.lastFive x.powerDateWithoutPlan x.closures).any
      (fun cutoff => OwnerRedemption.canElect x.election cutoff x.earlierFailedOn bar)
def installmentTaxes (x : RedemptionInstallment) := x.rollTaxesIncludingAssessments-x.assessments1915Covenant8830-x.melloRoos53356_1Covenant
def installmentAmount (x : RedemptionInstallment) := installmentTaxes x + x.otherRedemptionAmounts
def installmentStep (x : RedemptionInstallment) :=
  Supp.fiscal x.lastCurrentInstallmentDelinquency.day - Supp.fiscal x.election.day
def portionPreviouslyPaid (x : RedemptionInstallment) := x.paidTowardRedemption+x.priorCredits
def planInterest (x : RedemptionInstallment) : Rat :=
  let n := monthIndex x.nextPrincipalAndInterestPayment.day-monthIndex x.precedingPayment
  (OwnerRedemption.interestMilliCents (installmentAmount x) (portionPreviouslyPaid x) n x.defaultDate : Rat)/1000
def minimumNextPayment (x : RedemptionInstallment) :=
  planInterest x + OwnerRedemption.partDue (installmentAmount x) (portionPreviouslyPaid x) (installmentStep x)
def planCurrentPaid (x : RedemptionInstallment) (time : Moment) :=
  momentOk time && time.value ≤ x.evaluated.value && time.value < x.lastCurrentInstallmentDelinquency.value
def supplementProtects (x : RedemptionInstallment) (item : Date × Option Moment) :=
  let y := Supp.fiscal x.lastCurrentInstallmentDelinquency.day + 1
  let timely := item.2.any (planCurrentPaid x)
  let extra := Date.mk y 6 30
  let late := withinProgram ⟨y,4,11⟩ extra item.1
  let cured := item.2.any fun m => momentOk m && m.value ≤ x.evaluated.value && m.day.stamp ≤ extra.stamp
  item.1.valid && Supp.fiscal item.1 + 1 == y && (timely ||
    (late && (cured || x.evaluated.day.stamp ≤ extra.stamp)))
def landfillStay (x : RedemptionInstallment) :=
  momentOk x.evaluated && OwnerRedemption.landfill x.evaluated.day x.inLosAngelesCounty x.paidThroughJan7_2025 x.feetFromLandfillCenter
def installmentEvidence (x : RedemptionInstallment) :=
  startsInstallments x && momentOk x.evaluated && x.election.value ≤ x.evaluated.value &&
    x.assessments1915Covenant8830+x.melloRoos53356_1Covenant ≤ x.rollTaxesIncludingAssessments &&
    portionPreviouslyPaid x ≤ installmentAmount x && momentOk x.lastCurrentInstallmentDelinquency &&
    Supp.fiscal x.lastCurrentInstallmentDelinquency.day ≥ Supp.fiscal x.election.day
def installmentStageReady (x : RedemptionInstallment) :=
  installmentEvidence x && 0 < installmentStep x && installmentStep x ≤ 4 &&
    momentOk x.nextPrincipalAndInterestPayment && x.precedingPayment.valid &&
    x.election.day.stamp ≤ x.precedingPayment.stamp && x.precedingPayment.stamp ≤ x.evaluated.day.stamp &&
    x.precedingPayment.stamp ≤ x.nextPrincipalAndInterestPayment.day.stamp
def initialPlanCurrent (x : RedemptionInstallment) :=
  let late := x.election.value ≥ x.lastCurrentInstallmentDelinquency.value
  let settled := fun (m : Moment) => if late then momentOk m && m.value ≤ x.election.value
    else planCurrentPaid x m
  x.currentTaxesPenaltiesPaidInFull.any settled && (!late || x.costsPaidWithLateElection) &&
    x.supplementalDelinquencyAndPayment.all (fun item => item.2.any settled)
def installmentReinstated (x : RedemptionInstallment) :=
  let year := Supp.fiscal x.lastCurrentInstallmentDelinquency.day+1
  x.nextPrincipalAndInterestPayment.value ≤ x.evaluated.value &&
    OwnerRedemption.reinstate true x.reinstatedAfterNoFaultShowingAndPhysicalTender
      ((x.nowPaidCents : Rat) ≥ minimumNextPayment x)
      x.nextPrincipalAndInterestPayment ⟨x.powerDateWithoutPlan,0⟩ ⟨⟨year,6,30⟩,0⟩
def ongoingInstallments (x : RedemptionInstallment) :=
  let openWindow := x.evaluated.value < x.lastCurrentInstallmentDelinquency.value
  let paid := (planCurrentPaid x x.nextPrincipalAndInterestPayment && (x.nowPaidCents : Rat) ≥ minimumNextPayment x) ||
    installmentReinstated x
  let current := x.currentTaxesPenaltiesPaidInFull.any (planCurrentPaid x) &&
    x.supplementalDelinquencyAndPayment.all (supplementProtects x)
  if installmentStep x == 0 then
    installmentEvidence x && x.nowPaidCents ≥ OwnerRedemption.target (installmentAmount x) 0 &&
      (openWindow || initialPlanCurrent x || landfillStay x)
  else installmentEvidence x && (landfillStay x || (installmentStageReady x &&
    x.inGoodStandingUntilThisFiscalYear && (openWindow || (paid && current))))
def installmentRedemptionRows (src : String) (x : RedemptionInstallment) : Plan RegionalEffect :=
  let taxOk := x.assessments1915Covenant8830+x.melloRoos53356_1Covenant ≤ x.rollTaxesIncludingAssessments
  let election := startsInstallments x
  let full := installmentAmount x
  let portion := portionPreviouslyPaid x
  let left := full-portion
  let balance := taxOk && portion ≤ full
  let active := ongoingInstallments x
  let ready := installmentStageReady x
  let interest := planInterest x
  let err := seek (!ready) "Verify successive fiscal year, amounts, election, power and effective payment times."
  let step := fun i => regionalAmount (ready && installmentStep x == i) (OwnerRedemption.target full i)
  let rate := fun n => measured (ready && OwnerRedemption.interestPerThousand x.defaultDate == n) interest
  let rows := match src with
  | "4186" => [regionalAmount taxOk (installmentTaxes x),regionalAmount true x.assessments1915Covenant8830,
    regionalAmount true x.melloRoos53356_1Covenant]
  | "4216" => [parcelTest balance,regionalAmount taxOk full,regionalAmount balance left]
  | "4217" =>
    let date := (OwnerRedemption.lastFive x.powerDateWithoutPlan x.closures).map (·.day)
    [regionalRow election "May elect strictly before 5 p.m. subject to restart bar." ++ dueOn date.isSome (date.getD x.election.day),
    regionalAmount (election && x.boardProcessingFee54985.isSome) (x.boardProcessingFee54985.getD 0),
    regionalRow election "Processing fee by ordinance under §54985 may be collected on bill.",
    regionalRow (landfillStay x) "Chiquita Canyon protected through day preceding April 10, 2030."]
  | "4218" => [parcelTest active ++ seek (!installmentEvidence x) "Check election, balance and dates.",
    regionalRow active "Block §3691 power.",regionalRow active "Retain redemption right.",
    regionalRow true "No delay of §8830 foreclosure.",regionalRow true "No delay of §53356.1 foreclosure."]
  | "4220" => [dueOn ready x.lastCurrentInstallmentDelinquency.day ++ err ++
      parcelTest (ready && x.currentTaxesPenaltiesPaidInFull.any (planCurrentPaid x)),
    regionalRow (ready && x.supplementalDelinquencyAndPayment.all (supplementProtects x))
      "No supplemental default now. Pay any post-April 10 delinquencies through June 30."]
  | "4221" => [measured ready (minimumNextPayment x) ++ dueOn ready x.lastCurrentInstallmentDelinquency.day ++ err,
    regionalAmount ready (OwnerRedemption.partDue full portion (installmentStep x)),step 1,step 2,step 3,step 4,
    rate 5,rate 10,rate 15,regionalRow ready "Compute and pay as redemption. Mark receipts as installment payments for use of realty."]
  | _ => [regionalRow balance "Show all components on redemption certificate.",
    regionalAmount taxOk (installmentTaxes x) ++ regionalAmount taxOk x.otherRedemptionAmounts,
    regionalAmount balance x.paidTowardRedemption ++ regionalAmount balance x.interestPaid ++ regionalAmount balance x.priorCredits,
    regionalAmount balance left ++ measured ready interest]
  ⟨src,rows⟩
def parcelFollowUp : RedemptionInstallment :=
  ⟨⟨2023,7,1⟩,⟨2028,7,1⟩,[],⟨⟨2025,1,3⟩,899⟩,none,none,some 1000,98000,5000,3000,10000,20000,0,0,
   ⟨2025,1,3⟩,⟨⟨2026,1,3⟩,900⟩,34400,⟨⟨2026,4,10⟩,1020⟩,some ⟨⟨2026,4,10⟩,990⟩,false,
   [(⟨2026,5,30⟩,some ⟨⟨2026,6,30⟩,1000⟩)],false,true,⟨⟨2026,7,1⟩,510⟩,false,true,26400⟩
theorem installment_tender_and_landfill :
    ongoingInstallments parcelFollowUp ∧ minimumNextPayment parcelFollowUp = 34400 ∧
    ongoingInstallments {parcelFollowUp with nowPaidCents := 34399} = false ∧
    ongoingInstallments {parcelFollowUp with nowPaidCents := 34399, inLosAngelesCounty := true} := by decide +kernel
structure PlanDisasterYear where
  event : Date
  request : OwnerRedemption.Disaster
  installmentDue : Date
  deferredAmount : Nat
  deriving Repr, ToJson, FromJson
def disasterInstallmentRows (src : String) (q : PlanDisasterYear) : Plan RegionalEffect :=
  let cutoff : Date := ⟨Supp.fiscal q.event+1,9,1⟩
  let r := q.request
  let dates := q.installmentDue.valid && r.verifiedFollowingSeptember == cutoff && withinProgram q.event cutoff r.request
  let permitted := dates && OwnerRedemption.permitsDelay r
  let granted := permitted && r.collectorGranted
  ⟨src,[regionalRow permitted "Collector may defer one year." ++ seek (!dates) "Verify event and following fiscal year.",
    parcelTest (r.existingPlan || (r.request.year ≥ 2026 && r.applicationAlreadySubmitted)),
    parcelTest r.substantial194DamageInCountyAccepted,dueOn q.event.valid cutoff,parcelTest (!r.otherDisasterRelief),
    dueOn granted (Procedure.months q.installmentDue 12) ++ regionalAmount granted (q.deferredAmount+r.assessedInterestCents)]⟩
end TaxLaw.StateProcedureLaw
