import TaxLaw.StateProcedureUrgentHearingRules
namespace TaxLaw.StateProcedureUrgentHearingLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def urgentHearingCode : UrgentHearingQuestion → Code
  | .ca30243x5 .. => .ca30243x5
  | .ca32313 .. => .ca32313
  | .ca38435 .. => .ca38435
  | .ca43352 .. => .ca43352
  | .ca45353 .. => .ca45353
  | .ca46303 .. => .ca46303
  | .ca50120x3 .. => .ca50120x3
  | .ca55103 .. => .ca55103
  | .ca60333 .. => .ca60333
  | .ca7700x5 .. => .ca7700x5
  | .ca8828x5 .. => .ca8828x5
  | .ca6538x5 .. => .ca6538x5

theorem urgentHearing_every_paragraph (x : UrgentHearingQuestion) :
    coveredRows (urgentHearingPlan x) (urgentHearingCode x).words ∧
    consequence ⟨urgentHearingCode x,some true,.urgentHearing x⟩ = .effect (.urgentHearing (decidePlan (urgentHearingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def weeklyFuelCode : WeeklyFuelQuestion → Code
  | .ca60334 .. => .ca60334
  | .ca60335 .. => .ca60335
  | .ca60336 .. => .ca60336
  | .ca60337 .. => .ca60337
  | .ca60338 .. => .ca60338
  | .ca60339 .. => .ca60339
  | .ca7701 .. => .ca7701
  | .ca7702 .. => .ca7702
  | .ca7703 .. => .ca7703
  | .ca7704 .. => .ca7704
  | .ca7705 .. => .ca7705
  | .ca7706 .. => .ca7706

theorem weeklyFuel_every_paragraph (x : WeeklyFuelQuestion) :
    coveredRows (weeklyFuelPlan x) (weeklyFuelCode x).words ∧
    consequence ⟨weeklyFuelCode x,some true,.weeklyFuel x⟩ = .effect (.weeklyFuel (decidePlan (weeklyFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def civilSettlementsCode : CivilSettlementsQuestion → Code
  | .ca30459x1 .. => .ca30459x1
  | .ca32471 .. => .ca32471
  | .ca40211 .. => .ca40211
  | .ca41171 .. => .ca41171
  | .ca43522 .. => .ca43522
  | .ca45867 .. => .ca45867
  | .ca46622 .. => .ca46622
  | .ca50156x11 .. => .ca50156x11
  | .ca55332 .. => .ca55332
  | .ca60636 .. => .ca60636
  | .ca7093x5 .. => .ca7093x5
  | .ca9271 .. => .ca9271
  | .ca19442 .. => .ca19442

theorem civilSettlements_every_paragraph (x : CivilSettlementsQuestion) :
    coveredRows (civilSettlementsPlan x) (civilSettlementsCode x).words ∧
    consequence ⟨civilSettlementsCode x,some true,.civilSettlements x⟩ = .effect (.civilSettlements (decidePlan (civilSettlementsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def closingWithFTBCode : ClosingWithFTBQuestion → Code
  | .ca19441 .. => .ca19441

theorem closingWithFTB_every_paragraph (x : ClosingWithFTBQuestion) :
    coveredRows (closingWithFTBPlan x) (closingWithFTBCode x).words ∧
    consequence ⟨closingWithFTBCode x,some true,.closingWithFTB x⟩ = .effect (.closingWithFTB (decidePlan (closingWithFTBPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def compromisedLiabilitiesCode : CompromisedLiabilitiesQuestion → Code
  | .ca19443 .. => .ca19443
  | .ca30459x15v202247435 .. => .ca30459x15v202247435
  | .ca30459x15v202247436 .. => .ca30459x15v202247436
  | .ca32471x5v202247438 .. => .ca32471x5v202247438
  | .ca32471x5v202247439 .. => .ca32471x5v202247439
  | .ca38800 .. => .ca38800
  | .ca40211x5 .. => .ca40211x5
  | .ca41171x5v202247464 .. => .ca41171x5v202247464
  | .ca41171x5v202247465 .. => .ca41171x5v202247465
  | .ca43522x5 .. => .ca43522x5
  | .ca45867x5 .. => .ca45867x5
  | .ca46628v202247488 .. => .ca46628v202247488
  | .ca46628v202247489 .. => .ca46628v202247489
  | .ca50156x18v202247497 .. => .ca50156x18v202247497
  | .ca50156x18v202247498 .. => .ca50156x18v202247498
  | .ca55332x5v2022474107 .. => .ca55332x5v2022474107
  | .ca55332x5v2022474108 .. => .ca55332x5v2022474108
  | .ca60637v2022474117 .. => .ca60637v2022474117
  | .ca60637v2022474118 .. => .ca60637v2022474118
  | .ca7093x6v202247410 .. => .ca7093x6v202247410
  | .ca7093x6v202247411 .. => .ca7093x6v202247411
  | .ca9278v202247425 .. => .ca9278v202247425
  | .ca9278v202247426 .. => .ca9278v202247426

theorem compromisedLiabilities_every_paragraph (x : CompromisedLiabilitiesQuestion) :
    coveredRows (compromisedLiabilitiesPlan x) (compromisedLiabilitiesCode x).words ∧
    consequence ⟨compromisedLiabilitiesCode x,some true,.compromisedLiabilities x⟩ = .effect (.compromisedLiabilities (decidePlan (compromisedLiabilitiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def administrativeIncomeRefundCode : AdministrativeIncomeRefundQuestion → Code
  | .ca19321 .. => .ca19321
  | .ca19323 .. => .ca19323
  | .ca19324 .. => .ca19324
  | .ca19331 .. => .ca19331
  | .ca19333 .. => .ca19333
  | .ca19334 .. => .ca19334
  | .ca19342 .. => .ca19342
  | .ca19343 .. => .ca19343
  | .ca19345 .. => .ca19345
  | .ca19346 .. => .ca19346

theorem administrativeIncomeRefund_every_paragraph (x : AdministrativeIncomeRefundQuestion) :
    coveredRows (administrativeIncomeRefundPlan x) (administrativeIncomeRefundCode x).words ∧
    consequence ⟨administrativeIncomeRefundCode x,some true,.administrativeIncomeRefund x⟩ = .effect (.administrativeIncomeRefund (decidePlan (administrativeIncomeRefundPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeAppealPapersCode : IncomeAppealPapersQuestion → Code
  | .ca19332 .. => .ca19332
  | .ca19344 .. => .ca19344
  | .ca19335 .. => .ca19335

theorem incomeAppealPapers_every_paragraph (x : IncomeAppealPapersQuestion) :
    coveredRows (incomeAppealPapersPlan x) (incomeAppealPapersCode x).words ∧
    consequence ⟨incomeAppealPapersCode x,some true,.incomeAppealPapers x⟩ = .effect (.incomeAppealPapers (decidePlan (incomeAppealPapersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeRefundLitigationCode : IncomeRefundLitigationQuestion → Code
  | .ca19347 .. => .ca19347
  | .ca19348 .. => .ca19348
  | .ca19382 .. => .ca19382
  | .ca19384 .. => .ca19384
  | .ca19385 .. => .ca19385
  | .ca19390 .. => .ca19390

theorem incomeRefundLitigation_every_paragraph (x : IncomeRefundLitigationQuestion) :
    coveredRows (incomeRefundLitigationPlan x) (incomeRefundLitigationCode x).words ∧
    consequence ⟨incomeRefundLitigationCode x,some true,.incomeRefundLitigation x⟩ = .effect (.incomeRefundLitigation (decidePlan (incomeRefundLitigationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseRefundComplaintCode : FranchiseRefundComplaintQuestion → Code
  | .ca19383 .. => .ca19383
  | .ca19387 .. => .ca19387
  | .ca19388 .. => .ca19388
  | .ca19389 .. => .ca19389

theorem franchiseRefundComplaint_every_paragraph (x : FranchiseRefundComplaintQuestion) :
    coveredRows (franchiseRefundComplaintPlan x) (franchiseRefundComplaintCode x).words ∧
    consequence ⟨franchiseRefundComplaintCode x,some true,.franchiseRefundComplaint x⟩ = .effect (.franchiseRefundComplaint (decidePlan (franchiseRefundComplaintPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def residencyChallengeCode : ResidencyChallengeQuestion → Code
  | .ca19381 .. => .ca19381

theorem residencyChallenge_every_paragraph (x : ResidencyChallengeQuestion) :
    coveredRows (residencyChallengePlan x) (residencyChallengeCode x).words ∧
    consequence ⟨residencyChallengeCode x,some true,.residencyChallenge x⟩ = .effect (.residencyChallenge (decidePlan (residencyChallengePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def balanceOfFranchiseRefundCode : BalanceOfFranchiseRefundQuestion → Code
  | .ca19301 .. => .ca19301
  | .ca19302 .. => .ca19302
  | .ca19392 .. => .ca19392
  | .ca19431 .. => .ca19431

theorem balanceOfFranchiseRefund_every_paragraph (x : BalanceOfFranchiseRefundQuestion) :
    coveredRows (balanceOfFranchiseRefundPlan x) (balanceOfFranchiseRefundCode x).words ∧
    consequence ⟨balanceOfFranchiseRefundCode x,some true,.balanceOfFranchiseRefund x⟩ = .effect (.balanceOfFranchiseRefund (decidePlan (balanceOfFranchiseRefundPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def directDepositDutiesCode : DirectDepositDutiesQuestion → Code
  | .ca19303 .. => .ca19303
  | .ca19304 .. => .ca19304

theorem directDepositDuties_every_paragraph (x : DirectDepositDutiesQuestion) :
    coveredRows (directDepositDutiesPlan x) (directDepositDutiesCode x).words ∧
    consequence ⟨directDepositDutiesCode x,some true,.directDepositDuties x⟩ = .effect (.directDepositDuties (decidePlan (directDepositDutiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateIncomePrepaymentsCode : StateIncomePrepaymentsQuestion → Code
  | .ca19002 .. => .ca19002
  | .ca19007 .. => .ca19007
  | .ca19307 .. => .ca19307
  | .ca19354 .. => .ca19354
  | .ca19362 .. => .ca19362
  | .ca19363 .. => .ca19363
  | .ca19364 .. => .ca19364

theorem stateIncomePrepayments_every_paragraph (x : StateIncomePrepaymentsQuestion) :
    coveredRows (stateIncomePrepaymentsPlan x) (stateIncomePrepaymentsCode x).words ∧
    consequence ⟨stateIncomePrepaymentsCode x,some true,.stateIncomePrepayments x⟩ = .effect (.stateIncomePrepayments (decidePlan (stateIncomePrepaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def earlyIncomeEventCode : EarlyIncomeEventQuestion → Code
  | .ca19066 .. => .ca19066
  | .ca19351 .. => .ca19351

theorem earlyIncomeEvent_every_paragraph (x : EarlyIncomeEventQuestion) :
    coveredRows (earlyIncomeEventPlan x) (earlyIncomeEventCode x).words ∧
    consequence ⟨earlyIncomeEventCode x,some true,.earlyIncomeEvent x⟩ = .effect (.earlyIncomeEvent (decidePlan (earlyIncomeEventPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundOfIncomeAdvanceCode : RefundOfIncomeAdvanceQuestion → Code
  | .ca19355 .. => .ca19355
  | .ca19361 .. => .ca19361

theorem refundOfIncomeAdvance_every_paragraph (x : RefundOfIncomeAdvanceQuestion) :
    coveredRows (refundOfIncomeAdvancePlan x) (refundOfIncomeAdvanceCode x).words ∧
    consequence ⟨refundOfIncomeAdvanceCode x,some true,.refundOfIncomeAdvance x⟩ = .effect (.refundOfIncomeAdvance (decidePlan (refundOfIncomeAdvancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sCompanyTransfersCode : SCompanyTransfersQuestion → Code
  | .ca19365 .. => .ca19365

theorem sCompanyTransfers_every_paragraph (x : SCompanyTransfersQuestion) :
    coveredRows (sCompanyTransfersPlan x) (sCompanyTransfersCode x).words ∧
    consequence ⟨sCompanyTransfersCode x,some true,.sCompanyTransfers x⟩ = .effect (.sCompanyTransfers (decidePlan (sCompanyTransfersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def invalidBenefitOrFeeCode : InvalidBenefitOrFeeQuestion → Code
  | .ca19393 .. => .ca19393
  | .ca19394 .. => .ca19394

theorem invalidBenefitOrFee_every_paragraph (x : InvalidBenefitOrFeeQuestion) :
    coveredRows (invalidBenefitOrFeePlan x) (invalidBenefitOrFeeCode x).words ∧
    consequence ⟨invalidBenefitOrFeeCode x,some true,.invalidBenefitOrFee x⟩ = .effect (.invalidBenefitOrFee (decidePlan (invalidBenefitOrFeePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ordinaryFranchisePeriodsCode : OrdinaryFranchisePeriodsQuestion → Code
  | .ca19306 .. => .ca19306
  | .ca19316 .. => .ca19316

theorem ordinaryFranchisePeriods_every_paragraph (x : OrdinaryFranchisePeriodsQuestion) :
    coveredRows (ordinaryFranchisePeriodsPlan x) (ordinaryFranchisePeriodsCode x).words ∧
    consequence ⟨ordinaryFranchisePeriodsCode x,some true,.ordinaryFranchisePeriods x⟩ = .effect (.ordinaryFranchisePeriods (decidePlan (ordinaryFranchisePeriodsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def waiverAndClaimPeriodsCode : WaiverAndClaimPeriodsQuestion → Code
  | .ca19065 .. => .ca19065
  | .ca19067 .. => .ca19067
  | .ca19308 .. => .ca19308
  | .ca19309 .. => .ca19309

theorem waiverAndClaimPeriods_every_paragraph (x : WaiverAndClaimPeriodsQuestion) :
    coveredRows (waiverAndClaimPeriodsPlan x) (waiverAndClaimPeriodsCode x).words ∧
    consequence ⟨waiverAndClaimPeriodsCode x,some true,.waiverAndClaimPeriods x⟩ = .effect (.waiverAndClaimPeriods (decidePlan (waiverAndClaimPeriodsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def registeredPartnershipTimesCode : RegisteredPartnershipTimesQuestion → Code
  | .ca19063 .. => .ca19063
  | .ca19313 .. => .ca19313

theorem registeredPartnershipTimes_every_paragraph (x : RegisteredPartnershipTimesQuestion) :
    coveredRows (registeredPartnershipTimesPlan x) (registeredPartnershipTimesCode x).words ∧
    consequence ⟨registeredPartnershipTimesCode x,some true,.registeredPartnershipTimes x⟩ = .effect (.registeredPartnershipTimes (decidePlan (registeredPartnershipTimesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def worthlessItemAndInterestCode : WorthlessItemAndInterestQuestion → Code
  | .ca19312 .. => .ca19312
  | .ca19350 .. => .ca19350

theorem worthlessItemAndInterest_every_paragraph (x : WorthlessItemAndInterestQuestion) :
    coveredRows (worthlessItemAndInterestPlan x) (worthlessItemAndInterestCode x).words ∧
    consequence ⟨worthlessItemAndInterestCode x,some true,.worthlessItemAndInterest x⟩ = .effect (.worthlessItemAndInterest (decidePlan (worthlessItemAndInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def interstateRefundClockCode : InterstateRefundClockQuestion → Code
  | .ca19311x5 .. => .ca19311x5

theorem interstateRefundClock_every_paragraph (x : InterstateRefundClockQuestion) :
    coveredRows (interstateRefundClockPlan x) (interstateRefundClockCode x).words ∧
    consequence ⟨interstateRefundClockCode x,some true,.interstateRefundClock x⟩ = .effect (.interstateRefundClock (decidePlan (interstateRefundClockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeItemShiftsCode : IncomeItemShiftsQuestion → Code
  | .ca19110 .. => .ca19110
  | .ca19314 .. => .ca19314

theorem incomeItemShifts_every_paragraph (x : IncomeItemShiftsQuestion) :
    coveredRows (incomeItemShiftsPlan x) (incomeItemShiftsCode x).words ∧
    consequence ⟨incomeItemShiftsCode x,some true,.incomeItemShifts x⟩ = .effect (.incomeItemShifts (decidePlan (incomeItemShiftsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30243x5 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca30243x5 (urgentHearingExample "30201"))
  | .ca32313 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca32313 (urgentHearingExample "32271"))
  | .ca38435 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca38435 (urgentHearingExample "38411"))
  | .ca43352 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca43352 (urgentHearingExample "43201"))
  | .ca45353 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca45353 (urgentHearingExample "45201"))
  | .ca46303 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca46303 (urgentHearingExample "46201"))
  | .ca50120x3 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca50120x3 (urgentHearingExample "50113"))
  | .ca55103 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca55103 (urgentHearingExample "55061"))
  | .ca60333 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca60333 (urgentHearingExample "60310"))
  | .ca7700x5 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca7700x5 (urgentHearingExample "7670"))
  | .ca8828x5 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca8828x5 (urgentHearingExample "8776"))
  | .ca6538x5 => interpretationOf library urgentHearingCode urgentHearingPlan
      .urgentHearing .urgentHearing urgentHearing_every_paragraph (.ca6538x5 (urgentHearingExample "6481"))
  | .ca60334 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca60334 (weekEndingJune true))
  | .ca60335 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca60335 (weekEndingJune true))
  | .ca60336 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca60336 (weekEndingJune true))
  | .ca60337 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca60337 (weekEndingJune true))
  | .ca60338 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca60338 (weekEndingJune true))
  | .ca60339 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca60339 (urgentDebtExample "60310" "60330"))
  | .ca7701 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca7701 (weekEndingJune false))
  | .ca7702 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca7702 (weekEndingJune false))
  | .ca7703 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca7703 (weekEndingJune false))
  | .ca7704 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca7704 (weekEndingJune false))
  | .ca7705 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca7705 (weekEndingJune false))
  | .ca7706 => interpretationOf library weeklyFuelCode weeklyFuelPlan
      .weeklyFuel .weeklyFuel weeklyFuel_every_paragraph (.ca7706 (urgentDebtExample "7670" "7698"))
  | .ca30459x1 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca30459x1 disputeExample)
  | .ca32471 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca32471 disputeExample)
  | .ca40211 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca40211 disputeExample)
  | .ca41171 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca41171 disputeExample)
  | .ca43522 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca43522 disputeExample)
  | .ca45867 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca45867 disputeExample)
  | .ca46622 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca46622 disputeExample)
  | .ca50156x11 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca50156x11 disputeExample)
  | .ca55332 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca55332 disputeExample)
  | .ca60636 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca60636 disputeExample)
  | .ca7093x5 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca7093x5 disputeExample)
  | .ca9271 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca9271 disputeExample)
  | .ca19442 => interpretationOf library civilSettlementsCode civilSettlementsPlan
      .civilSettlements .civilSettlements civilSettlements_every_paragraph (.ca19442 disputeExample)
  | .ca19441 => interpretationOf library closingWithFTBCode closingWithFTBPlan
      .closingWithFTB .closingWithFTB closingWithFTB_every_paragraph (.ca19441 closingExample)
  | .ca19443 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca19443 (offerRecordExample .income .standing))
  | .ca30459x15v202247435 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca30459x15v202247435 (offerRecordExample (.excise (.program .tobacco)) .until2028))
  | .ca30459x15v202247436 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca30459x15v202247436 (offerRecordExample (.excise (.program .tobacco)) .from2028))
  | .ca32471x5v202247438 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca32471x5v202247438 (offerRecordExample (.excise (.program .alcohol)) .until2028))
  | .ca32471x5v202247439 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca32471x5v202247439 (offerRecordExample (.excise (.program .alcohol)) .from2028))
  | .ca38800 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca38800 (offerRecordExample (.excise .timber) .standing))
  | .ca40211x5 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca40211x5 (offerRecordExample (.excise (.program .energy)) .standing))
  | .ca41171x5v202247464 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca41171x5v202247464 (offerRecordExample (.excise (.program .phone)) .until2028))
  | .ca41171x5v202247465 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca41171x5v202247465 (offerRecordExample (.excise (.program .phone)) .from2028))
  | .ca43522x5 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca43522x5 (offerRecordExample (.excise (.program .hazard)) .standing))
  | .ca45867x5 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca45867x5 (offerRecordExample (.excise (.program .waste)) .standing))
  | .ca46628v202247488 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca46628v202247488 (offerRecordExample (.excise (.program .oil)) .until2028))
  | .ca46628v202247489 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca46628v202247489 (offerRecordExample (.excise (.program .oil)) .from2028))
  | .ca50156x18v202247497 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca50156x18v202247497 (offerRecordExample (.excise (.program .tank)) .until2028))
  | .ca50156x18v202247498 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca50156x18v202247498 (offerRecordExample (.excise (.program .tank)) .from2028))
  | .ca55332x5v2022474107 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca55332x5v2022474107 (offerRecordExample (.excise (.program .feeCollect)) .until2028))
  | .ca55332x5v2022474108 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca55332x5v2022474108 (offerRecordExample (.excise (.program .feeCollect)) .from2028))
  | .ca60637v2022474117 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca60637v2022474117 (offerRecordExample (.excise (.program .diesel)) .until2028))
  | .ca60637v2022474118 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca60637v2022474118 (offerRecordExample (.excise (.program .diesel)) .from2028))
  | .ca7093x6v202247410 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca7093x6v202247410 (offerRecordExample .sales .until2028))
  | .ca7093x6v202247411 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca7093x6v202247411 (offerRecordExample .sales .from2028))
  | .ca9278v202247425 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca9278v202247425 (offerRecordExample (.excise (.program .useFuel)) .until2028))
  | .ca9278v202247426 => interpretationOf library compromisedLiabilitiesCode compromisedLiabilitiesPlan
      .compromisedLiabilities .compromisedLiabilities compromisedLiabilities_every_paragraph (.ca9278v202247426 (offerRecordExample (.excise (.program .useFuel)) .from2028))
  | .ca19321 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19321 contestedIncomeRefund)
  | .ca19323 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19323 contestedIncomeRefund)
  | .ca19324 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19324 contestedIncomeRefund)
  | .ca19331 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19331 silentIncomeRefund)
  | .ca19333 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19333 contestedIncomeRefund)
  | .ca19334 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19334 contestedIncomeRefund)
  | .ca19342 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19342 contestedIncomeRefund)
  | .ca19343 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19343 contestedIncomeRefund)
  | .ca19345 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19345 contestedIncomeRefund)
  | .ca19346 => interpretationOf library administrativeIncomeRefundCode administrativeIncomeRefundPlan
      .administrativeIncomeRefund .administrativeIncomeRefund administrativeIncomeRefund_every_paragraph (.ca19346 contestedIncomeRefund)
  | .ca19332 => interpretationOf library incomeAppealPapersCode incomeAppealPapersPlan
      .incomeAppealPapers .incomeAppealPapers incomeAppealPapers_every_paragraph (.ca19332 paperRefundExample)
  | .ca19344 => interpretationOf library incomeAppealPapersCode incomeAppealPapersPlan
      .incomeAppealPapers .incomeAppealPapers incomeAppealPapers_every_paragraph (.ca19344 paperRefundExample)
  | .ca19335 => interpretationOf library incomeAppealPapersCode incomeAppealPapersPlan
      .incomeAppealPapers .incomeAppealPapers incomeAppealPapers_every_paragraph (.ca19335 paidOnDecisionDay)
  | .ca19347 => interpretationOf library incomeRefundLitigationCode incomeRefundLitigationPlan
      .incomeRefundLitigation .incomeRefundLitigation incomeRefundLitigation_every_paragraph (.ca19347 contestedIncomeRefund)
  | .ca19348 => interpretationOf library incomeRefundLitigationCode incomeRefundLitigationPlan
      .incomeRefundLitigation .incomeRefundLitigation incomeRefundLitigation_every_paragraph (.ca19348 silentIncomeRefund)
  | .ca19382 => interpretationOf library incomeRefundLitigationCode incomeRefundLitigationPlan
      .incomeRefundLitigation .incomeRefundLitigation incomeRefundLitigation_every_paragraph (.ca19382 contestedIncomeRefund)
  | .ca19384 => interpretationOf library incomeRefundLitigationCode incomeRefundLitigationPlan
      .incomeRefundLitigation .incomeRefundLitigation incomeRefundLitigation_every_paragraph (.ca19384 contestedIncomeRefund)
  | .ca19385 => interpretationOf library incomeRefundLitigationCode incomeRefundLitigationPlan
      .incomeRefundLitigation .incomeRefundLitigation incomeRefundLitigation_every_paragraph (.ca19385 silentIncomeRefund)
  | .ca19390 => interpretationOf library incomeRefundLitigationCode incomeRefundLitigationPlan
      .incomeRefundLitigation .incomeRefundLitigation incomeRefundLitigation_every_paragraph (.ca19390 (delayedDocket ⟨2030,4,16⟩))
  | .ca19383 => interpretationOf library franchiseRefundComplaintCode franchiseRefundComplaintPlan
      .franchiseRefundComplaint .franchiseRefundComplaint franchiseRefundComplaint_every_paragraph (.ca19383 suitCredit)
  | .ca19387 => interpretationOf library franchiseRefundComplaintCode franchiseRefundComplaintPlan
      .franchiseRefundComplaint .franchiseRefundComplaint franchiseRefundComplaint_every_paragraph (.ca19387 complaintExample)
  | .ca19388 => interpretationOf library franchiseRefundComplaintCode franchiseRefundComplaintPlan
      .franchiseRefundComplaint .franchiseRefundComplaint franchiseRefundComplaint_every_paragraph (.ca19388 complaintExample)
  | .ca19389 => interpretationOf library franchiseRefundComplaintCode franchiseRefundComplaintPlan
      .franchiseRefundComplaint .franchiseRefundComplaint franchiseRefundComplaint_every_paragraph (.ca19389 complaintExample)
  | .ca19381 => interpretationOf library residencyChallengeCode residencyChallengePlan
      .residencyChallenge .residencyChallenge residencyChallenge_every_paragraph (.ca19381 residenceOnlyCase)
  | .ca19301 => interpretationOf library balanceOfFranchiseRefundCode balanceOfFranchiseRefundPlan
      .balanceOfFranchiseRefund .balanceOfFranchiseRefund balanceOfFranchiseRefund_every_paragraph (.ca19301 (jointRefundCase .ftbFindsOverpayment))
  | .ca19302 => interpretationOf library balanceOfFranchiseRefundCode balanceOfFranchiseRefundPlan
      .balanceOfFranchiseRefund .balanceOfFranchiseRefund balanceOfFranchiseRefund_every_paragraph (.ca19302 (jointRefundCase .ftbFindsNotRequired))
  | .ca19392 => interpretationOf library balanceOfFranchiseRefundCode balanceOfFranchiseRefundPlan
      .balanceOfFranchiseRefund .balanceOfFranchiseRefund balanceOfFranchiseRefund_every_paragraph (.ca19392 (jointRefundCase .judgmentAgainstFTB))
  | .ca19431 => interpretationOf library balanceOfFranchiseRefundCode balanceOfFranchiseRefundPlan
      .balanceOfFranchiseRefund .balanceOfFranchiseRefund balanceOfFranchiseRefund_every_paragraph (.ca19431 (jointRefundCase .illegallyLevied))
  | .ca19303 => interpretationOf library directDepositDutiesCode directDepositDutiesPlan
      .directDepositDuties .directDepositDuties directDepositDuties_every_paragraph (.ca19303 depositsToTrusts)
  | .ca19304 => interpretationOf library directDepositDutiesCode directDepositDutiesPlan
      .directDepositDuties .directDepositDuties directDepositDuties_every_paragraph (.ca19304 depositsToTrusts)
  | .ca19002 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19002 incomeAdvanceExample)
  | .ca19007 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19007 incomeAdvanceExample)
  | .ca19307 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19307 incomeAdvanceExample)
  | .ca19354 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19354 incomeAdvanceExample)
  | .ca19362 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19362 incomeAdvanceExample)
  | .ca19363 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19363 incomeAdvanceExample)
  | .ca19364 => interpretationOf library stateIncomePrepaymentsCode stateIncomePrepaymentsPlan
      .stateIncomePrepayments .stateIncomePrepayments stateIncomePrepayments_every_paragraph (.ca19364 incomeAdvanceExample)
  | .ca19066 => interpretationOf library earlyIncomeEventCode earlyIncomeEventPlan
      .earlyIncomeEvent .earlyIncomeEvent earlyIncomeEvent_every_paragraph (.ca19066 (sampleWithholdingDates 19065))
  | .ca19351 => interpretationOf library earlyIncomeEventCode earlyIncomeEventPlan
      .earlyIncomeEvent .earlyIncomeEvent earlyIncomeEvent_every_paragraph (.ca19351 (sampleWithholdingDates 19391))
  | .ca19355 => interpretationOf library refundOfIncomeAdvanceCode refundOfIncomeAdvancePlan
      .refundOfIncomeAdvance .refundOfIncomeAdvance refundOfIncomeAdvance_every_paragraph (.ca19355 returnedWithholding)
  | .ca19361 => interpretationOf library refundOfIncomeAdvanceCode refundOfIncomeAdvancePlan
      .refundOfIncomeAdvance .refundOfIncomeAdvance refundOfIncomeAdvance_every_paragraph (.ca19361 returnedWithholding)
  | .ca19365 => interpretationOf library sCompanyTransfersCode sCompanyTransfersPlan
      .sCompanyTransfers .sCompanyTransfers sCompanyTransfers_every_paragraph (.ca19365 transferExample)
  | .ca19393 => interpretationOf library invalidBenefitOrFeeCode invalidBenefitOrFeePlan
      .invalidBenefitOrFee .invalidBenefitOrFee invalidBenefitOrFee_every_paragraph (.ca19393 filmProvisionExample)
  | .ca19394 => interpretationOf library invalidBenefitOrFeeCode invalidBenefitOrFeePlan
      .invalidBenefitOrFee .invalidBenefitOrFee invalidBenefitOrFee_every_paragraph (.ca19394 feeChallengeExample)
  | .ca19306 => interpretationOf library ordinaryFranchisePeriodsCode ordinaryFranchisePeriodsPlan
      .ordinaryFranchisePeriods .ordinaryFranchisePeriods ordinaryFranchisePeriods_every_paragraph (.ca19306 extendedClaimClock)
  | .ca19316 => interpretationOf library ordinaryFranchisePeriodsCode ordinaryFranchisePeriodsPlan
      .ordinaryFranchisePeriods .ordinaryFranchisePeriods ordinaryFranchisePeriods_every_paragraph (.ca19316 (ReturnsAndCollectionLaw.overlappingDays "19306" 12))
  | .ca19065 => interpretationOf library waiverAndClaimPeriodsCode waiverAndClaimPeriodsPlan
      .waiverAndClaimPeriods .waiverAndClaimPeriods waiverAndClaimPeriods_every_paragraph (.ca19065 (consentExample 9))
  | .ca19067 => interpretationOf library waiverAndClaimPeriodsCode waiverAndClaimPeriodsPlan
      .waiverAndClaimPeriods .waiverAndClaimPeriods waiverAndClaimPeriods_every_paragraph (.ca19067 (consentExample 9))
  | .ca19308 => interpretationOf library waiverAndClaimPeriodsCode waiverAndClaimPeriodsPlan
      .waiverAndClaimPeriods .waiverAndClaimPeriods waiverAndClaimPeriods_every_paragraph (.ca19308 (consentExample 9))
  | .ca19309 => interpretationOf library waiverAndClaimPeriodsCode waiverAndClaimPeriodsPlan
      .waiverAndClaimPeriods .waiverAndClaimPeriods waiverAndClaimPeriods_every_paragraph (.ca19309 (consentExample 4))
  | .ca19063 => interpretationOf library registeredPartnershipTimesCode registeredPartnershipTimesPlan
      .registeredPartnershipTimes .registeredPartnershipTimes registeredPartnershipTimes_every_paragraph (.ca19063 partnershipPeriods)
  | .ca19313 => interpretationOf library registeredPartnershipTimesCode registeredPartnershipTimesPlan
      .registeredPartnershipTimes .registeredPartnershipTimes registeredPartnershipTimes_every_paragraph (.ca19313 partnershipPeriods)
  | .ca19312 => interpretationOf library worthlessItemAndInterestCode worthlessItemAndInterestPlan
      .worthlessItemAndInterest .worthlessItemAndInterest worthlessItemAndInterest_every_paragraph (.ca19312 worthlessExample)
  | .ca19350 => interpretationOf library worthlessItemAndInterestCode worthlessItemAndInterestPlan
      .worthlessItemAndInterest .worthlessItemAndInterest worthlessItemAndInterest_every_paragraph (.ca19350 worthlessExample)
  | .ca19311x5 => interpretationOf library interstateRefundClockCode interstateRefundClockPlan
      .interstateRefundClock .interstateRefundClock interstateRefundClock_every_paragraph (.ca19311x5 interstateExample)
  | .ca19110 => interpretationOf library incomeItemShiftsCode incomeItemShiftsPlan
      .incomeItemShifts .incomeItemShifts incomeItemShifts_every_paragraph (.ca19110 parentCorrection)
  | .ca19314 => interpretationOf library incomeItemShiftsCode incomeItemShiftsPlan
      .incomeItemShifts .incomeItemShifts incomeItemShifts_every_paragraph (.ca19314 parentCorrection)

def catalog : List Code := [
  .ca30243x5, .ca32313, .ca38435, .ca43352, .ca45353,
  .ca46303, .ca50120x3, .ca55103, .ca60333, .ca7700x5,
  .ca8828x5, .ca6538x5, .ca60334, .ca60335, .ca60336,
  .ca60337, .ca60338, .ca60339, .ca7701, .ca7702,
  .ca7703, .ca7704, .ca7705, .ca7706, .ca30459x1,
  .ca32471, .ca40211, .ca41171, .ca43522, .ca45867,
  .ca46622, .ca50156x11, .ca55332, .ca60636, .ca7093x5,
  .ca9271, .ca19442, .ca19441, .ca19443, .ca30459x15v202247435,
  .ca30459x15v202247436, .ca32471x5v202247438, .ca32471x5v202247439, .ca38800, .ca40211x5,
  .ca41171x5v202247464, .ca41171x5v202247465, .ca43522x5, .ca45867x5, .ca46628v202247488,
  .ca46628v202247489, .ca50156x18v202247497, .ca50156x18v202247498, .ca55332x5v2022474107, .ca55332x5v2022474108,
  .ca60637v2022474117, .ca60637v2022474118, .ca7093x6v202247410, .ca7093x6v202247411, .ca9278v202247425,
  .ca9278v202247426, .ca19321, .ca19323, .ca19324, .ca19331,
  .ca19333, .ca19334, .ca19342, .ca19343, .ca19345,
  .ca19346, .ca19332, .ca19344, .ca19335, .ca19347,
  .ca19348, .ca19382, .ca19384, .ca19385, .ca19390,
  .ca19383, .ca19387, .ca19388, .ca19389, .ca19381,
  .ca19301, .ca19302, .ca19392, .ca19431, .ca19303,
  .ca19304, .ca19002, .ca19007, .ca19307, .ca19354,
  .ca19362, .ca19363, .ca19364, .ca19066, .ca19351,
  .ca19355, .ca19361, .ca19365, .ca19393, .ca19394,
  .ca19306, .ca19316, .ca19065, .ca19067, .ca19308,
  .ca19309, .ca19063, .ca19313, .ca19312, .ca19350,
  .ca19311x5, .ca19110, .ca19314]
end TaxLaw.StateProcedureUrgentHearingLaw
