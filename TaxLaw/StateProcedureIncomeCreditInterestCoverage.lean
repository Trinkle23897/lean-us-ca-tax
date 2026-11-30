import TaxLaw.StateProcedureIncomeCreditInterestRules
namespace TaxLaw.StateProcedureIncomeCreditInterestLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def incomeCreditInterestCode : IncomeCreditInterestQuestion → Code
  | .ca19325 .. => .ca19325
  | .ca19340 .. => .ca19340
  | .ca19341 .. => .ca19341
  | .ca19349 .. => .ca19349
  | .ca19391 .. => .ca19391

theorem incomeCreditInterest_every_paragraph (x : IncomeCreditInterestQuestion) :
    coveredRows (incomeCreditInterestPlan x) (incomeCreditInterestCode x).words ∧
    consequence ⟨incomeCreditInterestCode x,some true,.incomeCreditInterest x⟩ = .effect (.incomeCreditInterest (decidePlan (incomeCreditInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mistakenIncomePaymentsCode : MistakenIncomePaymentsQuestion → Code
  | .ca19043 .. => .ca19043
  | .ca19051 .. => .ca19051
  | .ca19368 .. => .ca19368
  | .ca19411 .. => .ca19411

theorem mistakenIncomePayments_every_paragraph (x : MistakenIncomePaymentsQuestion) :
    coveredRows (mistakenIncomePaymentsPlan x) (mistakenIncomePaymentsCode x).words ∧
    consequence ⟨mistakenIncomePaymentsCode x,some true,.mistakenIncomePayments x⟩ = .effect (.mistakenIncomePayments (decidePlan (mistakenIncomePaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeAssessmentNoticeCode : IncomeAssessmentNoticeQuestion → Code
  | .ca19031 .. => .ca19031
  | .ca19032 .. => .ca19032
  | .ca19033 .. => .ca19033
  | .ca19034 .. => .ca19034
  | .ca19035 .. => .ca19035
  | .ca19036 .. => .ca19036

theorem incomeAssessmentNotice_every_paragraph (x : IncomeAssessmentNoticeQuestion) :
    coveredRows (incomeAssessmentNoticePlan x) (incomeAssessmentNoticeCode x).words ∧
    consequence ⟨incomeAssessmentNoticeCode x,some true,.incomeAssessmentNotice x⟩ = .effect (.incomeAssessmentNotice (decidePlan (incomeAssessmentNoticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contestingIncomeDeficienciesCode : ContestingIncomeDeficienciesQuestion → Code
  | .ca19041 .. => .ca19041
  | .ca19042 .. => .ca19042
  | .ca19043x5 .. => .ca19043x5
  | .ca19044 .. => .ca19044
  | .ca19045 .. => .ca19045
  | .ca19046 .. => .ca19046
  | .ca19047 .. => .ca19047
  | .ca19048 .. => .ca19048
  | .ca19049 .. => .ca19049
  | .ca19050 .. => .ca19050

theorem contestingIncomeDeficiencies_every_paragraph (x : ContestingIncomeDeficienciesQuestion) :
    coveredRows (contestingIncomeDeficienciesPlan x) (contestingIncomeDeficienciesCode x).words ∧
    consequence ⟨contestingIncomeDeficienciesCode x,some true,.contestingIncomeDeficiencies x⟩ = .effect (.contestingIncomeDeficiencies (decidePlan (contestingIncomeDeficienciesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def interestErrorAndDelayCode : InterestErrorAndDelayQuestion → Code
  | .ca19104 .. => .ca19104

theorem interestErrorAndDelay_every_paragraph (x : InterestErrorAndDelayQuestion) :
    coveredRows (interestErrorAndDelayPlan x) (interestErrorAndDelayCode x).words ∧
    consequence ⟨interestErrorAndDelayCode x,some true,.interestErrorAndDelay x⟩ = .effect (.interestErrorAndDelay (decidePlan (interestErrorAndDelayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def districtTaxPowerCode : DistrictTaxPowerQuestion → Code
  | .ca7251 .. => .ca7251
  | .ca7251x1 .. => .ca7251x1
  | .ca7252 .. => .ca7252
  | .ca7253 .. => .ca7253
  | .ca7262x3 .. => .ca7262x3
  | .ca7285 .. => .ca7285
  | .ca7285x3 .. => .ca7285x3
  | .ca7285x5 .. => .ca7285x5
  | .ca7285x8 .. => .ca7285x8
  | .ca7285x9 .. => .ca7285x9
  | .ca7285x91 .. => .ca7285x91
  | .ca7285x92 .. => .ca7285x92

theorem districtTaxPower_every_paragraph (x : DistrictTaxPowerQuestion) :
    coveredRows (districtTaxPowerPlan x) (districtTaxPowerCode x).words ∧
    consequence ⟨districtTaxPowerCode x,some true,.districtTaxPower x⟩ = .effect (.districtTaxPower (decidePlan (districtTaxPowerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def districtOperationAndChallengeCode : DistrictOperationAndChallengeQuestion → Code
  | .ca7262x2 .. => .ca7262x2
  | .ca7265 .. => .ca7265
  | .ca7270 .. => .ca7270
  | .ca7270x5 .. => .ca7270x5

theorem districtOperationAndChallenge_every_paragraph (x : DistrictOperationAndChallengeQuestion) :
    coveredRows (districtOperationAndChallengePlan x) (districtOperationAndChallengeCode x).words ∧
    consequence ⟨districtOperationAndChallengeCode x,some true,.districtOperationAndChallenge x⟩ = .effect (.districtOperationAndChallenge (decidePlan (districtOperationAndChallengePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def districtSpecificCeilingsCode : DistrictSpecificCeilingsQuestion → Code
  | .ca7286x01 .. => .ca7286x01
  | .ca7286x03 .. => .ca7286x03
  | .ca7286x27 .. => .ca7286x27
  | .ca7287x11 .. => .ca7287x11
  | .ca7287x13 .. => .ca7287x13
  | .ca7287x15 .. => .ca7287x15
  | .ca7287x17 .. => .ca7287x17
  | .ca7287x19 .. => .ca7287x19
  | .ca7287x20 .. => .ca7287x20
  | .ca7287x24 .. => .ca7287x24
  | .ca7287x25 .. => .ca7287x25
  | .ca7287x26 .. => .ca7287x26
  | .ca7287x27 .. => .ca7287x27
  | .ca7287x29 .. => .ca7287x29
  | .ca7287x30 .. => .ca7287x30
  | .ca7287x31 .. => .ca7287x31
  | .ca7287x18 .. => .ca7287x18
  | .ca7294x7 .. => .ca7294x7
  | .ca7287x22 .. => .ca7287x22
  | .ca7287x28 .. => .ca7287x28
  | .ca7292x2 .. => .ca7292x2
  | .ca7292x4 .. => .ca7292x4
  | .ca7292x42 .. => .ca7292x42
  | .ca7292x9x1 .. => .ca7292x9x1
  | .ca7292x5 .. => .ca7292x5
  | .ca7292x8 .. => .ca7292x8
  | .ca7293 .. => .ca7293
  | .ca7294x1 .. => .ca7294x1
  | .ca7294x3 .. => .ca7294x3
  | .ca7294x5 .. => .ca7294x5
  | .ca7295 .. => .ca7295
  | .ca7297 .. => .ca7297
  | .ca7299 .. => .ca7299
  | .ca7300 .. => .ca7300
  | .ca7300x3 .. => .ca7300x3
  | .ca7300x5 .. => .ca7300x5
  | .ca7286x02 .. => .ca7286x02
  | .ca7286x28 .. => .ca7286x28
  | .ca7287x12 .. => .ca7287x12
  | .ca7287x14 .. => .ca7287x14
  | .ca7287x16 .. => .ca7287x16
  | .ca7292x3 .. => .ca7292x3
  | .ca7292x41 .. => .ca7292x41
  | .ca7292x43 .. => .ca7292x43
  | .ca7292x9x2 .. => .ca7292x9x2
  | .ca7292x6 .. => .ca7292x6
  | .ca7294 .. => .ca7294
  | .ca7294x2 .. => .ca7294x2
  | .ca7294x4 .. => .ca7294x4
  | .ca7296 .. => .ca7296
  | .ca7298 .. => .ca7298
  | .ca7300x1 .. => .ca7300x1
  | .ca7300x4 .. => .ca7300x4
  | .ca7300x6 .. => .ca7300x6

theorem districtSpecificCeilings_every_paragraph (x : DistrictSpecificCeilingsQuestion) :
    coveredRows (districtSpecificCeilingsPlan x) (districtSpecificCeilingsCode x).words ∧
    consequence ⟨districtSpecificCeilingsCode x,some true,.districtSpecificCeilings x⟩ = .effect (.districtSpecificCeilings (decidePlan (districtSpecificCeilingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dedicatedCityLeviesCode : DedicatedCityLeviesQuestion → Code
  | .ca7286x20 .. => .ca7286x20
  | .ca7286x21 .. => .ca7286x21
  | .ca7286x24 .. => .ca7286x24
  | .ca7286x25 .. => .ca7286x25
  | .ca7286x26 .. => .ca7286x26
  | .ca7286x44 .. => .ca7286x44
  | .ca7286x45 .. => .ca7286x45
  | .ca7286x48 .. => .ca7286x48
  | .ca7286x50 .. => .ca7286x50
  | .ca7286x52 .. => .ca7286x52
  | .ca7286x60 .. => .ca7286x60
  | .ca7286x70 .. => .ca7286x70
  | .ca7286x75 .. => .ca7286x75
  | .ca7286x80 .. => .ca7286x80
  | .ca7290 .. => .ca7290

theorem dedicatedCityLevies_every_paragraph (x : DedicatedCityLeviesQuestion) :
    coveredRows (dedicatedCityLeviesPlan x) (dedicatedCityLeviesCode x).words ∧
    consequence ⟨dedicatedCityLeviesCode x,some true,.dedicatedCityLevies x⟩ = .effect (.dedicatedCityLevies (decidePlan (dedicatedCityLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localCommunityPurposesCode : LocalCommunityPurposesQuestion → Code
  | .ca7286x43 .. => .ca7286x43
  | .ca7286x55 .. => .ca7286x55
  | .ca7286x59 .. => .ca7286x59
  | .ca7286x90 .. => .ca7286x90

theorem localCommunityPurposes_every_paragraph (x : LocalCommunityPurposesQuestion) :
    coveredRows (localCommunityPurposesPlan x) (localCommunityPurposesCode x).words ∧
    consequence ⟨localCommunityPurposesCode x,some true,.localCommunityPurposes x⟩ = .effect (.localCommunityPurposes (decidePlan (localCommunityPurposesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca19325 => interpretationOf library incomeCreditInterestCode incomeCreditInterestPlan
      .incomeCreditInterest .incomeCreditInterest incomeCreditInterest_every_paragraph (.ca19325 treatyCredit)
  | .ca19340 => interpretationOf library incomeCreditInterestCode incomeCreditInterestPlan
      .incomeCreditInterest .incomeCreditInterest incomeCreditInterest_every_paragraph (.ca19340 enteredCredit)
  | .ca19341 => interpretationOf library incomeCreditInterestCode incomeCreditInterestPlan
      .incomeCreditInterest .incomeCreditInterest incomeCreditInterest_every_paragraph (.ca19341 verifiedRenter)
  | .ca19349 => interpretationOf library incomeCreditInterestCode incomeCreditInterestPlan
      .incomeCreditInterest .incomeCreditInterest incomeCreditInterest_every_paragraph (.ca19349 unrelatedDeposit)
  | .ca19391 => interpretationOf library incomeCreditInterestCode incomeCreditInterestPlan
      .incomeCreditInterest .incomeCreditInterest incomeCreditInterest_every_paragraph (.ca19391 judgmentCredit)
  | .ca19043 => interpretationOf library mistakenIncomePaymentsCode mistakenIncomePaymentsPlan
      .mistakenIncomePayments .mistakenIncomePayments mistakenIncomePayments_every_paragraph (.ca19043 deficiencyExample)
  | .ca19051 => interpretationOf library mistakenIncomePaymentsCode mistakenIncomePaymentsPlan
      .mistakenIncomePayments .mistakenIncomePayments mistakenIncomePayments_every_paragraph (.ca19051 ⟨6000,7200,1200,true⟩)
  | .ca19368 => interpretationOf library mistakenIncomePaymentsCode mistakenIncomePaymentsPlan
      .mistakenIncomePayments .mistakenIncomePayments mistakenIncomePayments_every_paragraph (.ca19368 redirectedToStranger)
  | .ca19411 => interpretationOf library mistakenIncomePaymentsCode mistakenIncomePaymentsPlan
      .mistakenIncomePayments .mistakenIncomePayments mistakenIncomePayments_every_paragraph (.ca19411 mistakenSuit)
  | .ca19031 => interpretationOf library incomeAssessmentNoticeCode incomeAssessmentNoticePlan
      .incomeAssessmentNotice .incomeAssessmentNotice incomeAssessmentNotice_every_paragraph (.ca19031 lostReturnNotice)
  | .ca19032 => interpretationOf library incomeAssessmentNoticeCode incomeAssessmentNoticePlan
      .incomeAssessmentNotice .incomeAssessmentNotice incomeAssessmentNotice_every_paragraph (.ca19032 lostReturnNotice)
  | .ca19033 => interpretationOf library incomeAssessmentNoticeCode incomeAssessmentNoticePlan
      .incomeAssessmentNotice .incomeAssessmentNotice incomeAssessmentNotice_every_paragraph (.ca19033 lostReturnNotice)
  | .ca19034 => interpretationOf library incomeAssessmentNoticeCode incomeAssessmentNoticePlan
      .incomeAssessmentNotice .incomeAssessmentNotice incomeAssessmentNotice_every_paragraph (.ca19034 lostReturnNotice)
  | .ca19035 => interpretationOf library incomeAssessmentNoticeCode incomeAssessmentNoticePlan
      .incomeAssessmentNotice .incomeAssessmentNotice incomeAssessmentNotice_every_paragraph (.ca19035 lostReturnNotice)
  | .ca19036 => interpretationOf library incomeAssessmentNoticeCode incomeAssessmentNoticePlan
      .incomeAssessmentNotice .incomeAssessmentNotice incomeAssessmentNotice_every_paragraph (.ca19036 ⟨"10.2",.penalty,8000⟩)
  | .ca19041 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19041 contestedPortion)
  | .ca19042 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19042 silentProposal)
  | .ca19043x5 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19043x5 adjustedLoss)
  | .ca19044 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19044 contestedPortion)
  | .ca19045 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19045 contestedPortion)
  | .ca19046 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19046 contestedPortion)
  | .ca19047 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19047 contestedPortion)
  | .ca19048 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19048 contestedPortion)
  | .ca19049 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19049 contestedPortion)
  | .ca19050 => interpretationOf library contestingIncomeDeficienciesCode contestingIncomeDeficienciesPlan
      .contestingIncomeDeficiencies .contestingIncomeDeficiencies contestingIncomeDeficiencies_every_paragraph (.ca19050 contestedPortion)
  | .ca19104 => interpretationOf library interestErrorAndDelayCode interestErrorAndDelayPlan
      .interestErrorAndDelay .interestErrorAndDelay interestErrorAndDelay_every_paragraph (.ca19104 IRSabatementAppeal)
  | .ca7251 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7251 districtTermExample)
  | .ca7251x1 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7251x1 davisMeasure)
  | .ca7252 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7252 districtTermExample)
  | .ca7253 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7253 districtTermExample)
  | .ca7262x3 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7262x3 vtaMeasure)
  | .ca7285 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285 (districtMeasure (.county "Yolo") false))
  | .ca7285x3 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285x3 ruralTax)
  | .ca7285x5 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285x5 ruralTax)
  | .ca7285x8 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285x8 schoolsMeasure)
  | .ca7285x9 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285x9 davisMeasure)
  | .ca7285x91 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285x91 (districtMeasure (.city "Davis" "Yolo") true))
  | .ca7285x92 => interpretationOf library districtTaxPowerCode districtTaxPowerPlan
      .districtTaxPower .districtTaxPower districtTaxPower_every_paragraph (.ca7285x92 davisMeasure)
  | .ca7262x2 => interpretationOf library districtOperationAndChallengeCode districtOperationAndChallengePlan
      .districtOperationAndChallenge .districtOperationAndChallenge districtOperationAndChallenge_every_paragraph (.ca7262x2 escrowedTax)
  | .ca7265 => interpretationOf library districtOperationAndChallengeCode districtOperationAndChallengePlan
      .districtOperationAndChallenge .districtOperationAndChallenge districtOperationAndChallenge_every_paragraph (.ca7265 districtCalendarExample)
  | .ca7270 => interpretationOf library districtOperationAndChallengeCode districtOperationAndChallengePlan
      .districtOperationAndChallenge .districtOperationAndChallenge districtOperationAndChallenge_every_paragraph (.ca7270 escrowedTax)
  | .ca7270x5 => interpretationOf library districtOperationAndChallengeCode districtOperationAndChallengePlan
      .districtOperationAndChallenge .districtOperationAndChallenge districtOperationAndChallenge_every_paragraph (.ca7270x5 validationAfterWeekend)
  | .ca7286x01 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7286x01 (localTaxExample limit7286x01 ⟨2024,11,5⟩))
  | .ca7286x03 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7286x03 (localTaxExample limit7286x03 ⟨2026,11,3⟩))
  | .ca7286x27 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7286x27 (localTaxExample limit7286x27 ⟨2020,11,3⟩))
  | .ca7287x11 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x11 (localTaxExample limit7287x11 ⟨2024,11,5⟩))
  | .ca7287x13 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x13 (localTaxExample limit7287x13 ⟨2024,11,5⟩))
  | .ca7287x15 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x15 (localTaxExample limit7287x15 ⟨2024,11,5⟩))
  | .ca7287x17 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x17 (localTaxExample limit7287x17 ⟨2026,11,3⟩))
  | .ca7287x19 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x19 (localTaxExample limit7287x19 ⟨2026,11,3⟩))
  | .ca7287x20 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x20 (localTaxExample limit7287x20 ⟨2026,11,3⟩))
  | .ca7287x24 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x24 (localTaxExample limit7287x24 ⟨2026,11,3⟩))
  | .ca7287x25 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x25 (localTaxExample limit7287x25 ⟨2026,11,3⟩))
  | .ca7287x26 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x26 (localTaxExample limit7287x26 ⟨2026,11,3⟩))
  | .ca7287x27 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x27 (localTaxExample limit7287x27 ⟨2026,11,3⟩))
  | .ca7287x29 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x29 (localTaxExample limit7287x29 ⟨2026,11,3⟩))
  | .ca7287x30 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x30 (localTaxExample limit7287x30 ⟨2026,11,3⟩))
  | .ca7287x31 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x31 (localTaxExample limit7287x31 ⟨2026,11,3⟩))
  | .ca7287x18 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x18 (localTaxExample limit7287x18 ⟨2026,11,3⟩))
  | .ca7294x7 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294x7 (localTaxExample limit7294x7 ⟨2026,11,3⟩))
  | .ca7287x22 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x22 (localTaxExample limit7287x22 ⟨2026,11,3⟩))
  | .ca7287x28 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x28 (localTaxExample limit7287x28 ⟨2026,11,3⟩))
  | .ca7292x2 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x2 (localTaxExample limit7292x2 ⟨2020,11,3⟩))
  | .ca7292x4 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x4 (localTaxExample limit7292x4 ⟨2024,11,5⟩))
  | .ca7292x42 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x42 (localTaxExample limit7292x42 ⟨2024,11,5⟩))
  | .ca7292x9x1 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x9x1 (localTaxExample limit7292x9x1 ⟨2024,11,5⟩))
  | .ca7292x5 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x5 (localTaxExample limit7292x5 ⟨2024,11,5⟩))
  | .ca7292x8 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x8 (localTaxExample limit7292x8 ⟨2024,11,5⟩))
  | .ca7293 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7293 (localTaxExample limit7293 ⟨2020,11,3⟩))
  | .ca7294x1 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294x1 (localTaxExample limit7294x1 ⟨2024,11,5⟩))
  | .ca7294x3 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294x3 (localTaxExample limit7294x3 ⟨2024,11,5⟩))
  | .ca7294x5 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294x5 (localTaxExample limit7294x5 ⟨2026,11,3⟩))
  | .ca7295 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7295 (localTaxExample limit7295 ⟨2024,11,5⟩))
  | .ca7297 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7297 (localTaxExample limit7297 ⟨2024,11,5⟩))
  | .ca7299 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7299 (localTaxExample limit7299 ⟨2024,11,5⟩))
  | .ca7300 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7300 (localTaxExample limit7300 ⟨2024,11,5⟩))
  | .ca7300x3 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7300x3 (localTaxExample limit7300x3 ⟨2024,11,5⟩))
  | .ca7300x5 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7300x5 (localTaxExample limit7300x5 ⟨2026,11,3⟩))
  | .ca7286x02 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7286x02 ({(localTaxExample limit7286x01 ⟨2024,11,5⟩) with asOf := ⟨2028,12,31⟩}))
  | .ca7286x28 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7286x28 ({(localTaxExample limit7286x27 ⟨2020,11,3⟩) with asOf := ⟨2022,12,31⟩}))
  | .ca7287x12 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x12 ({(localTaxExample limit7287x11 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7287x14 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x14 ({(localTaxExample limit7287x13 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7287x16 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7287x16 ({(localTaxExample limit7287x15 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7292x3 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x3 ({(localTaxExample limit7292x2 ⟨2020,11,3⟩) with asOf := ⟨2022,12,31⟩}))
  | .ca7292x41 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x41 ({(localTaxExample limit7292x4 ⟨2024,11,5⟩) with asOf := ⟨2028,12,31⟩}))
  | .ca7292x43 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x43 ({(localTaxExample limit7292x42 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7292x9x2 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x9x2 ({(localTaxExample limit7292x9x1 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7292x6 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7292x6 ({(localTaxExample limit7292x5 ⟨2024,11,5⟩) with asOf := ⟨2025,1,1⟩}))
  | .ca7294 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294 ({(localTaxExample limit7293 ⟨2020,11,3⟩) with asOf := ⟨2022,1,1⟩}))
  | .ca7294x2 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294x2 ({(localTaxExample limit7294x1 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7294x4 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7294x4 ({(localTaxExample limit7294x3 ⟨2024,11,5⟩) with asOf := ⟨2029,1,1⟩}))
  | .ca7296 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7296 ({(localTaxExample limit7295 ⟨2024,11,5⟩) with asOf := ⟨2026,1,1⟩}))
  | .ca7298 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7298 ({(localTaxExample limit7297 ⟨2024,11,5⟩) with asOf := ⟨2026,1,1⟩}))
  | .ca7300x1 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7300x1 ({(localTaxExample limit7300 ⟨2024,11,5⟩) with asOf := ⟨2027,1,1⟩}))
  | .ca7300x4 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7300x4 ({(localTaxExample limit7300x3 ⟨2024,11,5⟩) with asOf := ⟨2027,1,1⟩}))
  | .ca7300x6 => interpretationOf library districtSpecificCeilingsCode districtSpecificCeilingsPlan
      .districtSpecificCeilings .districtSpecificCeilings districtSpecificCeilings_every_paragraph (.ca7300x6 ({(localTaxExample limit7300x5 ⟨2026,11,3⟩) with asOf := ⟨2035,1,1⟩}))
  | .ca7286x20 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x20 (municipalExample .calexico "Imperial" .heffernanDistrict 5000))
  | .ca7286x21 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x21 (municipalExample .calexico "Imperial" .heffernanDistrict 5000))
  | .ca7286x24 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x24 (municipalExample .roads "Lake" .ownRoadMaintenance 7500))
  | .ca7286x25 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x25 (municipalExample .avalon "Los Angeles" .avalonHospitalAndClinic 5000))
  | .ca7286x26 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x26 (municipalExample .avalon "Los Angeles" .avalonHospitalAndClinic 5000))
  | .ca7286x44 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x44 (municipalExample .visalia "Tulare" .fire 2500))
  | .ca7286x45 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x45 (municipalExample .clearlake "Lake" .safetyWithinGov30052 2500))
  | .ca7286x48 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x48 (municipalExample .clovis "Fresno" .policeFireFacilitiesFurnitureEquipment 2500))
  | .ca7286x50 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x50 (municipalExample .fortBragg "Mendocino" .ownRoadRepairsOrBuilding 2500))
  | .ca7286x52 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x52 (municipalExample .woodland "Yolo" .generalRevenue 2500))
  | .ca7286x60 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x60 (municipalExample .truckee "Nevada" .ownRoadRepairsOrBuilding 5000))
  | .ca7286x70 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x70 (municipalExample .placerville "El Dorado" .definedPoliceService 1250))
  | .ca7286x75 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x75 (municipalExample .westSacramento "Yolo" .asOrdinancePrescribes 5000))
  | .ca7286x80 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7286x80 (municipalExample .sebastopol "Sonoma" .generalRevenue 1250))
  | .ca7290 => interpretationOf library dedicatedCityLeviesCode dedicatedCityLeviesPlan
      .dedicatedCityLevies .dedicatedCityLevies dedicatedCityLevies_every_paragraph (.ca7290 (municipalExample .davis "Yolo" .asOrdinancePrescribes 2500))
  | .ca7286x43 => interpretationOf library localCommunityPurposesCode localCommunityPurposesPlan
      .localCommunityPurposes .localCommunityPurposes localCommunityPurposes_every_paragraph (.ca7286x43 countyZoology)
  | .ca7286x55 => interpretationOf library localCommunityPurposesCode localCommunityPurposesPlan
      .localCommunityPurposes .localCommunityPurposes localCommunityPurposes_every_paragraph (.ca7286x55 communityLibrary)
  | .ca7286x59 => interpretationOf library localCommunityPurposesCode localCommunityPurposesPlan
      .localCommunityPurposes .localCommunityPurposes localCommunityPurposes_every_paragraph (.ca7286x59 communityLibrary)
  | .ca7286x90 => interpretationOf library localCommunityPurposesCode localCommunityPurposesPlan
      .localCommunityPurposes .localCommunityPurposes localCommunityPurposes_every_paragraph (.ca7286x90 countyParks)

def catalog : List Code := [
  .ca19325, .ca19340, .ca19341, .ca19349, .ca19391,
  .ca19043, .ca19051, .ca19368, .ca19411, .ca19031,
  .ca19032, .ca19033, .ca19034, .ca19035, .ca19036,
  .ca19041, .ca19042, .ca19043x5, .ca19044, .ca19045,
  .ca19046, .ca19047, .ca19048, .ca19049, .ca19050,
  .ca19104, .ca7251, .ca7251x1, .ca7252, .ca7253,
  .ca7262x3, .ca7285, .ca7285x3, .ca7285x5, .ca7285x8,
  .ca7285x9, .ca7285x91, .ca7285x92, .ca7262x2, .ca7265,
  .ca7270, .ca7270x5, .ca7286x01, .ca7286x03, .ca7286x27,
  .ca7287x11, .ca7287x13, .ca7287x15, .ca7287x17, .ca7287x19,
  .ca7287x20, .ca7287x24, .ca7287x25, .ca7287x26, .ca7287x27,
  .ca7287x29, .ca7287x30, .ca7287x31, .ca7287x18, .ca7294x7,
  .ca7287x22, .ca7287x28, .ca7292x2, .ca7292x4, .ca7292x42,
  .ca7292x9x1, .ca7292x5, .ca7292x8, .ca7293, .ca7294x1,
  .ca7294x3, .ca7294x5, .ca7295, .ca7297, .ca7299,
  .ca7300, .ca7300x3, .ca7300x5, .ca7286x02, .ca7286x28,
  .ca7287x12, .ca7287x14, .ca7287x16, .ca7292x3, .ca7292x41,
  .ca7292x43, .ca7292x9x2, .ca7292x6, .ca7294, .ca7294x2,
  .ca7294x4, .ca7296, .ca7298, .ca7300x1, .ca7300x4,
  .ca7300x6, .ca7286x20, .ca7286x21, .ca7286x24, .ca7286x25,
  .ca7286x26, .ca7286x44, .ca7286x45, .ca7286x48, .ca7286x50,
  .ca7286x52, .ca7286x60, .ca7286x70, .ca7286x75, .ca7286x80,
  .ca7290, .ca7286x43, .ca7286x55, .ca7286x59, .ca7286x90]
end TaxLaw.StateProcedureIncomeCreditInterestLaw
