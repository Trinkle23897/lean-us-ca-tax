import TaxLaw.StateProcedureAssessedBalancesRules
namespace TaxLaw.StateProcedureAssessedBalancesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def assessedBalancesCode : AssessedBalancesQuestion → Code
  | .ca30202 .. => .ca30202
  | .ca30223 .. => .ca30223
  | .ca38412 .. => .ca38412
  | .ca38423 .. => .ca38423
  | .ca40072 .. => .ca40072
  | .ca40083 .. => .ca40083
  | .ca41071 .. => .ca41071
  | .ca41082 .. => .ca41082
  | .ca46253 .. => .ca46253
  | .ca60302 .. => .ca60302
  | .ca60314 .. => .ca60314
  | .ca7661 .. => .ca7661
  | .ca7674 .. => .ca7674
  | .ca8777 .. => .ca8777
  | .ca8803 .. => .ca8803
  | .ca6482 .. => .ca6482
  | .ca6513 .. => .ca6513

theorem assessedBalances_every_paragraph (x : AssessedBalancesQuestion) :
    coveredRows (assessedBalancesPlan x) (assessedBalancesCode x).words ∧
    consequence ⟨assessedBalancesCode x,some true,.assessedBalances x⟩ = .effect (.assessedBalances (decidePlan (assessedBalancesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def overpaymentInterestDatesCode : OverpaymentInterestDatesQuestion → Code
  | .ca30179 .. => .ca30179
  | .ca30366 .. => .ca30366
  | .ca32405 .. => .ca32405
  | .ca38606 .. => .ca38606
  | .ca40116 .. => .ca40116
  | .ca41105 .. => .ca41105
  | .ca43455 .. => .ca43455
  | .ca45655 .. => .ca45655
  | .ca46506 .. => .ca46506
  | .ca50142x1 .. => .ca50142x1
  | .ca55225 .. => .ca55225
  | .ca60524 .. => .ca60524
  | .ca6907 .. => .ca6907
  | .ca8130 .. => .ca8130
  | .ca9155 .. => .ca9155

theorem overpaymentInterestDates_every_paragraph (x : OverpaymentInterestDatesQuestion) :
    coveredRows (overpaymentInterestDatesPlan x) (overpaymentInterestDatesCode x).words ∧
    consequence ⟨overpaymentInterestDatesCode x,some true,.overpaymentInterestDates x⟩ = .effect (.overpaymentInterestDates (decidePlan (overpaymentInterestDatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def intentionallyOverpaidCode : IntentionallyOverpaidQuestion → Code
  | .ca6908 .. => .ca6908

theorem intentionallyOverpaid_every_paragraph (x : IntentionallyOverpaidQuestion) :
    coveredRows (intentionallyOverpaidPlan x) (intentionallyOverpaidCode x).words ∧
    consequence ⟨intentionallyOverpaidCode x,some true,.intentionallyOverpaid x⟩ = .effect (.intentionallyOverpaid (decidePlan (intentionallyOverpaidPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exportNoInterestCode : ExportNoInterestQuestion → Code
  | .ca30179x1 .. => .ca30179x1

theorem exportNoInterest_every_paragraph (x : ExportNoInterestQuestion) :
    coveredRows (exportNoInterestPlan x) (exportNoInterestCode x).words ∧
    consequence ⟨exportNoInterestCode x,some true,.exportNoInterest x⟩ = .effect (.exportNoInterest (decidePlan (exportNoInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelClaimInterestCode : FuelClaimInterestQuestion → Code
  | .ca60511 .. => .ca60511
  | .ca8108 .. => .ca8108

theorem fuelClaimInterest_every_paragraph (x : FuelClaimInterestQuestion) :
    coveredRows (fuelClaimInterestPlan x) (fuelClaimInterestCode x).words ∧
    consequence ⟨fuelClaimInterestCode x,some true,.fuelClaimInterest x⟩ = .effect (.fuelClaimInterest (decidePlan (fuelClaimInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def railExcessInterestCode : RailExcessInterestQuestion → Code
  | .ca11555 .. => .ca11555

theorem railExcessInterest_every_paragraph (x : RailExcessInterestQuestion) :
    coveredRows (railExcessInterestPlan x) (railExcessInterestCode x).words ∧
    consequence ⟨railExcessInterestCode x,some true,.railExcessInterest x⟩ = .effect (.railExcessInterest (decidePlan (railExcessInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def periodLiabilityOffsetsCode : PeriodLiabilityOffsetsQuestion → Code
  | .ca30203 .. => .ca30203
  | .ca30222 .. => .ca30222
  | .ca38413 .. => .ca38413
  | .ca38422 .. => .ca38422
  | .ca40073 .. => .ca40073
  | .ca40082 .. => .ca40082
  | .ca41072 .. => .ca41072
  | .ca41081 .. => .ca41081
  | .ca46252 .. => .ca46252
  | .ca60356 .. => .ca60356
  | .ca7714 .. => .ca7714
  | .ca8778 .. => .ca8778
  | .ca8802 .. => .ca8802
  | .ca6483 .. => .ca6483
  | .ca6512 .. => .ca6512

theorem periodLiabilityOffsets_every_paragraph (x : PeriodLiabilityOffsetsQuestion) :
    coveredRows (periodLiabilityOffsetsPlan x) (periodLiabilityOffsetsCode x).words ∧
    consequence ⟨periodLiabilityOffsetsCode x,some true,.periodLiabilityOffsets x⟩ = .effect (.periodLiabilityOffsets (decidePlan (periodLiabilityOffsetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessmentDiscretionCode : AssessmentDiscretionQuestion → Code
  | .ca30201 .. => .ca30201
  | .ca38411 .. => .ca38411
  | .ca40071 .. => .ca40071
  | .ca41070 .. => .ca41070
  | .ca60310 .. => .ca60310
  | .ca7670 .. => .ca7670
  | .ca8776 .. => .ca8776
  | .ca6481 .. => .ca6481
  | .ca32271 .. => .ca32271
  | .ca43201 .. => .ca43201
  | .ca43201x01 .. => .ca43201x01
  | .ca45201 .. => .ca45201
  | .ca46201 .. => .ca46201
  | .ca50113 .. => .ca50113
  | .ca55061 .. => .ca55061

theorem assessmentDiscretion_every_paragraph (x : AssessmentDiscretionQuestion) :
    coveredRows (assessmentDiscretionPlan x) (assessmentDiscretionCode x).words ∧
    consequence ⟨assessmentDiscretionCode x,some true,.assessmentDiscretion x⟩ = .effect (.assessmentDiscretion (decidePlan (assessmentDiscretionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessedDeficiencyPenaltiesCode : AssessedDeficiencyPenaltiesQuestion → Code
  | .ca30204 .. => .ca30204
  | .ca38414 .. => .ca38414
  | .ca40074 .. => .ca40074
  | .ca41073 .. => .ca41073
  | .ca60312 .. => .ca60312
  | .ca7672 .. => .ca7672
  | .ca8779 .. => .ca8779
  | .ca6484 .. => .ca6484
  | .ca30205 .. => .ca30205
  | .ca38415 .. => .ca38415
  | .ca40075 .. => .ca40075
  | .ca41074 .. => .ca41074
  | .ca60313 .. => .ca60313
  | .ca7673 .. => .ca7673
  | .ca8780 .. => .ca8780
  | .ca6485 .. => .ca6485
  | .ca30224 .. => .ca30224
  | .ca38424 .. => .ca38424
  | .ca40084 .. => .ca40084
  | .ca41083 .. => .ca41083
  | .ca46254 .. => .ca46254
  | .ca8804 .. => .ca8804
  | .ca6514 .. => .ca6514
  | .ca60303 .. => .ca60303
  | .ca7662 .. => .ca7662

theorem assessedDeficiencyPenalties_every_paragraph (x : AssessedDeficiencyPenaltiesQuestion) :
    coveredRows (assessedDeficiencyPenaltiesPlan x) (assessedDeficiencyPenaltiesCode x).words ∧
    consequence ⟨assessedDeficiencyPenaltiesCode x,some true,.assessedDeficiencyPenalties x⟩ = .effect (.assessedDeficiencyPenalties (decidePlan (assessedDeficiencyPenaltiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def registeredOutOfStateCode : RegisteredOutOfStateQuestion → Code
  | .ca6485x1 .. => .ca6485x1

theorem registeredOutOfState_every_paragraph (x : RegisteredOutOfStateQuestion) :
    coveredRows (registeredOutOfStatePlan x) (registeredOutOfStateCode x).words ∧
    consequence ⟨registeredOutOfStateCode x,some true,.registeredOutOfState x⟩ = .effect (.registeredOutOfState (decidePlan (registeredOutOfStatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def unreportedMeasuresCode : UnreportedMeasuresQuestion → Code
  | .ca30221 .. => .ca30221
  | .ca32291 .. => .ca32291
  | .ca38421 .. => .ca38421
  | .ca40081 .. => .ca40081
  | .ca41080 .. => .ca41080
  | .ca46251 .. => .ca46251
  | .ca8801 .. => .ca8801
  | .ca6511 .. => .ca6511
  | .ca60301 .. => .ca60301
  | .ca7660 .. => .ca7660

theorem unreportedMeasures_every_paragraph (x : UnreportedMeasuresQuestion) :
    coveredRows (unreportedMeasuresPlan x) (unreportedMeasuresCode x).words ∧
    consequence ⟨unreportedMeasuresCode x,some true,.unreportedMeasures x⟩ = .effect (.unreportedMeasures (decidePlan (unreportedMeasuresPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30202 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca30202 exampleBalance)
  | .ca30223 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca30223 exampleBalance)
  | .ca38412 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca38412 exampleBalance)
  | .ca38423 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca38423 exampleBalance)
  | .ca40072 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca40072 exampleBalance)
  | .ca40083 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca40083 exampleBalance)
  | .ca41071 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca41071 exampleBalance)
  | .ca41082 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca41082 exampleBalance)
  | .ca46253 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca46253 exampleBalance)
  | .ca60302 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca60302 exampleBalance)
  | .ca60314 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca60314 exampleBalance)
  | .ca7661 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca7661 exampleBalance)
  | .ca7674 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca7674 exampleBalance)
  | .ca8777 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca8777 exampleBalance)
  | .ca8803 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca8803 exampleBalance)
  | .ca6482 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca6482 exampleBalance)
  | .ca6513 => interpretationOf library assessedBalancesCode assessedBalancesPlan
      .assessedBalances .assessedBalances assessedBalances_every_paragraph (.ca6513 exampleBalance)
  | .ca30179 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca30179 creditExample)
  | .ca30366 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca30366 creditExample)
  | .ca32405 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca32405 creditExample)
  | .ca38606 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca38606 creditExample)
  | .ca40116 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca40116 creditExample)
  | .ca41105 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca41105 creditExample)
  | .ca43455 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca43455 creditExample)
  | .ca45655 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca45655 creditExample)
  | .ca46506 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca46506 creditExample)
  | .ca50142x1 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca50142x1 creditExample)
  | .ca55225 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca55225 creditExample)
  | .ca60524 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca60524 creditExample)
  | .ca6907 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca6907 creditExample)
  | .ca8130 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca8130 creditExample)
  | .ca9155 => interpretationOf library overpaymentInterestDatesCode overpaymentInterestDatesPlan
      .overpaymentInterestDates .overpaymentInterestDates overpaymentInterestDates_every_paragraph (.ca9155 creditExample)
  | .ca6908 => interpretationOf library intentionallyOverpaidCode intentionallyOverpaidPlan
      .intentionallyOverpaid .intentionallyOverpaid intentionallyOverpaid_every_paragraph (.ca6908 ⟨400,false,false,true,some ⟨7,30⟩⟩)
  | .ca30179x1 => interpretationOf library exportNoInterestCode exportNoInterestPlan
      .exportNoInterest .exportNoInterest exportNoInterest_every_paragraph (.ca30179x1 exportExample)
  | .ca60511 => interpretationOf library fuelClaimInterestCode fuelClaimInterestPlan
      .fuelClaimInterest .fuelClaimInterest fuelClaimInterest_every_paragraph (.ca60511 {approvedFuel with receivedBy := .board})
  | .ca8108 => interpretationOf library fuelClaimInterestCode fuelClaimInterestPlan
      .fuelClaimInterest .fuelClaimInterest fuelClaimInterest_every_paragraph (.ca8108 approvedFuel)
  | .ca11555 => interpretationOf library railExcessInterestCode railExcessInterestPlan
      .railExcessInterest .railExcessInterest railExcessInterest_every_paragraph (.ca11555 railExample)
  | .ca30203 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca30203 comparativeOffset)
  | .ca30222 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca30222 comparativeOffset)
  | .ca38413 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca38413 comparativeOffset)
  | .ca38422 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca38422 comparativeOffset)
  | .ca40073 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca40073 comparativeOffset)
  | .ca40082 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca40082 comparativeOffset)
  | .ca41072 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca41072 comparativeOffset)
  | .ca41081 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca41081 comparativeOffset)
  | .ca46252 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca46252 comparativeOffset)
  | .ca60356 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca60356 comparativeOffset)
  | .ca7714 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca7714 comparativeOffset)
  | .ca8778 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca8778 comparativeOffset)
  | .ca8802 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca8802 comparativeOffset)
  | .ca6483 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca6483 comparativeOffset)
  | .ca6512 => interpretationOf library periodLiabilityOffsetsCode periodLiabilityOffsetsPlan
      .periodLiabilityOffsets .periodLiabilityOffsets periodLiabilityOffsets_every_paragraph (.ca6512 comparativeOffset)
  | .ca30201 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca30201 (sampleAssessment .board .taxpayer))
  | .ca38411 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca38411 (sampleAssessment .board .taxpayer))
  | .ca40071 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca40071 (sampleAssessment .board .electricUtility))
  | .ca41070 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca41070 (sampleAssessment .department .serviceUser))
  | .ca60310 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca60310 (sampleAssessment .board .taxpayer))
  | .ca7670 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca7670 (sampleAssessment .board .motorFuelSupplier))
  | .ca8776 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca8776 (sampleAssessment .board .fuelUser))
  | .ca6481 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca6481 (sampleAssessment .board .retailer))
  | .ca32271 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca32271 (sampleAssessment .board .taxpayer))
  | .ca43201 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca43201 (sampleAssessment .department .taxpayer))
  | .ca43201x01 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca43201x01 generatingExample)
  | .ca45201 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca45201 (sampleAssessment .department .feePayer))
  | .ca46201 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca46201 (sampleAssessment .board .feePayer))
  | .ca50113 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca50113 (sampleAssessment .department .feePayer))
  | .ca55061 => interpretationOf library assessmentDiscretionCode assessmentDiscretionPlan
      .assessmentDiscretion .assessmentDiscretion assessmentDiscretion_every_paragraph (.ca55061 (sampleAssessment .department .feePayer))
  | .ca30204 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca30204 faultExample)
  | .ca38414 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca38414 faultExample)
  | .ca40074 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca40074 faultExample)
  | .ca41073 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca41073 faultExample)
  | .ca60312 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca60312 faultExample)
  | .ca7672 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca7672 faultExample)
  | .ca8779 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca8779 faultExample)
  | .ca6484 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca6484 faultExample)
  | .ca30205 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca30205 faultExample)
  | .ca38415 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca38415 faultExample)
  | .ca40075 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca40075 faultExample)
  | .ca41074 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca41074 faultExample)
  | .ca60313 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca60313 faultExample)
  | .ca7673 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca7673 faultExample)
  | .ca8780 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca8780 faultExample)
  | .ca6485 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca6485 faultExample)
  | .ca30224 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca30224 faultExample)
  | .ca38424 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca38424 faultExample)
  | .ca40084 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca40084 faultExample)
  | .ca41083 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca41083 faultExample)
  | .ca46254 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca46254 faultExample)
  | .ca8804 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca8804 {faultExample with role := .fuelUser})
  | .ca6514 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca6514 faultExample)
  | .ca60303 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca60303 faultExample)
  | .ca7662 => interpretationOf library assessedDeficiencyPenaltiesCode assessedDeficiencyPenaltiesPlan
      .assessedDeficiencyPenalties .assessedDeficiencyPenalties assessedDeficiencyPenalties_every_paragraph (.ca7662 faultExample)
  | .ca6485x1 => interpretationOf library registeredOutOfStateCode registeredOutOfStatePlan
      .registeredOutOfState .registeredOutOfState registeredOutOfState_every_paragraph (.ca6485x1 ⟨.vessel,true,true,9401⟩)
  | .ca30221 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca30221 (missingExample .distributedCigarettes))
  | .ca32291 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca32291 (missingExample .alcoholSoldInState))
  | .ca38421 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca38421 (missingExample (.harvestedTimber 5)))
  | .ca40081 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca40081 (missingExample .kWhPurchasedForInStateConsumption))
  | .ca41080 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca41080 (missingExample .accessLines))
  | .ca46251 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca46251 (missingExample .feeCents))
  | .ca8801 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca8801 (missingExample .fuelUsed))
  | .ca6511 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca6511 (missingExample .grossReceiptsCents))
  | .ca60301 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca60301 (missingExample .dieselEntered))
  | .ca7660 => interpretationOf library unreportedMeasuresCode unreportedMeasuresPlan
      .unreportedMeasures .unreportedMeasures unreportedMeasures_every_paragraph (.ca7660 (missingExample .motorFuelSold))

def catalog : List Code := [
  .ca30202, .ca30223, .ca38412, .ca38423, .ca40072,
  .ca40083, .ca41071, .ca41082, .ca46253, .ca60302,
  .ca60314, .ca7661, .ca7674, .ca8777, .ca8803,
  .ca6482, .ca6513, .ca30179, .ca30366, .ca32405,
  .ca38606, .ca40116, .ca41105, .ca43455, .ca45655,
  .ca46506, .ca50142x1, .ca55225, .ca60524, .ca6907,
  .ca8130, .ca9155, .ca6908, .ca30179x1, .ca60511,
  .ca8108, .ca11555, .ca30203, .ca30222, .ca38413,
  .ca38422, .ca40073, .ca40082, .ca41072, .ca41081,
  .ca46252, .ca60356, .ca7714, .ca8778, .ca8802,
  .ca6483, .ca6512, .ca30201, .ca38411, .ca40071,
  .ca41070, .ca60310, .ca7670, .ca8776, .ca6481,
  .ca32271, .ca43201, .ca43201x01, .ca45201, .ca46201,
  .ca50113, .ca55061, .ca30204, .ca38414, .ca40074,
  .ca41073, .ca60312, .ca7672, .ca8779, .ca6484,
  .ca30205, .ca38415, .ca40075, .ca41074, .ca60313,
  .ca7673, .ca8780, .ca6485, .ca30224, .ca38424,
  .ca40084, .ca41083, .ca46254, .ca8804, .ca6514,
  .ca60303, .ca7662, .ca6485x1, .ca30221, .ca32291,
  .ca38421, .ca40081, .ca41080, .ca46251, .ca8801,
  .ca6511, .ca60301, .ca7660]
end TaxLaw.StateProcedureAssessedBalancesLaw
