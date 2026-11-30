import TaxLaw.BusinessCreditsInsurancePremiumBillRules
namespace TaxLaw.BusinessCreditsInsurancePremiumBillLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def insurancePremiumBillCode : InsurancePremiumBillQuestion → Code
  | .carrierPremium12002 .. => .carrierPremium12002
  | .carrierPremium12003 .. => .carrierPremium12003
  | .carrierPremium12009 .. => .carrierPremium12009
  | .carrierPremium12073 .. => .carrierPremium12073
  | .carrierPremium12074 .. => .carrierPremium12074
  | .carrierPremium12104 .. => .carrierPremium12104
  | .carrierPremium12201 .. => .carrierPremium12201
  | .carrierPremium12202 .. => .carrierPremium12202
  | .carrierPremium12204 .. => .carrierPremium12204
  | .carrierPremium12208 .. => .carrierPremium12208
  | .carrierPremium12209 .. => .carrierPremium12209
  | .carrierPremium12210 .. => .carrierPremium12210
  | .carrierPremium12231 .. => .carrierPremium12231
  | .carrierPremium12251 .. => .carrierPremium12251
  | .carrierPremium12253 .. => .carrierPremium12253
  | .carrierPremium12254 .. => .carrierPremium12254
  | .carrierPremium12257 .. => .carrierPremium12257
  | .carrierPremium12258 .. => .carrierPremium12258
  | .carrierPremium12260 .. => .carrierPremium12260

theorem insurancePremiumBill_every_paragraph (x : InsurancePremiumBillQuestion) :
    coveredRows (insurancePremiumBillPlan x) (insurancePremiumBillCode x).words ∧
    consequence ⟨insurancePremiumBillCode x,some true,.insurancePremiumBill x⟩ = .effect (.insurancePremiumBill (decidePlan (insurancePremiumBillPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insuranceProceedingCode : InsuranceProceedingQuestion → Code
  | .carrierReturn12301 .. => .carrierReturn12301
  | .carrierReturn12302 .. => .carrierReturn12302
  | .carrierReturn12303 .. => .carrierReturn12303
  | .carrierReturn12304 .. => .carrierReturn12304
  | .carrierReturn12305 .. => .carrierReturn12305
  | .carrierReturn12307 .. => .carrierReturn12307
  | .carrierReturn12412 .. => .carrierReturn12412
  | .carrierReturn12413 .. => .carrierReturn12413
  | .carrierReturn12421 .. => .carrierReturn12421
  | .carrierReturn12422 .. => .carrierReturn12422
  | .carrierReturn12423 .. => .carrierReturn12423
  | .carrierReturn12427 .. => .carrierReturn12427
  | .carrierReturn12428 .. => .carrierReturn12428
  | .carrierReturn12429 .. => .carrierReturn12429
  | .carrierReturn12431 .. => .carrierReturn12431
  | .carrierReturn12433 .. => .carrierReturn12433
  | .carrierReturn12434 .. => .carrierReturn12434
  | .carrierReturn12491 .. => .carrierReturn12491
  | .carrierReturn12493 .. => .carrierReturn12493
  | .carrierReturn12494 .. => .carrierReturn12494
  | .carrierReturn12601 .. => .carrierReturn12601
  | .carrierReturn12602 .. => .carrierReturn12602
  | .carrierReturn12631 .. => .carrierReturn12631
  | .carrierReturn12632 .. => .carrierReturn12632
  | .carrierReturn12636 .. => .carrierReturn12636
  | .carrierReturn12679 .. => .carrierReturn12679
  | .carrierReturn12681 .. => .carrierReturn12681
  | .carrierReturn12801 .. => .carrierReturn12801
  | .carrierReturn12951 .. => .carrierReturn12951
  | .carrierReturn12977 .. => .carrierReturn12977
  | .carrierReturn12983 .. => .carrierReturn12983
  | .carrierReturn12984 .. => .carrierReturn12984
  | .carrierReturn13203 .. => .carrierReturn13203
  | .carrierReturn13210 .. => .carrierReturn13210
  | .carrierReturn13220 .. => .carrierReturn13220
  | .carrierReturn13222 .. => .carrierReturn13222
  | .carrierReturn12631_5 .. => .carrierReturn12631_5
  | .carrierReturn12636_5 .. => .carrierReturn12636_5
  | .carrierReturn12983_1 .. => .carrierReturn12983_1

theorem insuranceProceeding_every_paragraph (x : InsuranceProceedingQuestion) :
    coveredRows (insuranceProceedingPlan x) (insuranceProceedingCode x).words ∧
    consequence ⟨insuranceProceedingCode x,some true,.insuranceProceeding x⟩ = .effect (.insuranceProceeding (decidePlan (insuranceProceedingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def formerEstateClaimsCode : FormerEstateClaimsQuestion → Code
  | .estateHistory13402 .. => .estateHistory13402
  | .estateHistory13501 .. => .estateHistory13501
  | .estateHistory13516 .. => .estateHistory13516
  | .estateHistory13550 .. => .estateHistory13550
  | .estateHistory13563 .. => .estateHistory13563
  | .estateHistory13610 .. => .estateHistory13610
  | .estateHistory13830 .. => .estateHistory13830
  | .estateHistory14151 .. => .estateHistory14151
  | .estateHistory14202 .. => .estateHistory14202
  | .estateHistory14203 .. => .estateHistory14203
  | .estateHistory14251 .. => .estateHistory14251
  | .estateHistory14302 .. => .estateHistory14302
  | .estateHistory16710 .. => .estateHistory16710
  | .estateHistory16720 .. => .estateHistory16720
  | .estateHistory16721 .. => .estateHistory16721
  | .estateHistory16730 .. => .estateHistory16730
  | .estateHistory16910 .. => .estateHistory16910

theorem formerEstateClaims_every_paragraph (x : FormerEstateClaimsQuestion) :
    coveredRows (formerEstateClaimsPlan x) (formerEstateClaimsCode x).words ∧
    consequence ⟨formerEstateClaimsCode x,some true,.formerEstateClaims x⟩ = .effect (.formerEstateClaims (decidePlan (formerEstateClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelRefundUsesCode : FuelRefundUsesQuestion → Code
  | .fuelRefund8101 .. => .fuelRefund8101
  | .fuelRefund8102 .. => .fuelRefund8102
  | .fuelRefund8109 .. => .fuelRefund8109
  | .fuelRefund60501 .. => .fuelRefund60501
  | .fuelRefund60502 .. => .fuelRefund60502
  | .fuelRefund60503 .. => .fuelRefund60503
  | .fuelRefund60512 .. => .fuelRefund60512

theorem fuelRefundUses_every_paragraph (x : FuelRefundUsesQuestion) :
    coveredRows (fuelRefundUsesPlan x) (fuelRefundUsesCode x).words ∧
    consequence ⟨fuelRefundUsesCode x,some true,.fuelRefundUses x⟩ = .effect (.fuelRefundUses (decidePlan (fuelRefundUsesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelTransferAccountsCode : FuelTransferAccountsQuestion → Code
  | .fuelReceipts8351 .. => .fuelReceipts8351
  | .fuelReceipts60652 .. => .fuelReceipts60652
  | .fuelReceipts8352_1 .. => .fuelReceipts8352_1
  | .fuelReceipts8352_3 .. => .fuelReceipts8352_3
  | .fuelReceipts8352_4 .. => .fuelReceipts8352_4
  | .fuelReceipts8352_5 .. => .fuelReceipts8352_5
  | .fuelReceipts8352_6 .. => .fuelReceipts8352_6
  | .fuelReceipts8352_8 .. => .fuelReceipts8352_8

theorem fuelTransferAccounts_every_paragraph (x : FuelTransferAccountsQuestion) :
    coveredRows (fuelTransferAccountsPlan x) (fuelTransferAccountsCode x).words ∧
    consequence ⟨fuelTransferAccountsCode x,some true,.fuelTransferAccounts x⟩ = .effect (.fuelTransferAccounts (decidePlan (fuelTransferAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def regionalTransitBallotCode : RegionalTransitBallotQuestion → Code
  | .transportVote8501 .. => .transportVote8501
  | .transportVote8503 .. => .transportVote8503
  | .transportVote8504 .. => .transportVote8504
  | .transportVote8513 .. => .transportVote8513
  | .transportVote8514 .. => .transportVote8514
  | .transportVote8516 .. => .transportVote8516
  | .transportVote8520 .. => .transportVote8520
  | .transportVote8524 .. => .transportVote8524
  | .transportVote8525 .. => .transportVote8525
  | .transportVote9501 .. => .transportVote9501
  | .transportVote9502 .. => .transportVote9502
  | .transportVote9503 .. => .transportVote9503

theorem regionalTransitBallot_every_paragraph (x : RegionalTransitBallotQuestion) :
    coveredRows (regionalTransitBallotPlan x) (regionalTransitBallotCode x).words ∧
    consequence ⟨regionalTransitBallotCode x,some true,.regionalTransitBallot x⟩ = .effect (.regionalTransitBallot (decidePlan (regionalTransitBallotPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .carrierPremium12002 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12002 (carrierBooks 2000000))
  | .carrierPremium12003 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12003 (carrierBooks 2000000))
  | .carrierPremium12009 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12009 (carrierBooks 2000000))
  | .carrierPremium12073 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12073 (carrierBooks 2000000))
  | .carrierPremium12074 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12074 (carrierBooks 2000000))
  | .carrierPremium12104 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12104 (carrierBooks 2000000))
  | .carrierPremium12201 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12201 (carrierBooks 2000000))
  | .carrierPremium12202 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12202 (carrierBooks 2000000))
  | .carrierPremium12204 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12204 (carrierBooks 2000000))
  | .carrierPremium12208 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12208 (carrierBooks 2000000))
  | .carrierPremium12209 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12209 (carrierBooks 2000000))
  | .carrierPremium12210 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12210 (carrierBooks 2000000))
  | .carrierPremium12231 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12231 (carrierBooks 2000000))
  | .carrierPremium12251 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12251 (carrierBooks 2000000))
  | .carrierPremium12253 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12253 (carrierBooks 2000000))
  | .carrierPremium12254 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12254 (carrierBooks 2000000))
  | .carrierPremium12257 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12257 (carrierBooks 2000000))
  | .carrierPremium12258 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12258 (carrierBooks 2000000))
  | .carrierPremium12260 => interpretationOf library insurancePremiumBillCode insurancePremiumBillPlan
      .insurancePremiumBill .insurancePremiumBill insurancePremiumBill_every_paragraph (.carrierPremium12260 (carrierBooks 2000000))
  | .carrierReturn12301 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12301 (insurerDecisions 30))
  | .carrierReturn12302 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12302 (insurerDecisions 30))
  | .carrierReturn12303 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12303 (insurerDecisions 30))
  | .carrierReturn12304 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12304 (insurerDecisions 30))
  | .carrierReturn12305 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12305 (insurerDecisions 30))
  | .carrierReturn12307 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12307 (insurerDecisions 30))
  | .carrierReturn12412 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12412 (insurerDecisions 30))
  | .carrierReturn12413 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12413 (insurerDecisions 30))
  | .carrierReturn12421 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12421 (insurerDecisions 30))
  | .carrierReturn12422 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12422 (insurerDecisions 30))
  | .carrierReturn12423 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12423 (insurerDecisions 30))
  | .carrierReturn12427 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12427 (insurerDecisions 30))
  | .carrierReturn12428 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12428 (insurerDecisions 30))
  | .carrierReturn12429 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12429 (insurerDecisions 30))
  | .carrierReturn12431 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12431 (insurerDecisions 30))
  | .carrierReturn12433 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12433 (insurerDecisions 30))
  | .carrierReturn12434 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12434 (insurerDecisions 30))
  | .carrierReturn12491 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12491 (insurerDecisions 30))
  | .carrierReturn12493 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12493 (insurerDecisions 30))
  | .carrierReturn12494 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12494 (insurerDecisions 30))
  | .carrierReturn12601 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12601 (insurerDecisions 30))
  | .carrierReturn12602 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12602 (insurerDecisions 30))
  | .carrierReturn12631 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12631 (insurerDecisions 30))
  | .carrierReturn12632 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12632 (insurerDecisions 30))
  | .carrierReturn12636 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12636 (insurerDecisions 30))
  | .carrierReturn12679 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12679 (insurerDecisions 30))
  | .carrierReturn12681 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12681 (insurerDecisions 30))
  | .carrierReturn12801 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12801 (insurerDecisions 30))
  | .carrierReturn12951 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12951 (insurerDecisions 30))
  | .carrierReturn12977 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12977 (insurerDecisions 30))
  | .carrierReturn12983 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12983 (insurerDecisions 30))
  | .carrierReturn12984 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12984 (insurerDecisions 30))
  | .carrierReturn13203 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn13203 (insurerDecisions 30))
  | .carrierReturn13210 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn13210 (insurerDecisions 30))
  | .carrierReturn13220 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn13220 (insurerDecisions 30))
  | .carrierReturn13222 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn13222 (insurerDecisions 30))
  | .carrierReturn12631_5 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12631_5 (insurerDecisions 30))
  | .carrierReturn12636_5 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12636_5 (insurerDecisions 30))
  | .carrierReturn12983_1 => interpretationOf library insuranceProceedingCode insuranceProceedingPlan
      .insuranceProceeding .insuranceProceeding insuranceProceeding_every_paragraph (.carrierReturn12983_1 (insurerDecisions 30))
  | .estateHistory13402 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13402 (estateAccount 2004))
  | .estateHistory13501 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13501 (estateAccount 2004))
  | .estateHistory13516 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13516 (estateAccount 2004))
  | .estateHistory13550 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13550 (estateAccount 2004))
  | .estateHistory13563 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13563 (estateAccount 2004))
  | .estateHistory13610 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13610 (estateAccount 2004))
  | .estateHistory13830 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory13830 (estateAccount 2004))
  | .estateHistory14151 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory14151 (estateAccount 2004))
  | .estateHistory14202 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory14202 (estateAccount 2004))
  | .estateHistory14203 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory14203 (estateAccount 2004))
  | .estateHistory14251 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory14251 (estateAccount 2004))
  | .estateHistory14302 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory14302 (estateAccount 2004))
  | .estateHistory16710 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory16710 (estateAccount 2004))
  | .estateHistory16720 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory16720 (estateAccount 2004))
  | .estateHistory16721 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory16721 (estateAccount 2004))
  | .estateHistory16730 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory16730 (estateAccount 2004))
  | .estateHistory16910 => interpretationOf library formerEstateClaimsCode formerEstateClaimsPlan
      .formerEstateClaims .formerEstateClaims formerEstateClaims_every_paragraph (.estateHistory16910 (estateAccount 2004))
  | .fuelRefund8101 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund8101 (constructionAndExport 750001))
  | .fuelRefund8102 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund8102 (constructionAndExport 750001))
  | .fuelRefund8109 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund8109 (constructionAndExport 750001))
  | .fuelRefund60501 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund60501 (constructionAndExport 750001))
  | .fuelRefund60502 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund60502 (constructionAndExport 750001))
  | .fuelRefund60503 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund60503 (constructionAndExport 750001))
  | .fuelRefund60512 => interpretationOf library fuelRefundUsesCode fuelRefundUsesPlan
      .fuelRefundUses .fuelRefundUses fuelRefundUses_every_paragraph (.fuelRefund60512 (constructionAndExport 750001))
  | .fuelReceipts8351 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8351 (fundMonthly 1000000))
  | .fuelReceipts60652 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts60652 (fundMonthly 1000000))
  | .fuelReceipts8352_1 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8352_1 (fundMonthly 1000000))
  | .fuelReceipts8352_3 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8352_3 (fundMonthly 1000000))
  | .fuelReceipts8352_4 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8352_4 (fundMonthly 1000000))
  | .fuelReceipts8352_5 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8352_5 (fundMonthly 1000000))
  | .fuelReceipts8352_6 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8352_6 (fundMonthly 1000000))
  | .fuelReceipts8352_8 => interpretationOf library fuelTransferAccountsCode fuelTransferAccountsPlan
      .fuelTransferAccounts .fuelTransferAccounts fuelTransferAccounts_every_paragraph (.fuelReceipts8352_8 (fundMonthly 1000000))
  | .transportVote8501 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8501 (transitPledge 300))
  | .transportVote8503 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8503 (transitPledge 300))
  | .transportVote8504 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8504 (transitPledge 300))
  | .transportVote8513 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8513 (transitPledge 300))
  | .transportVote8514 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8514 (transitPledge 300))
  | .transportVote8516 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8516 (transitPledge 300))
  | .transportVote8520 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8520 (transitPledge 300))
  | .transportVote8524 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8524 (transitPledge 300))
  | .transportVote8525 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote8525 (transitPledge 300))
  | .transportVote9501 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote9501 (transitPledge 300))
  | .transportVote9502 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote9502 (transitPledge 300))
  | .transportVote9503 => interpretationOf library regionalTransitBallotCode regionalTransitBallotPlan
      .regionalTransitBallot .regionalTransitBallot regionalTransitBallot_every_paragraph (.transportVote9503 (transitPledge 300))

def catalog : List Code := [
  .carrierPremium12002, .carrierPremium12003, .carrierPremium12009, .carrierPremium12073, .carrierPremium12074,
  .carrierPremium12104, .carrierPremium12201, .carrierPremium12202, .carrierPremium12204, .carrierPremium12208,
  .carrierPremium12209, .carrierPremium12210, .carrierPremium12231, .carrierPremium12251, .carrierPremium12253,
  .carrierPremium12254, .carrierPremium12257, .carrierPremium12258, .carrierPremium12260, .carrierReturn12301,
  .carrierReturn12302, .carrierReturn12303, .carrierReturn12304, .carrierReturn12305, .carrierReturn12307,
  .carrierReturn12412, .carrierReturn12413, .carrierReturn12421, .carrierReturn12422, .carrierReturn12423,
  .carrierReturn12427, .carrierReturn12428, .carrierReturn12429, .carrierReturn12431, .carrierReturn12433,
  .carrierReturn12434, .carrierReturn12491, .carrierReturn12493, .carrierReturn12494, .carrierReturn12601,
  .carrierReturn12602, .carrierReturn12631, .carrierReturn12632, .carrierReturn12636, .carrierReturn12679,
  .carrierReturn12681, .carrierReturn12801, .carrierReturn12951, .carrierReturn12977, .carrierReturn12983,
  .carrierReturn12984, .carrierReturn13203, .carrierReturn13210, .carrierReturn13220, .carrierReturn13222,
  .carrierReturn12631_5, .carrierReturn12636_5, .carrierReturn12983_1, .estateHistory13402, .estateHistory13501,
  .estateHistory13516, .estateHistory13550, .estateHistory13563, .estateHistory13610, .estateHistory13830,
  .estateHistory14151, .estateHistory14202, .estateHistory14203, .estateHistory14251, .estateHistory14302,
  .estateHistory16710, .estateHistory16720, .estateHistory16721, .estateHistory16730, .estateHistory16910,
  .fuelRefund8101, .fuelRefund8102, .fuelRefund8109, .fuelRefund60501, .fuelRefund60502,
  .fuelRefund60503, .fuelRefund60512, .fuelReceipts8351, .fuelReceipts60652, .fuelReceipts8352_1,
  .fuelReceipts8352_3, .fuelReceipts8352_4, .fuelReceipts8352_5, .fuelReceipts8352_6, .fuelReceipts8352_8,
  .transportVote8501, .transportVote8503, .transportVote8504, .transportVote8513, .transportVote8514,
  .transportVote8516, .transportVote8520, .transportVote8524, .transportVote8525, .transportVote9501,
  .transportVote9502, .transportVote9503]
end TaxLaw.BusinessCreditsInsurancePremiumBillLaw
