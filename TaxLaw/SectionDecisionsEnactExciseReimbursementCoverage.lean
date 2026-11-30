import TaxLaw.SectionDecisionsEnactExciseReimbursementRules
namespace TaxLaw.SectionDecisionsEnactExciseReimbursementLaw
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactExciseReimbursementCode : EnactExciseReimbursementInput → Code
  | .readCA_11576 .. => .readCA_11576
  | .readCA_30364 .. => .readCA_30364
  | .readCA_30404 .. => .readCA_30404
  | .readCA_30405 .. => .readCA_30405
  | .readCA_30406 .. => .readCA_30406
  | .readCA_32403 .. => .readCA_32403
  | .readCA_50141 .. => .readCA_50141
  | .readCA_50146 .. => .readCA_50146
  | .readCA_50147 .. => .readCA_50147
  | .readCA_50148 .. => .readCA_50148
  | .readCA_60506 .. => .readCA_60506
  | .readCA_60545 .. => .readCA_60545
  | .readCA_8149_5 .. => .readCA_8149_5
  | .readCA_8149 .. => .readCA_8149

theorem enactExciseReimbursement_every_paragraph (x : EnactExciseReimbursementInput) :
    coveredRows (enactExciseReimbursementPlan x) (enactExciseReimbursementCode x).words ∧
    consequence ⟨enactExciseReimbursementCode x,some true,.enactExciseReimbursement x⟩ = .effect (.enactExciseReimbursement (decidePlan (enactExciseReimbursementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactExciseSecurityCode : EnactExciseSecurityInput → Code
  | .readCA_11521 .. => .readCA_11521
  | .readCA_38515 .. => .readCA_38515
  | .readCA_38561 .. => .readCA_38561
  | .readCA_38571 .. => .readCA_38571
  | .readCA_40145 .. => .readCA_40145
  | .readCA_41119 .. => .readCA_41119
  | .readCA_46451 .. => .readCA_46451
  | .readCA_60471 .. => .readCA_60471
  | .readCA_7959 .. => .readCA_7959
  | .readCA_9021 .. => .readCA_9021

theorem enactExciseSecurity_every_paragraph (x : EnactExciseSecurityInput) :
    coveredRows (enactExciseSecurityPlan x) (enactExciseSecurityCode x).words ∧
    consequence ⟨enactExciseSecurityCode x,some true,.enactExciseSecurity x⟩ = .effect (.enactExciseSecurity (decidePlan (enactExciseSecurityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactExpenseCode : EnactExpenseInput → Code
  | .readCA_17202 .. => .readCA_17202
  | .readCA_17204_2 .. => .readCA_17204_2
  | .readCA_17222 .. => .readCA_17222
  | .readCA_17228 .. => .readCA_17228
  | .readCA_17240 .. => .readCA_17240
  | .readCA_17286 .. => .readCA_17286
  | .readCA_17287 .. => .readCA_17287
  | .readCA_24341 .. => .readCA_24341
  | .readCA_24343_8 .. => .readCA_24343_8
  | .readCA_24345_5 .. => .readCA_24345_5
  | .readCA_24345_6 .. => .readCA_24345_6
  | .readCA_24345_7 .. => .readCA_24345_7
  | .readCA_24370 .. => .readCA_24370
  | .readCA_24421 .. => .readCA_24421
  | .readCA_24441 .. => .readCA_24441
  | .readUS_226 .. => .readUS_226
  | .readUS_280E .. => .readUS_280E

theorem enactExpense_every_paragraph (x : EnactExpenseInput) :
    coveredRows (enactExpensePlan x) (enactExpenseCode x).words ∧
    consequence ⟨enactExpenseCode x,some true,.enactExpense x⟩ = .effect (.enactExpense (decidePlan (enactExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactFirmPartnerCode : EnactFirmPartnerInput → Code
  | .readCA_17858 .. => .readCA_17858
  | .readUS_701 .. => .readUS_701
  | .readUS_754 .. => .readUS_754

theorem enactFirmPartner_every_paragraph (x : EnactFirmPartnerInput) :
    coveredRows (enactFirmPartnerPlan x) (enactFirmPartnerCode x).words ∧
    consequence ⟨enactFirmPartnerCode x,some true,.enactFirmPartner x⟩ = .effect (.enactFirmPartner (decidePlan (enactFirmPartnerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactFringeCode : EnactFringeInput → Code
  | .readCA_17149_1 .. => .readCA_17149_1

theorem enactFringe_every_paragraph (x : EnactFringeInput) :
    coveredRows (enactFringePlan x) (enactFringeCode x).words ∧
    consequence ⟨enactFringeCode x,some true,.enactFringe x⟩ = .effect (.enactFringe (decidePlan (enactFringePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactFuelSaleCode : EnactFuelSaleInput → Code
  | .readCA_60001 .. => .readCA_60001
  | .readCA_60013 .. => .readCA_60013
  | .readCA_60014 .. => .readCA_60014
  | .readCA_60015 .. => .readCA_60015
  | .readCA_60017 .. => .readCA_60017
  | .readCA_60024 .. => .readCA_60024
  | .readCA_60029 .. => .readCA_60029
  | .readCA_60030 .. => .readCA_60030
  | .readCA_60035 .. => .readCA_60035
  | .readCA_60038 .. => .readCA_60038
  | .readCA_60040 .. => .readCA_60040
  | .readCA_60047 .. => .readCA_60047
  | .readCA_60053 .. => .readCA_60053
  | .readCA_60054 .. => .readCA_60054
  | .readCA_60055 .. => .readCA_60055
  | .readCA_60056 .. => .readCA_60056
  | .readCA_60057 .. => .readCA_60057
  | .readCA_60061 .. => .readCA_60061
  | .readCA_60106_2 .. => .readCA_60106_2
  | .readCA_60111 .. => .readCA_60111
  | .readCA_60128 .. => .readCA_60128
  | .readCA_60131 .. => .readCA_60131
  | .readCA_60141 .. => .readCA_60141
  | .readCA_60142 .. => .readCA_60142
  | .readCA_60172 .. => .readCA_60172
  | .readCA_60607 .. => .readCA_60607
  | .readCA_60609 .. => .readCA_60609
  | .readCA_60707 .. => .readCA_60707

theorem enactFuelSale_every_paragraph (x : EnactFuelSaleInput) :
    coveredRows (enactFuelSalePlan x) (enactFuelSaleCode x).words ∧
    consequence ⟨enactFuelSaleCode x,some true,.enactFuelSale x⟩ = .effect (.enactFuelSale (decidePlan (enactFuelSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactFuelSaleFromCA_7301Code : EnactFuelSaleFromCA_7301Input → Code
  | .readCA_7301 .. => .readCA_7301
  | .readCA_7309 .. => .readCA_7309
  | .readCA_7310 .. => .readCA_7310
  | .readCA_7311 .. => .readCA_7311
  | .readCA_7321 .. => .readCA_7321
  | .readCA_7324 .. => .readCA_7324
  | .readCA_7330 .. => .readCA_7330
  | .readCA_7341 .. => .readCA_7341
  | .readCA_7365 .. => .readCA_7365
  | .readCA_7366 .. => .readCA_7366
  | .readCA_7367 .. => .readCA_7367
  | .readCA_7368 .. => .readCA_7368
  | .readCA_7369 .. => .readCA_7369
  | .readCA_7392 .. => .readCA_7392
  | .readCA_7393 .. => .readCA_7393
  | .readCA_7394 .. => .readCA_7394
  | .readCA_7397 .. => .readCA_7397
  | .readCA_7404 .. => .readCA_7404
  | .readCA_7451 .. => .readCA_7451
  | .readCA_7452 .. => .readCA_7452
  | .readCA_7492 .. => .readCA_7492
  | .readCA_8254 .. => .readCA_8254
  | .readCA_8507 .. => .readCA_8507
  | .readCA_8521 .. => .readCA_8521
  | .readCA_8601 .. => .readCA_8601
  | .readCA_8702 .. => .readCA_8702
  | .readCA_8712 .. => .readCA_8712
  | .readCA_8733 .. => .readCA_8733

theorem enactFuelSaleFromCA_7301_every_paragraph (x : EnactFuelSaleFromCA_7301Input) :
    coveredRows (enactFuelSaleFromCA_7301Plan x) (enactFuelSaleFromCA_7301Code x).words ∧
    consequence ⟨enactFuelSaleFromCA_7301Code x,some true,.enactFuelSaleFromCA_7301 x⟩ = .effect (.enactFuelSaleFromCA_7301 (decidePlan (enactFuelSaleFromCA_7301Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactFuelSaleFromCA_9258Code : EnactFuelSaleFromCA_9258Input → Code
  | .readCA_9258 .. => .readCA_9258
  | .readCA_9354_5 .. => .readCA_9354_5
  | .readCA_9504 .. => .readCA_9504
  | .readCA_9507 .. => .readCA_9507

theorem enactFuelSaleFromCA_9258_every_paragraph (x : EnactFuelSaleFromCA_9258Input) :
    coveredRows (enactFuelSaleFromCA_9258Plan x) (enactFuelSaleFromCA_9258Code x).words ∧
    consequence ⟨enactFuelSaleFromCA_9258Code x,some true,.enactFuelSaleFromCA_9258 x⟩ = .effect (.enactFuelSaleFromCA_9258 (decidePlan (enactFuelSaleFromCA_9258Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactGSTCode : EnactGSTInput → Code
  | .readUS_2515 .. => .readUS_2515

theorem enactGST_every_paragraph (x : EnactGSTInput) :
    coveredRows (enactGSTPlan x) (enactGSTCode x).words ∧
    consequence ⟨enactGSTCode x,some true,.enactGST x⟩ = .effect (.enactGST (decidePlan (enactGSTPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactHealthPayCode : EnactHealthPayInput → Code
  | .readUS_139A .. => .readUS_139A
  | .readUS_139H .. => .readUS_139H
  | .readUS_139I .. => .readUS_139I

theorem enactHealthPay_every_paragraph (x : EnactHealthPayInput) :
    coveredRows (enactHealthPayPlan x) (enactHealthPayCode x).words ∧
    consequence ⟨enactHealthPayCode x,some true,.enactHealthPay x⟩ = .effect (.enactHealthPay (decidePlan (enactHealthPayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_11576 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_11576 (⟨125, 125, (.some 125), (.some 125), 125⟩))
  | .readCA_30364 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_30364 (true))
  | .readCA_30404 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_30404 (⟨⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩, none, true, true, 0, 0, 0⟩))
  | .readCA_30405 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_30405 (true))
  | .readCA_30406 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_30406 (⟨true, 0, 0, 0⟩))
  | .readCA_32403 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_32403 (true))
  | .readCA_50141 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_50141 (true))
  | .readCA_50146 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_50146 (⟨⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩, none, true, true, 0, 0, 0⟩))
  | .readCA_50147 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_50147 (true))
  | .readCA_50148 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_50148 (⟨true, 0, 0, 0⟩))
  | .readCA_60506 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph ((let (x1,x2,x3) : Bool × Bool × TaxLaw.Date := (true, (true, ⟨2025, 5, 15⟩)); .readCA_60506 x1 x2 x3))
  | .readCA_60545 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_60545 (true))
  | .readCA_8149_5 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_8149_5 (true))
  | .readCA_8149 => interpretationOf library enactExciseReimbursementCode enactExciseReimbursementPlan
      .enactExciseReimbursement .enactExciseReimbursement enactExciseReimbursement_every_paragraph (.readCA_8149 (⟨⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩, none, true, true, 0, 0, 0⟩))
  | .readCA_11521 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Merchants.Succession := (true, ⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩); .readCA_11521 x1 x2))
  | .readCA_38515 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_38515 ((true, (true, true))))
  | .readCA_38561 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_38561 ((true, ⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩)))
  | .readCA_38571 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_38571 ((.cons 125 [])))
  | .readCA_40145 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_40145 (true))
  | .readCA_41119 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_41119 ((true, (true, true))))
  | .readCA_46451 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph ((let (x1,x2) : Bool × TaxLaw.Merchants.Succession := (true, ⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩); .readCA_46451 x1 x2))
  | .readCA_60471 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_60471 ((true, ⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩)))
  | .readCA_7959 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph ((let (x1,x2,x3,x4) : Bool × Bool × TaxLaw.ExciseSecurity.Amounts × Nat := (true, (true, (⟨125, 125, 125⟩, 125))); .readCA_7959 x1 x2 x3 x4))
  | .readCA_9021 => interpretationOf library enactExciseSecurityCode enactExciseSecurityPlan
      .enactExciseSecurity .enactExciseSecurity enactExciseSecurity_every_paragraph (.readCA_9021 ((true, ⟨true, 125, 125, ⟨2025, 5, 15⟩, none, none, none, none, none, ⟨2025, 5, 15⟩, false⟩)))
  | .readCA_17202 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17202 ((.parkingCashOut65088, 125)))
  | .readCA_17204_2 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17204_2 (⟨125, 125, 125⟩))
  | .readCA_17222 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17222 ((.wagesWithheld18662Or13020, (125, 125))))
  | .readCA_17228 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17228 ((.sportsLeagueOwnerFineImposedByOwnLeague, (2025, 2025))))
  | .readCA_17240 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17240 ((.feePPACA9008, (125, 125))))
  | .readCA_17286 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17286 ((true, 125)))
  | .readCA_17287 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_17287 (⟨true, 2024, true, true, true, true⟩))
  | .readCA_24341 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24341 ((125, (125, 125))))
  | .readCA_24343_8 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24343_8 ((.sportsLeagueOwnerFineImposedByOwnLeague, (2025, 2025))))
  | .readCA_24345_5 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24345_5 ((.feePPACA9008, (125, 125))))
  | .readCA_24345_6 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24345_6 ((.repurchase4501, (125, 125))))
  | .readCA_24345_7 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24345_7 ((.drug5000D, (125, 125))))
  | .readCA_24370 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24370 ((125, (125, 125))))
  | .readCA_24421 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24421 ((125, 125)))
  | .readCA_24441 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readCA_24441 ((.abandonment51061, 125)))
  | .readUS_226 => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readUS_226 (⟨true, 162, true, .estate, 162, 162, 162⟩))
  | .readUS_280E => interpretationOf library enactExpenseCode enactExpensePlan
      .enactExpense .enactExpense enactExpense_every_paragraph (.readUS_280E (⟨2025, true, true, true, 125, 125⟩))
  | .readCA_17858 => interpretationOf library enactFirmPartnerCode enactFirmPartnerPlan
      .enactFirmPartner .enactFirmPartner enactFirmPartner_every_paragraph (.readCA_17858 ((⟨500, none, true⟩, 125)))
  | .readUS_701 => interpretationOf library enactFirmPartnerCode enactFirmPartnerPlan
      .enactFirmPartner .enactFirmPartner enactFirmPartner_every_paragraph (.readUS_701 (((.cons ⟨500, none, true⟩ []), (.cons (.shortGain, 125) []))))
  | .readUS_754 => interpretationOf library enactFirmPartnerCode enactFirmPartnerPlan
      .enactFirmPartner .enactFirmPartner enactFirmPartner_every_paragraph (.readUS_754 ((true, (true, true))))
  | .readCA_17149_1 => interpretationOf library enactFringeCode enactFringePlan
      .enactFringe .enactFringe enactFringe_every_paragraph (.readCA_17149_1 ((0, 0)))
  | .readCA_60001 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60001 (true))
  | .readCA_60013 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60013 ((.noRecord "sample")))
  | .readCA_60014 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60014 (true))
  | .readCA_60015 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60015 ((⟨true, true, true, true, true, true⟩, true)))
  | .readCA_60017 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60017 ((true, true)))
  | .readCA_60024 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60024 (true))
  | .readCA_60029 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60029 (.refinery))
  | .readCA_60030 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60030 (.refinery))
  | .readCA_60035 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60035 ((true, (.refinery, true))))
  | .readCA_60038 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60038 (true))
  | .readCA_60040 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2,x3) : Bool × TaxLaw.FuelSale.BusUse × Bool := (true, ((.publicTransit true true), true)); .readCA_60040 x1 x2 x3))
  | .readCA_60047 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60047 ((true, (.refinery, (.refinery, true)))))
  | .readCA_60053 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60053 ((125, (.terminal true true))))
  | .readCA_60054 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60054 ((125, (.terminal true true))))
  | .readCA_60055 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60055 ((125, (.terminal true true))))
  | .readCA_60056 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2) : Bool × TaxLaw.FuelSale.Backup := (true, ⟨true, true, true, true, true, true⟩); .readCA_60056 x1 x2))
  | .readCA_60057 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2) : Bool × TaxLaw.FuelSale.Backup := (true, ⟨true, true, true, true, true, true⟩); .readCA_60057 x1 x2))
  | .readCA_60061 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60061 ((125, (.terminal true true))))
  | .readCA_60106_2 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60106_2 ((true, (true, (125, (125, 125))))))
  | .readCA_60111 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2,x3) : Bool × Bool × TaxLaw.FuelSale.Rig := (true, (true, ⟨true, 125, true, 125, 125, true, true⟩)); .readCA_60111 x1 x2 x3))
  | .readCA_60128 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60128 (true))
  | .readCA_60131 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60131 ((⟨true, true, true, true, true, true⟩, (true, true))))
  | .readCA_60141 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2,x3,x4,x5) : Bool × Bool × TaxLaw.FuelSale.BusUse × Bool × Bool := (true, (true, ((.publicTransit true true), (true, true)))); .readCA_60141 x1 x2 x3 x4 x5))
  | .readCA_60142 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60142 (true))
  | .readCA_60172 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60172 (⟨true, true, true, true, true, 92⟩))
  | .readCA_60607 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph (.readCA_60607 ((true, true)))
  | .readCA_60609 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2) : Bool × TaxLaw.FuelSale.Access := (true, (.enforcementOfficialRequest true true)); .readCA_60609 x1 x2))
  | .readCA_60707 => interpretationOf library enactFuelSaleCode enactFuelSalePlan
      .enactFuelSale .enactFuelSale enactFuelSale_every_paragraph ((let (x1,x2) : Bool × Nat := (true, 125); .readCA_60707 x1 x2))
  | .readCA_7301 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7301 (true))
  | .readCA_7309 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7309 (.refinery))
  | .readCA_7310 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7310 (.refinery))
  | .readCA_7311 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7311 ((.noRecord "sample")))
  | .readCA_7321 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_7321 x1 x2))
  | .readCA_7324 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : TaxLaw.FuelSale.Roles × Bool := (⟨true, true, true, true, true, true⟩, true); .readCA_7324 x1 x2))
  | .readCA_7330 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2,x3,x4) : Bool × TaxLaw.FuelSale.Station × TaxLaw.FuelSale.Station × Bool := (true, (.refinery, (.refinery, true))); .readCA_7330 x1 x2 x3 x4))
  | .readCA_7341 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2,x3) : Bool × TaxLaw.FuelSale.Station × Bool := (true, (.refinery, true)); .readCA_7341 x1 x2 x3))
  | .readCA_7365 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Nat × TaxLaw.FuelSale.Movement := (125, (.terminal true true)); .readCA_7365 x1 x2))
  | .readCA_7366 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Nat × TaxLaw.FuelSale.Movement := (125, (.terminal true true)); .readCA_7366 x1 x2))
  | .readCA_7367 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Bool × TaxLaw.FuelSale.Backup := (true, ⟨true, true, true, true, true, true⟩); .readCA_7367 x1 x2))
  | .readCA_7368 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Nat × TaxLaw.FuelSale.Movement := (125, (.terminal true true)); .readCA_7368 x1 x2))
  | .readCA_7369 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Nat × TaxLaw.FuelSale.Movement := (125, (.terminal true true)); .readCA_7369 x1 x2))
  | .readCA_7392 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2,x3) : TaxLaw.FuelSale.JetUser × Bool × Nat := (⟨true, true, true, true⟩, (true, 125)); .readCA_7392 x1 x2 x3))
  | .readCA_7393 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7393 ((⟨2025, 5, 15⟩, (none, (125, 125)))))
  | .readCA_7394 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2,x3,x4) : TaxLaw.FuelSale.JetUser × Bool × Nat × TaxLaw.Date := (⟨true, true, true, true⟩, (true, (125, ⟨2025, 5, 15⟩))); .readCA_7394 x1 x2 x3 x4))
  | .readCA_7397 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7397 (true))
  | .readCA_7404 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7404 ((true, (true, (125, (125, 125))))))
  | .readCA_7451 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2,x3) : TaxLaw.FuelSale.Roles × Bool × Bool := (⟨true, true, true, true, true, true⟩, (true, true)); .readCA_7451 x1 x2 x3))
  | .readCA_7452 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7452 (true))
  | .readCA_7492 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_7492 (⟨true, true, true, true, true, 92⟩))
  | .readCA_8254 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_8254 x1 x2))
  | .readCA_8507 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_8507 (true))
  | .readCA_8521 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2,x3) : Bool × Bool × Bool := (true, (true, true)); .readCA_8521 x1 x2 x3))
  | .readCA_8601 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_8601 (true))
  | .readCA_8702 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_8702 (true))
  | .readCA_8712 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph (.readCA_8712 (true))
  | .readCA_8733 => interpretationOf library enactFuelSaleFromCA_7301Code enactFuelSaleFromCA_7301Plan
      .enactFuelSaleFromCA_7301 .enactFuelSaleFromCA_7301 enactFuelSaleFromCA_7301_every_paragraph ((let (x1,x2) : TaxLaw.FuelSale.Collection × Nat := (⟨true, true, true, true, true⟩, 125); .readCA_8733 x1 x2))
  | .readCA_9258 => interpretationOf library enactFuelSaleFromCA_9258Code enactFuelSaleFromCA_9258Plan
      .enactFuelSaleFromCA_9258 .enactFuelSaleFromCA_9258 enactFuelSaleFromCA_9258_every_paragraph ((let (x1,x2,x3) : TaxLaw.Date × Bool × TaxLaw.FuelSale.Power := (⟨2025, 5, 15⟩, (true, .lpg)); .readCA_9258 x1 x2 x3))
  | .readCA_9354_5 => interpretationOf library enactFuelSaleFromCA_9258Code enactFuelSaleFromCA_9258Plan
      .enactFuelSaleFromCA_9258 .enactFuelSaleFromCA_9258 enactFuelSaleFromCA_9258_every_paragraph ((let (x1,x2,x3,x4) : Bool × Bool × Bool × Nat := (true, (true, (true, 125))); .readCA_9354_5 x1 x2 x3 x4))
  | .readCA_9504 => interpretationOf library enactFuelSaleFromCA_9258Code enactFuelSaleFromCA_9258Plan
      .enactFuelSaleFromCA_9258 .enactFuelSaleFromCA_9258 enactFuelSaleFromCA_9258_every_paragraph (.readCA_9504 (true))
  | .readCA_9507 => interpretationOf library enactFuelSaleFromCA_9258Code enactFuelSaleFromCA_9258Plan
      .enactFuelSaleFromCA_9258 .enactFuelSaleFromCA_9258 enactFuelSaleFromCA_9258_every_paragraph (.readCA_9507 (true))
  | .readUS_2515 => interpretationOf library enactGSTCode enactGSTPlan
      .enactGST .enactGST enactGST_every_paragraph (.readUS_2515 ((125, ((.some .directOther), 125))))
  | .readUS_139A => interpretationOf library enactHealthPayCode enactHealthPayPlan
      .enactHealthPay .enactHealthPay enactHealthPay_every_paragraph (.readUS_139A ((.specialSocialSecurity1860D22, 125)))
  | .readUS_139H => interpretationOf library enactHealthPayCode enactHealthPayPlan
      .enactHealthPay .enactHealthPay enactHealthPay_every_paragraph (.readUS_139H ((.federalInterestOnIRS5317c2RecoveryDueTo5324, 125)))
  | .readUS_139I => interpretationOf library enactHealthPayCode enactHealthPayPlan
      .enactHealthPay .enactHealthPay enactHealthPay_every_paragraph (.readUS_139I ((.premiumARPA9501a1EligibleUnderA3, 125)))

def catalog : List Code := [
  .readCA_11576, .readCA_30364, .readCA_30404, .readCA_30405, .readCA_30406,
  .readCA_32403, .readCA_50141, .readCA_50146, .readCA_50147, .readCA_50148,
  .readCA_60506, .readCA_60545, .readCA_8149_5, .readCA_8149, .readCA_11521,
  .readCA_38515, .readCA_38561, .readCA_38571, .readCA_40145, .readCA_41119,
  .readCA_46451, .readCA_60471, .readCA_7959, .readCA_9021, .readCA_17202,
  .readCA_17204_2, .readCA_17222, .readCA_17228, .readCA_17240, .readCA_17286,
  .readCA_17287, .readCA_24341, .readCA_24343_8, .readCA_24345_5, .readCA_24345_6,
  .readCA_24345_7, .readCA_24370, .readCA_24421, .readCA_24441, .readUS_226,
  .readUS_280E, .readCA_17858, .readUS_701, .readUS_754, .readCA_17149_1,
  .readCA_60001, .readCA_60013, .readCA_60014, .readCA_60015, .readCA_60017,
  .readCA_60024, .readCA_60029, .readCA_60030, .readCA_60035, .readCA_60038,
  .readCA_60040, .readCA_60047, .readCA_60053, .readCA_60054, .readCA_60055,
  .readCA_60056, .readCA_60057, .readCA_60061, .readCA_60106_2, .readCA_60111,
  .readCA_60128, .readCA_60131, .readCA_60141, .readCA_60142, .readCA_60172,
  .readCA_60607, .readCA_60609, .readCA_60707, .readCA_7301, .readCA_7309,
  .readCA_7310, .readCA_7311, .readCA_7321, .readCA_7324, .readCA_7330,
  .readCA_7341, .readCA_7365, .readCA_7366, .readCA_7367, .readCA_7368,
  .readCA_7369, .readCA_7392, .readCA_7393, .readCA_7394, .readCA_7397,
  .readCA_7404, .readCA_7451, .readCA_7452, .readCA_7492, .readCA_8254,
  .readCA_8507, .readCA_8521, .readCA_8601, .readCA_8702, .readCA_8712,
  .readCA_8733, .readCA_9258, .readCA_9354_5, .readCA_9504, .readCA_9507,
  .readUS_2515, .readUS_139A, .readUS_139H, .readUS_139I]
end TaxLaw.SectionDecisionsEnactExciseReimbursementLaw
