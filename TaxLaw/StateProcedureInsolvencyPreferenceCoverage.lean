import TaxLaw.StateProcedureInsolvencyPreferenceRules
namespace TaxLaw.StateProcedureInsolvencyPreferenceLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def insolvencyPreferenceCode : InsolvencyPreferenceQuestion → Code
  | .ca19253 .. => .ca19253
  | .ca30321 .. => .ca30321
  | .ca32386 .. => .ca32386
  | .ca38531 .. => .ca38531
  | .ca40157 .. => .ca40157
  | .ca41124 .. => .ca41124
  | .ca43446 .. => .ca43446
  | .ca45607 .. => .ca45607
  | .ca46462 .. => .ca46462
  | .ca50138 .. => .ca50138
  | .ca55207 .. => .ca55207
  | .ca6756 .. => .ca6756

theorem insolvencyPreference_every_paragraph (x : InsolvencyPreferenceQuestion) :
    coveredRows (insolvencyPreferencePlan x) (insolvencyPreferenceCode x).words ∧
    consequence ⟨insolvencyPreferenceCode x,some true,.insolvencyPreference x⟩ = .effect (.insolvencyPreference (decidePlan (insolvencyPreferencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cancelUnlawfulTaxCode : CancelUnlawfulTaxQuestion → Code
  | .ca11596 .. => .ca11596
  | .ca38631 .. => .ca38631
  | .ca40121 .. => .ca40121
  | .ca41107 .. => .ca41107
  | .ca60581 .. => .ca60581
  | .ca6981 .. => .ca6981
  | .ca9196 .. => .ca9196
  | .ca32440 .. => .ca32440
  | .ca43491 .. => .ca43491
  | .ca45801 .. => .ca45801
  | .ca46551 .. => .ca46551
  | .ca50151 .. => .ca50151
  | .ca55281 .. => .ca55281
  | .ca8191 .. => .ca8191
  | .ca30421 .. => .ca30421

theorem cancelUnlawfulTax_every_paragraph (x : CancelUnlawfulTaxQuestion) :
    coveredRows (cancelUnlawfulTaxPlan x) (cancelUnlawfulTaxCode x).words ∧
    consequence ⟨cancelUnlawfulTaxCode x,some true,.cancelUnlawfulTax x⟩ = .effect (.cancelUnlawfulTax (decidePlan (cancelUnlawfulTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def creditExcessLedgerCode : CreditExcessLedgerQuestion → Code
  | .ca30361 .. => .ca30361
  | .ca60521 .. => .ca60521
  | .ca46501 .. => .ca46501
  | .ca40111 .. => .ca40111
  | .ca11551 .. => .ca11551
  | .ca55221 .. => .ca55221
  | .ca41100 .. => .ca41100
  | .ca32401 .. => .ca32401
  | .ca38601 .. => .ca38601
  | .ca43451 .. => .ca43451
  | .ca45651 .. => .ca45651
  | .ca50139 .. => .ca50139
  | .ca8126 .. => .ca8126
  | .ca9151 .. => .ca9151
  | .ca6901 .. => .ca6901

theorem creditExcessLedger_every_paragraph (x : CreditExcessLedgerQuestion) :
    coveredRows (creditExcessLedgerPlan x) (creditExcessLedgerCode x).words ∧
    consequence ⟨creditExcessLedgerCode x,some true,.creditExcessLedger x⟩ = .effect (.creditExcessLedger (decidePlan (creditExcessLedgerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def returnOfExcessChargeCode : ReturnOfExcessChargeQuestion → Code
  | .ca30361x5 .. => .ca30361x5
  | .ca43451x5 .. => .ca43451x5
  | .ca45651x5 .. => .ca45651x5
  | .ca46501x5 .. => .ca46501x5
  | .ca50139x5 .. => .ca50139x5
  | .ca60521x5 .. => .ca60521x5
  | .ca6901x5 .. => .ca6901x5
  | .ca8127x5 .. => .ca8127x5
  | .ca9151x5 .. => .ca9151x5
  | .ca55221x5 .. => .ca55221x5

theorem returnOfExcessCharge_every_paragraph (x : ReturnOfExcessChargeQuestion) :
    coveredRows (returnOfExcessChargePlan x) (returnOfExcessChargeCode x).words ∧
    consequence ⟨returnOfExcessChargeCode x,some true,.returnOfExcessCharge x⟩ = .effect (.returnOfExcessCharge (decidePlan (returnOfExcessChargePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeRefundDocumentCode : IncomeRefundDocumentQuestion → Code
  | .ca19322 .. => .ca19322
  | .ca6904 .. => .ca6904

theorem incomeRefundDocument_every_paragraph (x : IncomeRefundDocumentQuestion) :
    coveredRows (incomeRefundDocumentPlan x) (incomeRefundDocumentCode x).words ∧
    consequence ⟨incomeRefundDocumentCode x,some true,.incomeRefundDocument x⟩ = .effect (.incomeRefundDocument (decidePlan (incomeRefundDocumentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incompleteFranchiseTaxCode : IncompleteFranchiseTaxQuestion → Code
  | .ca19322x1 .. => .ca19322x1

theorem incompleteFranchiseTax_every_paragraph (x : IncompleteFranchiseTaxQuestion) :
    coveredRows (incompleteFranchiseTaxPlan x) (incompleteFranchiseTaxCode x).words ∧
    consequence ⟨incompleteFranchiseTaxCode x,some true,.incompleteFranchiseTax x⟩ = .effect (.incompleteFranchiseTax (decidePlan (incompleteFranchiseTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def agencyRefundClockCode : AgencyRefundClockQuestion → Code
  | .ca11553 .. => .ca11553
  | .ca30178 .. => .ca30178
  | .ca30362 .. => .ca30362
  | .ca32402 .. => .ca32402
  | .ca38602 .. => .ca38602
  | .ca40112 .. => .ca40112
  | .ca41101 .. => .ca41101
  | .ca43452 .. => .ca43452
  | .ca45652 .. => .ca45652
  | .ca46502 .. => .ca46502
  | .ca50140 .. => .ca50140
  | .ca55222 .. => .ca55222
  | .ca60522 .. => .ca60522
  | .ca9152 .. => .ca9152
  | .ca6902 .. => .ca6902
  | .ca8128 .. => .ca8128

theorem agencyRefundClock_every_paragraph (x : AgencyRefundClockQuestion) :
    coveredRows (agencyRefundClockPlan x) (agencyRefundClockCode x).words ∧
    consequence ⟨agencyRefundClockCode x,some true,.agencyRefundClock x⟩ = .effect (.agencyRefundClock (decidePlan (agencyRefundClockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deemedTimelyLaterPaymentsCode : DeemedTimelyLaterPaymentsQuestion → Code
  | .ca30362x2 .. => .ca30362x2
  | .ca32402x3 .. => .ca32402x3
  | .ca40112x3 .. => .ca40112x3
  | .ca41101x3 .. => .ca41101x3
  | .ca43452x3 .. => .ca43452x3
  | .ca45652x3 .. => .ca45652x3
  | .ca46502x3 .. => .ca46502x3
  | .ca50140x3 .. => .ca50140x3
  | .ca55222x3 .. => .ca55222x3
  | .ca60522x3 .. => .ca60522x3
  | .ca6902x6 .. => .ca6902x6
  | .ca9152x3 .. => .ca9152x3

theorem deemedTimelyLaterPayments_every_paragraph (x : DeemedTimelyLaterPaymentsQuestion) :
    coveredRows (deemedTimelyLaterPaymentsPlan x) (deemedTimelyLaterPaymentsCode x).words ∧
    consequence ⟨deemedTimelyLaterPaymentsCode x,some true,.deemedTimelyLaterPayments x⟩ = .effect (.deemedTimelyLaterPayments (decidePlan (deemedTimelyLaterPaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def creationOfLiensCode : CreationOfLiensQuestion → Code
  | .ca19221 .. => .ca19221
  | .ca30322 .. => .ca30322
  | .ca32363 .. => .ca32363
  | .ca38532 .. => .ca38532
  | .ca40158 .. => .ca40158
  | .ca41124x1 .. => .ca41124x1
  | .ca43413 .. => .ca43413
  | .ca45451 .. => .ca45451
  | .ca46421 .. => .ca46421
  | .ca50123 .. => .ca50123
  | .ca55141 .. => .ca55141
  | .ca60445 .. => .ca60445
  | .ca7872 .. => .ca7872
  | .ca8996 .. => .ca8996
  | .ca6757 .. => .ca6757

theorem creationOfLiens_every_paragraph (x : CreationOfLiensQuestion) :
    coveredRows (creationOfLiensPlan x) (creationOfLiensCode x).words ∧
    consequence ⟨creationOfLiensCode x,some true,.creationOfLiens x⟩ = .effect (.creationOfLiens (decidePlan (creationOfLiensPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dishonoredTaxDraftCode : DishonoredTaxDraftQuestion → Code
  | .ca19222 .. => .ca19222

theorem dishonoredTaxDraft_every_paragraph (x : DishonoredTaxDraftQuestion) :
    coveredRows (dishonoredTaxDraftPlan x) (dishonoredTaxDraftCode x).words ∧
    consequence ⟨dishonoredTaxDraftCode x,some true,.dishonoredTaxDraft x⟩ = .effect (.dishonoredTaxDraft (decidePlan (dishonoredTaxDraftPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alternateLienSecurityCode : AlternateLienSecurityQuestion → Code
  | .ca32364 .. => .ca32364
  | .ca38525 .. => .ca38525
  | .ca43414 .. => .ca43414
  | .ca45452 .. => .ca45452
  | .ca46422 .. => .ca46422
  | .ca50124 .. => .ca50124
  | .ca55142 .. => .ca55142
  | .ca6740 .. => .ca6740

theorem alternateLienSecurity_every_paragraph (x : AlternateLienSecurityQuestion) :
    coveredRows (alternateLienSecurityPlan x) (alternateLienSecurityCode x).words ∧
    consequence ⟨alternateLienSecurityCode x,some true,.alternateLienSecurity x⟩ = .effect (.alternateLienSecurity (decidePlan (alternateLienSecurityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def mistakenLienProcedureCode : MistakenLienProcedureQuestion → Code
  | .ca30459x5 .. => .ca30459x5
  | .ca32475 .. => .ca32475
  | .ca40215 .. => .ca40215
  | .ca41175 .. => .ca41175
  | .ca43526 .. => .ca43526
  | .ca45871 .. => .ca45871
  | .ca46626 .. => .ca46626
  | .ca50156x15 .. => .ca50156x15
  | .ca55336 .. => .ca55336
  | .ca60633x2 .. => .ca60633x2
  | .ca9275 .. => .ca9275
  | .ca7097 .. => .ca7097

theorem mistakenLienProcedure_every_paragraph (x : MistakenLienProcedureQuestion) :
    coveredRows (mistakenLienProcedurePlan x) (mistakenLienProcedureCode x).words ∧
    consequence ⟨mistakenLienProcedureCode x,some true,.mistakenLienProcedure x⟩ = .effect (.mistakenLienProcedure (decidePlan (mistakenLienProcedurePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca19253 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca19253 rankExample)
  | .ca30321 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca30321 rankExample)
  | .ca32386 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca32386 rankExample)
  | .ca38531 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca38531 rankExample)
  | .ca40157 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca40157 rankExample)
  | .ca41124 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca41124 rankExample)
  | .ca43446 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca43446 rankExample)
  | .ca45607 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca45607 rankExample)
  | .ca46462 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca46462 rankExample)
  | .ca50138 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca50138 rankExample)
  | .ca55207 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca55207 rankExample)
  | .ca6756 => interpretationOf library insolvencyPreferenceCode insolvencyPreferencePlan
      .insolvencyPreference .insolvencyPreference insolvencyPreference_every_paragraph (.ca6756 rankExample)
  | .ca11596 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca11596 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca38631 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca38631 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca40121 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca40121 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca41107 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca41107 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca60581 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca60581 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca6981 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca6981 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca9196 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca9196 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca32440 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca32440 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca43491 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca43491 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca45801 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca45801 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca46551 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca46551 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca50151 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca50151 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca55281 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca55281 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca8191 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca8191 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca30421 => interpretationOf library cancelUnlawfulTaxCode cancelUnlawfulTaxPlan
      .cancelUnlawfulTax .cancelUnlawfulTax cancelUnlawfulTax_every_paragraph (.ca30421 ⟨true,none,true,true,true,6000001,1000000⟩)
  | .ca30361 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca30361 ledgerExample)
  | .ca60521 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca60521 ledgerExample)
  | .ca46501 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca46501 ledgerExample)
  | .ca40111 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca40111 ledgerExample)
  | .ca11551 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca11551 ledgerExample)
  | .ca55221 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca55221 ledgerExample)
  | .ca41100 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca41100 ledgerExample)
  | .ca32401 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca32401 ledgerExample)
  | .ca38601 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca38601 ledgerExample)
  | .ca43451 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca43451 ledgerExample)
  | .ca45651 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca45651 ledgerExample)
  | .ca50139 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca50139 ledgerExample)
  | .ca8126 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca8126 ledgerExample)
  | .ca9151 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca9151 ledgerExample)
  | .ca6901 => interpretationOf library creditExcessLedgerCode creditExcessLedgerPlan
      .creditExcessLedger .creditExcessLedger creditExcessLedger_every_paragraph (.ca6901 ledgerExample)
  | .ca30361x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca30361x5 chargeExample)
  | .ca43451x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca43451x5 chargeExample)
  | .ca45651x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca45651x5 chargeExample)
  | .ca46501x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca46501x5 chargeExample)
  | .ca50139x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca50139x5 chargeExample)
  | .ca60521x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca60521x5 chargeExample)
  | .ca6901x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca6901x5 chargeExample)
  | .ca8127x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca8127x5 chargeExample)
  | .ca9151x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca9151x5 chargeExample)
  | .ca55221x5 => interpretationOf library returnOfExcessChargeCode returnOfExcessChargePlan
      .returnOfExcessCharge .returnOfExcessCharge returnOfExcessCharge_every_paragraph (.ca55221x5 chargeExample)
  | .ca19322 => interpretationOf library incomeRefundDocumentCode incomeRefundDocumentPlan
      .incomeRefundDocument .incomeRefundDocument incomeRefundDocument_every_paragraph (.ca19322 completeForm)
  | .ca6904 => interpretationOf library incomeRefundDocumentCode incomeRefundDocumentPlan
      .incomeRefundDocument .incomeRefundDocument incomeRefundDocument_every_paragraph (.ca6904 completeForm)
  | .ca19322x1 => interpretationOf library incompleteFranchiseTaxCode incompleteFranchiseTaxPlan
      .incompleteFranchiseTax .incompleteFranchiseTax incompleteFranchiseTax_every_paragraph (.ca19322x1 (payingThrough 4))
  | .ca11553 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca11553 ordinaryWindow)
  | .ca30178 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca30178 ordinaryWindow)
  | .ca30362 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca30362 ordinaryWindow)
  | .ca32402 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca32402 ordinaryWindow)
  | .ca38602 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca38602 ordinaryWindow)
  | .ca40112 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca40112 ordinaryWindow)
  | .ca41101 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca41101 ordinaryWindow)
  | .ca43452 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca43452 hazardExample)
  | .ca45652 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca45652 ordinaryWindow)
  | .ca46502 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca46502 ordinaryWindow)
  | .ca50140 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca50140 ordinaryWindow)
  | .ca55222 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca55222 ordinaryWindow)
  | .ca60522 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca60522 ordinaryWindow)
  | .ca9152 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca9152 ordinaryWindow)
  | .ca6902 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca6902 ordinaryWindow)
  | .ca8128 => interpretationOf library agencyRefundClockCode agencyRefundClockPlan
      .agencyRefundClock .agencyRefundClock agencyRefundClock_every_paragraph (.ca8128 ordinaryWindow)
  | .ca30362x2 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca30362x2 ordinaryWindow)
  | .ca32402x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca32402x3 ordinaryWindow)
  | .ca40112x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca40112x3 ordinaryWindow)
  | .ca41101x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca41101x3 ordinaryWindow)
  | .ca43452x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca43452x3 ordinaryWindow)
  | .ca45652x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca45652x3 ordinaryWindow)
  | .ca46502x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca46502x3 ordinaryWindow)
  | .ca50140x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca50140x3 ordinaryWindow)
  | .ca55222x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca55222x3 ordinaryWindow)
  | .ca60522x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca60522x3 ordinaryWindow)
  | .ca6902x6 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca6902x6 ordinaryWindow)
  | .ca9152x3 => interpretationOf library deemedTimelyLaterPaymentsCode deemedTimelyLaterPaymentsPlan
      .deemedTimelyLaterPayments .deemedTimelyLaterPayments deemedTimelyLaterPayments_every_paragraph (.ca9152x3 ordinaryWindow)
  | .ca19221 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca19221 stayedProperty)
  | .ca30322 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca30322 stayedProperty)
  | .ca32363 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca32363 stayedProperty)
  | .ca38532 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca38532 stayedProperty)
  | .ca40158 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca40158 stayedProperty)
  | .ca41124x1 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca41124x1 stayedProperty)
  | .ca43413 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca43413 stayedProperty)
  | .ca45451 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca45451 stayedProperty)
  | .ca46421 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca46421 stayedProperty)
  | .ca50123 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca50123 stayedProperty)
  | .ca55141 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca55141 stayedProperty)
  | .ca60445 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca60445 stayedProperty)
  | .ca7872 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca7872 stayedProperty)
  | .ca8996 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca8996 stayedProperty)
  | .ca6757 => interpretationOf library creationOfLiensCode creationOfLiensPlan
      .creationOfLiens .creationOfLiens creationOfLiens_every_paragraph (.ca6757 stayedProperty)
  | .ca19222 => interpretationOf library dishonoredTaxDraftCode dishonoredTaxDraftPlan
      .dishonoredTaxDraft .dishonoredTaxDraft dishonoredTaxDraft_every_paragraph (.ca19222 ⟨"10",true,.moneyOrder,false,5981⟩)
  | .ca32364 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca32364 subordinateExample)
  | .ca38525 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca38525 subordinateExample)
  | .ca43414 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca43414 subordinateExample)
  | .ca45452 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca45452 subordinateExample)
  | .ca46422 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca46422 subordinateExample)
  | .ca50124 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca50124 subordinateExample)
  | .ca55142 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca55142 subordinateExample)
  | .ca6740 => interpretationOf library alternateLienSecurityCode alternateLienSecurityPlan
      .alternateLienSecurity .alternateLienSecurity alternateLienSecurity_every_paragraph (.ca6740 subordinateExample)
  | .ca30459x5 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca30459x5 inaccurateNotice)
  | .ca32475 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca32475 inaccurateNotice)
  | .ca40215 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca40215 inaccurateNotice)
  | .ca41175 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca41175 inaccurateNotice)
  | .ca43526 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca43526 inaccurateNotice)
  | .ca45871 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca45871 inaccurateNotice)
  | .ca46626 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca46626 inaccurateNotice)
  | .ca50156x15 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca50156x15 inaccurateNotice)
  | .ca55336 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca55336 inaccurateNotice)
  | .ca60633x2 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca60633x2 inaccurateNotice)
  | .ca9275 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca9275 inaccurateNotice)
  | .ca7097 => interpretationOf library mistakenLienProcedureCode mistakenLienProcedurePlan
      .mistakenLienProcedure .mistakenLienProcedure mistakenLienProcedure_every_paragraph (.ca7097 inaccurateNotice)

def catalog : List Code := [
  .ca19253, .ca30321, .ca32386, .ca38531, .ca40157,
  .ca41124, .ca43446, .ca45607, .ca46462, .ca50138,
  .ca55207, .ca6756, .ca11596, .ca38631, .ca40121,
  .ca41107, .ca60581, .ca6981, .ca9196, .ca32440,
  .ca43491, .ca45801, .ca46551, .ca50151, .ca55281,
  .ca8191, .ca30421, .ca30361, .ca60521, .ca46501,
  .ca40111, .ca11551, .ca55221, .ca41100, .ca32401,
  .ca38601, .ca43451, .ca45651, .ca50139, .ca8126,
  .ca9151, .ca6901, .ca30361x5, .ca43451x5, .ca45651x5,
  .ca46501x5, .ca50139x5, .ca60521x5, .ca6901x5, .ca8127x5,
  .ca9151x5, .ca55221x5, .ca19322, .ca6904, .ca19322x1,
  .ca11553, .ca30178, .ca30362, .ca32402, .ca38602,
  .ca40112, .ca41101, .ca43452, .ca45652, .ca46502,
  .ca50140, .ca55222, .ca60522, .ca9152, .ca6902,
  .ca8128, .ca30362x2, .ca32402x3, .ca40112x3, .ca41101x3,
  .ca43452x3, .ca45652x3, .ca46502x3, .ca50140x3, .ca55222x3,
  .ca60522x3, .ca6902x6, .ca9152x3, .ca19221, .ca30322,
  .ca32363, .ca38532, .ca40158, .ca41124x1, .ca43413,
  .ca45451, .ca46421, .ca50123, .ca55141, .ca60445,
  .ca7872, .ca8996, .ca6757, .ca19222, .ca32364,
  .ca38525, .ca43414, .ca45452, .ca46422, .ca50124,
  .ca55142, .ca6740, .ca30459x5, .ca32475, .ca40215,
  .ca41175, .ca43526, .ca45871, .ca46626, .ca50156x15,
  .ca55336, .ca60633x2, .ca9275, .ca7097]
end TaxLaw.StateProcedureInsolvencyPreferenceLaw
