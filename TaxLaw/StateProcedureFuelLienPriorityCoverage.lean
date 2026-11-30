import TaxLaw.StateProcedureFuelLienPriorityRules
namespace TaxLaw.StateProcedureFuelLienPriorityLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def fuelLienPriorityCode : FuelLienPriorityQuestion → Code
  | .ca60441 .. => .ca60441
  | .ca60442 .. => .ca60442
  | .ca60443 .. => .ca60443
  | .ca60444 .. => .ca60444
  | .ca8991 .. => .ca8991
  | .ca8992 .. => .ca8992
  | .ca8993 .. => .ca8993
  | .ca8994 .. => .ca8994
  | .ca8995 .. => .ca8995

theorem fuelLienPriority_every_paragraph (x : FuelLienPriorityQuestion) :
    coveredRows (fuelLienPriorityPlan x) (fuelLienPriorityCode x).words ∧
    consequence ⟨fuelLienPriorityCode x,some true,.fuelLienPriority x⟩ = .effect (.fuelLienPriority (decidePlan (fuelLienPriorityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def railLienPriorityCode : RailLienPriorityQuestion → Code
  | .ca11491 .. => .ca11491
  | .ca11492 .. => .ca11492
  | .ca11493 .. => .ca11493
  | .ca11494 .. => .ca11494

theorem railLienPriority_every_paragraph (x : RailLienPriorityQuestion) :
    coveredRows (railLienPriorityPlan x) (railLienPriorityCode x).words ∧
    consequence ⟨railLienPriorityCode x,some true,.railLienPriority x⟩ = .effect (.railLienPriority (decidePlan (railLienPriorityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def grantorTrustTaxLienCode : GrantorTrustTaxLienQuestion → Code
  | .ca19223 .. => .ca19223
  | .ca19224 .. => .ca19224

theorem grantorTrustTaxLien_every_paragraph (x : GrantorTrustTaxLienQuestion) :
    coveredRows (grantorTrustTaxLienPlan x) (grantorTrustTaxLienCode x).words ∧
    consequence ⟨grantorTrustTaxLienCode x,some true,.grantorTrustTaxLien x⟩ = .effect (.grantorTrustTaxLien (decidePlan (grantorTrustTaxLienPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def courtTaxCertificateCode : CourtTaxCertificateQuestion → Code
  | .ca19201 .. => .ca19201
  | .ca19202 .. => .ca19202
  | .ca32361 .. => .ca32361
  | .ca38521 .. => .ca38521
  | .ca38522 .. => .ca38522
  | .ca6736 .. => .ca6736
  | .ca6737 .. => .ca6737

theorem courtTaxCertificate_every_paragraph (x : CourtTaxCertificateQuestion) :
    coveredRows (courtTaxCertificatePlan x) (courtTaxCertificateCode x).words ∧
    consequence ⟨courtTaxCertificateCode x,some true,.courtTaxCertificate x⟩ = .effect (.courtTaxCertificate (decidePlan (courtTaxCertificatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyTaxJudgmentCode : CountyTaxJudgmentQuestion → Code
  | .ca11495 .. => .ca11495
  | .ca19203 .. => .ca19203
  | .ca19204 .. => .ca19204
  | .ca19205 .. => .ca19205
  | .ca32362 .. => .ca32362
  | .ca38523 .. => .ca38523
  | .ca38524 .. => .ca38524
  | .ca6738 .. => .ca6738
  | .ca6739 .. => .ca6739

theorem countyTaxJudgment_every_paragraph (x : CountyTaxJudgmentQuestion) :
    coveredRows (countyTaxJudgmentPlan x) (countyTaxJudgmentCode x).words ∧
    consequence ⟨countyTaxJudgmentCode x,some true,.countyTaxJudgment x⟩ = .effect (.countyTaxJudgment (decidePlan (countyTaxJudgmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyReleasePowersCode : PropertyReleasePowersQuestion → Code
  | .ca11496 .. => .ca11496
  | .ca19206 .. => .ca19206
  | .ca19207 .. => .ca19207
  | .ca19208 .. => .ca19208
  | .ca19209 .. => .ca19209

theorem propertyReleasePowers_every_paragraph (x : PropertyReleasePowersQuestion) :
    coveredRows (propertyReleasePowersPlan x) (propertyReleasePowersCode x).words ∧
    consequence ⟨propertyReleasePowersCode x,some true,.propertyReleasePowers x⟩ = .effect (.propertyReleasePowers (decidePlan (propertyReleasePowersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def collateralReviewCode : CollateralReviewQuestion → Code
  | .ca19226 .. => .ca19226

theorem collateralReview_every_paragraph (x : CollateralReviewQuestion) :
    coveredRows (collateralReviewPlan x) (collateralReviewCode x).words ∧
    consequence ⟨collateralReviewCode x,some true,.collateralReview x⟩ = .effect (.collateralReview (decidePlan (collateralReviewPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def restrainedAccountsCode : RestrainedAccountsQuestion → Code
  | .ca30311 .. => .ca30311
  | .ca30312 .. => .ca30312
  | .ca30313 .. => .ca30313
  | .ca30314 .. => .ca30314
  | .ca32381 .. => .ca32381
  | .ca32382 .. => .ca32382
  | .ca32383 .. => .ca32383
  | .ca32384 .. => .ca32384
  | .ca40151 .. => .ca40151
  | .ca40152 .. => .ca40152
  | .ca40153 .. => .ca40153
  | .ca40154 .. => .ca40154
  | .ca41120 .. => .ca41120
  | .ca41121 .. => .ca41121
  | .ca41122 .. => .ca41122
  | .ca41123 .. => .ca41123
  | .ca43441 .. => .ca43441
  | .ca43442 .. => .ca43442
  | .ca43443 .. => .ca43443
  | .ca43444 .. => .ca43444
  | .ca45601 .. => .ca45601
  | .ca45602 .. => .ca45602
  | .ca45603 .. => .ca45603
  | .ca45604 .. => .ca45604
  | .ca46402 .. => .ca46402
  | .ca46403 .. => .ca46403
  | .ca46404 .. => .ca46404
  | .ca46405 .. => .ca46405
  | .ca50132 .. => .ca50132
  | .ca50133 .. => .ca50133
  | .ca50134 .. => .ca50134
  | .ca50135 .. => .ca50135
  | .ca55201 .. => .ca55201
  | .ca55202 .. => .ca55202
  | .ca55203 .. => .ca55203
  | .ca55204 .. => .ca55204
  | .ca60402 .. => .ca60402
  | .ca60403 .. => .ca60403
  | .ca60404 .. => .ca60404
  | .ca60405 .. => .ca60405
  | .ca7851 .. => .ca7851
  | .ca7852 .. => .ca7852
  | .ca7853 .. => .ca7853
  | .ca7854 .. => .ca7854
  | .ca8952 .. => .ca8952
  | .ca8953 .. => .ca8953
  | .ca8954 .. => .ca8954
  | .ca8955 .. => .ca8955
  | .ca11451 .. => .ca11451
  | .ca38502 .. => .ca38502
  | .ca6702 .. => .ca6702

theorem restrainedAccounts_every_paragraph (x : RestrainedAccountsQuestion) :
    coveredRows (restrainedAccountsPlan x) (restrainedAccountsCode x).words ∧
    consequence ⟨restrainedAccountsCode x,some true,.restrainedAccounts x⟩ = .effect (.restrainedAccounts (decidePlan (restrainedAccountsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def leviesOnPaymentsCode : LeviesOnPaymentsQuestion → Code
  | .ca30315 .. => .ca30315
  | .ca32387 .. => .ca32387
  | .ca40155 .. => .ca40155
  | .ca41123x5 .. => .ca41123x5
  | .ca43444x2 .. => .ca43444x2
  | .ca45605 .. => .ca45605
  | .ca46406 .. => .ca46406
  | .ca50136 .. => .ca50136
  | .ca55205 .. => .ca55205
  | .ca60407 .. => .ca60407
  | .ca7855 .. => .ca7855
  | .ca8957 .. => .ca8957
  | .ca6703 .. => .ca6703
  | .ca11452 .. => .ca11452
  | .ca38503 .. => .ca38503

theorem leviesOnPayments_every_paragraph (x : LeviesOnPaymentsQuestion) :
    coveredRows (leviesOnPaymentsPlan x) (leviesOnPaymentsCode x).words ∧
    consequence ⟨leviesOnPaymentsCode x,some true,.leviesOnPayments x⟩ = .effect (.leviesOnPayments (decidePlan (leviesOnPaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def authorityToSellPropertyCode : AuthorityToSellPropertyQuestion → Code
  | .ca11511 .. => .ca11511
  | .ca30355 .. => .ca30355
  | .ca32371 .. => .ca32371
  | .ca38551 .. => .ca38551
  | .ca43431 .. => .ca43431
  | .ca45551 .. => .ca45551
  | .ca46441 .. => .ca46441
  | .ca50128 .. => .ca50128
  | .ca55181 .. => .ca55181
  | .ca60461 .. => .ca60461
  | .ca60462x5 .. => .ca60462x5
  | .ca7891 .. => .ca7891
  | .ca9011 .. => .ca9011
  | .ca9012x5 .. => .ca9012x5
  | .ca6796 .. => .ca6796

theorem authorityToSellProperty_every_paragraph (x : AuthorityToSellPropertyQuestion) :
    coveredRows (authorityToSellPropertyPlan x) (authorityToSellPropertyCode x).words ∧
    consequence ⟨authorityToSellPropertyCode x,some true,.authorityToSellProperty x⟩ = .effect (.authorityToSellProperty (decidePlan (authorityToSellPropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca60441 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca60441 motorCase)
  | .ca60442 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca60442 motorCase)
  | .ca60443 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca60443 motorCase)
  | .ca60444 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca60444 motorCase)
  | .ca8991 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca8991 motorCase)
  | .ca8992 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca8992 motorCase)
  | .ca8993 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca8993 motorCase)
  | .ca8994 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca8994 motorCase)
  | .ca8995 => interpretationOf library fuelLienPriorityCode fuelLienPriorityPlan
      .fuelLienPriority .fuelLienPriority fuelLienPriority_every_paragraph (.ca8995 motorCase)
  | .ca11491 => interpretationOf library railLienPriorityCode railLienPriorityPlan
      .railLienPriority .railLienPriority railLienPriority_every_paragraph (.ca11491 ⟨2025,true,false,false,true,⟨600,20,70⟩,false,false,true,false⟩)
  | .ca11492 => interpretationOf library railLienPriorityCode railLienPriorityPlan
      .railLienPriority .railLienPriority railLienPriority_every_paragraph (.ca11492 ⟨2025,true,false,false,true,⟨600,20,70⟩,false,false,true,false⟩)
  | .ca11493 => interpretationOf library railLienPriorityCode railLienPriorityPlan
      .railLienPriority .railLienPriority railLienPriority_every_paragraph (.ca11493 ⟨2025,true,false,false,true,⟨600,20,70⟩,false,false,true,false⟩)
  | .ca11494 => interpretationOf library railLienPriorityCode railLienPriorityPlan
      .railLienPriority .railLienPriority railLienPriority_every_paragraph (.ca11494 ⟨2025,true,false,false,true,⟨600,20,70⟩,false,false,true,false⟩)
  | .ca19223 => interpretationOf library grantorTrustTaxLienCode grantorTrustTaxLienPlan
      .grantorTrustTaxLien .grantorTrustTaxLien grantorTrustTaxLien_every_paragraph (.ca19223 jointTrust)
  | .ca19224 => interpretationOf library grantorTrustTaxLienCode grantorTrustTaxLienPlan
      .grantorTrustTaxLien .grantorTrustTaxLien grantorTrustTaxLien_every_paragraph (.ca19224 jointTrust)
  | .ca19201 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca19201 certificateExample)
  | .ca19202 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca19202 certificateExample)
  | .ca32361 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca32361 certificateExample)
  | .ca38521 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca38521 certificateExample)
  | .ca38522 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca38522 certificateExample)
  | .ca6736 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca6736 certificateExample)
  | .ca6737 => interpretationOf library courtTaxCertificateCode courtTaxCertificatePlan
      .courtTaxCertificate .courtTaxCertificate courtTaxCertificate_every_paragraph (.ca6737 certificateExample)
  | .ca11495 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca11495 recordedCounty)
  | .ca19203 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca19203 recordedCounty)
  | .ca19204 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca19204 recordedCounty)
  | .ca19205 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca19205 recordedCounty)
  | .ca32362 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca32362 recordedCounty)
  | .ca38523 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca38523 recordedCounty)
  | .ca38524 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca38524 recordedCounty)
  | .ca6738 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca6738 recordedCounty)
  | .ca6739 => interpretationOf library countyTaxJudgmentCode countyTaxJudgmentPlan
      .countyTaxJudgment .countyTaxJudgment countyTaxJudgment_every_paragraph (.ca6739 recordedCounty)
  | .ca11496 => interpretationOf library propertyReleasePowersCode propertyReleasePowersPlan
      .propertyReleasePowers .propertyReleasePowers propertyReleasePowers_every_paragraph (.ca11496 ⟨subordinateExample,true,true,false,"19203",some "19206",210⟩)
  | .ca19206 => interpretationOf library propertyReleasePowersCode propertyReleasePowersPlan
      .propertyReleasePowers .propertyReleasePowers propertyReleasePowers_every_paragraph (.ca19206 ⟨subordinateExample,true,true,false,"19203",some "19206",210⟩)
  | .ca19207 => interpretationOf library propertyReleasePowersCode propertyReleasePowersPlan
      .propertyReleasePowers .propertyReleasePowers propertyReleasePowers_every_paragraph (.ca19207 ⟨subordinateExample,true,true,false,"19203",some "19206",210⟩)
  | .ca19208 => interpretationOf library propertyReleasePowersCode propertyReleasePowersPlan
      .propertyReleasePowers .propertyReleasePowers propertyReleasePowers_every_paragraph (.ca19208 ⟨subordinateExample,true,true,false,"19203",some "19206",210⟩)
  | .ca19209 => interpretationOf library propertyReleasePowersCode propertyReleasePowersPlan
      .propertyReleasePowers .propertyReleasePowers propertyReleasePowers_every_paragraph (.ca19209 ⟨subordinateExample,true,true,false,"19203",some "19206",210⟩)
  | .ca19226 => interpretationOf library collateralReviewCode collateralReviewPlan
      .collateralReview .collateralReview collateralReview_every_paragraph (.ca19226 depositedSecurity)
  | .ca30311 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca30311 lateTransfer)
  | .ca30312 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca30312 lateTransfer)
  | .ca30313 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca30313 lateTransfer)
  | .ca30314 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca30314 lateTransfer)
  | .ca32381 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca32381 lateTransfer)
  | .ca32382 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca32382 lateTransfer)
  | .ca32383 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca32383 lateTransfer)
  | .ca32384 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca32384 lateTransfer)
  | .ca40151 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca40151 lateTransfer)
  | .ca40152 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca40152 lateTransfer)
  | .ca40153 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca40153 lateTransfer)
  | .ca40154 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca40154 lateTransfer)
  | .ca41120 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca41120 {lateTransfer with notice := {heldFunds with issuer := .department}})
  | .ca41121 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca41121 {lateTransfer with notice := {heldFunds with issuer := .department}})
  | .ca41122 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca41122 {lateTransfer with notice := {heldFunds with issuer := .department}})
  | .ca41123 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca41123 {lateTransfer with notice := {heldFunds with issuer := .department}})
  | .ca43441 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca43441 lateTransfer)
  | .ca43442 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca43442 lateTransfer)
  | .ca43443 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca43443 lateTransfer)
  | .ca43444 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca43444 lateTransfer)
  | .ca45601 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca45601 lateTransfer)
  | .ca45602 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca45602 lateTransfer)
  | .ca45603 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca45603 lateTransfer)
  | .ca45604 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca45604 lateTransfer)
  | .ca46402 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca46402 lateTransfer)
  | .ca46403 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca46403 lateTransfer)
  | .ca46404 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca46404 lateTransfer)
  | .ca46405 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca46405 lateTransfer)
  | .ca50132 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca50132 lateTransfer)
  | .ca50133 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca50133 lateTransfer)
  | .ca50134 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca50134 lateTransfer)
  | .ca50135 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca50135 lateTransfer)
  | .ca55201 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca55201 lateTransfer)
  | .ca55202 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca55202 lateTransfer)
  | .ca55203 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca55203 lateTransfer)
  | .ca55204 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca55204 lateTransfer)
  | .ca60402 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca60402 lateTransfer)
  | .ca60403 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca60403 lateTransfer)
  | .ca60404 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca60404 lateTransfer)
  | .ca60405 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca60405 lateTransfer)
  | .ca7851 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca7851 {lateTransfer with notice := {heldFunds with issuer := .controller}})
  | .ca7852 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca7852 {lateTransfer with notice := {heldFunds with issuer := .controller}})
  | .ca7853 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca7853 {lateTransfer with notice := {heldFunds with issuer := .controller}})
  | .ca7854 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca7854 {lateTransfer with notice := {heldFunds with issuer := .controller}})
  | .ca8952 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca8952 lateTransfer)
  | .ca8953 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca8953 lateTransfer)
  | .ca8954 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca8954 lateTransfer)
  | .ca8955 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca8955 lateTransfer)
  | .ca11451 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca11451 lateTransfer)
  | .ca38502 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca38502 lateTransfer)
  | .ca6702 => interpretationOf library restrainedAccountsCode restrainedAccountsPlan
      .restrainedAccounts .restrainedAccounts restrainedAccounts_every_paragraph (.ca6702 lateTransfer)
  | .ca30315 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca30315 continuingExample)
  | .ca32387 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca32387 {continuingExample with issuer := .board})
  | .ca40155 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca40155 continuingExample)
  | .ca41123x5 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca41123x5 continuingExample)
  | .ca43444x2 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca43444x2 continuingExample)
  | .ca45605 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca45605 continuingExample)
  | .ca46406 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca46406 continuingExample)
  | .ca50136 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca50136 continuingExample)
  | .ca55205 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca55205 continuingExample)
  | .ca60407 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca60407 continuingExample)
  | .ca7855 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca7855 {continuingExample with issuer := .controller, method := .firstClass})
  | .ca8957 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca8957 continuingExample)
  | .ca6703 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca6703 continuingExample)
  | .ca11452 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca11452 {continuingExample with issuer := .board, method := .personal})
  | .ca38503 => interpretationOf library leviesOnPaymentsCode leviesOnPaymentsPlan
      .leviesOnPayments .leviesOnPayments leviesOnPayments_every_paragraph (.ca38503 continuingExample)
  | .ca11511 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca11511 singleTruck)
  | .ca30355 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca30355 singleTruck)
  | .ca32371 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca32371 singleTruck)
  | .ca38551 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca38551 singleTruck)
  | .ca43431 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca43431 singleTruck)
  | .ca45551 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca45551 singleTruck)
  | .ca46441 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca46441 singleTruck)
  | .ca50128 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca50128 singleTruck)
  | .ca55181 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca55181 singleTruck)
  | .ca60461 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca60461 singleTruck)
  | .ca60462x5 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca60462x5 {privateTruck with kind := .qualifiedMotorVehicle})
  | .ca7891 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca7891 {singleTruck with bureau := .controller})
  | .ca9011 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca9011 singleTruck)
  | .ca9012x5 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca9012x5 privateTruck)
  | .ca6796 => interpretationOf library authorityToSellPropertyCode authorityToSellPropertyPlan
      .authorityToSellProperty .authorityToSellProperty authorityToSellProperty_every_paragraph (.ca6796 singleTruck)

def catalog : List Code := [
  .ca60441, .ca60442, .ca60443, .ca60444, .ca8991,
  .ca8992, .ca8993, .ca8994, .ca8995, .ca11491,
  .ca11492, .ca11493, .ca11494, .ca19223, .ca19224,
  .ca19201, .ca19202, .ca32361, .ca38521, .ca38522,
  .ca6736, .ca6737, .ca11495, .ca19203, .ca19204,
  .ca19205, .ca32362, .ca38523, .ca38524, .ca6738,
  .ca6739, .ca11496, .ca19206, .ca19207, .ca19208,
  .ca19209, .ca19226, .ca30311, .ca30312, .ca30313,
  .ca30314, .ca32381, .ca32382, .ca32383, .ca32384,
  .ca40151, .ca40152, .ca40153, .ca40154, .ca41120,
  .ca41121, .ca41122, .ca41123, .ca43441, .ca43442,
  .ca43443, .ca43444, .ca45601, .ca45602, .ca45603,
  .ca45604, .ca46402, .ca46403, .ca46404, .ca46405,
  .ca50132, .ca50133, .ca50134, .ca50135, .ca55201,
  .ca55202, .ca55203, .ca55204, .ca60402, .ca60403,
  .ca60404, .ca60405, .ca7851, .ca7852, .ca7853,
  .ca7854, .ca8952, .ca8953, .ca8954, .ca8955,
  .ca11451, .ca38502, .ca6702, .ca30315, .ca32387,
  .ca40155, .ca41123x5, .ca43444x2, .ca45605, .ca46406,
  .ca50136, .ca55205, .ca60407, .ca7855, .ca8957,
  .ca6703, .ca11452, .ca38503, .ca11511, .ca30355,
  .ca32371, .ca38551, .ca43431, .ca45551, .ca46441,
  .ca50128, .ca55181, .ca60461, .ca60462x5, .ca7891,
  .ca9011, .ca9012x5, .ca6796]
end TaxLaw.StateProcedureFuelLienPriorityLaw
