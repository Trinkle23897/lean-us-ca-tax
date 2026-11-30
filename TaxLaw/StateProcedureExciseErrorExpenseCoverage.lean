import TaxLaw.StateProcedureExciseErrorExpenseRules
namespace TaxLaw.StateProcedureExciseErrorExpenseLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def exciseErrorExpenseCode : ExciseErrorExpenseQuestion → Code
  | .ca30459x4 .. => .ca30459x4
  | .ca32474 .. => .ca32474
  | .ca40214 .. => .ca40214
  | .ca41174 .. => .ca41174
  | .ca43525 .. => .ca43525
  | .ca55335 .. => .ca55335
  | .ca60633x1 .. => .ca60633x1
  | .ca9274 .. => .ca9274
  | .ca45870 .. => .ca45870
  | .ca50156x14 .. => .ca50156x14
  | .ca46625 .. => .ca46625

theorem exciseErrorExpense_every_paragraph (x : ExciseErrorExpenseQuestion) :
    coveredRows (exciseErrorExpensePlan x) (exciseErrorExpenseCode x).words ∧
    consequence ⟨exciseErrorExpenseCode x,some true,.exciseErrorExpense x⟩ = .effect (.exciseErrorExpense (decidePlan (exciseErrorExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseHearingExpenseCode : ExciseHearingExpenseQuestion → Code
  | .ca32469 .. => .ca32469
  | .ca40209 .. => .ca40209
  | .ca41169 .. => .ca41169
  | .ca8269 .. => .ca8269
  | .ca9269 .. => .ca9269
  | .ca11657 .. => .ca11657
  | .ca30458x9 .. => .ca30458x9
  | .ca38708 .. => .ca38708
  | .ca43520 .. => .ca43520
  | .ca45865 .. => .ca45865
  | .ca46620 .. => .ca46620
  | .ca50156x9 .. => .ca50156x9
  | .ca55330 .. => .ca55330
  | .ca60630 .. => .ca60630

theorem exciseHearingExpense_every_paragraph (x : ExciseHearingExpenseQuestion) :
    coveredRows (exciseHearingExpensePlan x) (exciseHearingExpenseCode x).words ∧
    consequence ⟨exciseHearingExpenseCode x,some true,.exciseHearingExpense x⟩ = .effect (.exciseHearingExpense (decidePlan (exciseHearingExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseRecklessInjuryCode : ExciseRecklessInjuryQuestion → Code
  | .ca32476 .. => .ca32476
  | .ca40216 .. => .ca40216
  | .ca8277 .. => .ca8277
  | .ca9277 .. => .ca9277
  | .ca30459x7 .. => .ca30459x7
  | .ca41176 .. => .ca41176
  | .ca43527 .. => .ca43527
  | .ca45872 .. => .ca45872
  | .ca46627 .. => .ca46627
  | .ca50156x16 .. => .ca50156x16
  | .ca55337 .. => .ca55337
  | .ca60635 .. => .ca60635

theorem exciseRecklessInjury_every_paragraph (x : ExciseRecklessInjuryQuestion) :
    coveredRows (exciseRecklessInjuryPlan x) (exciseRecklessInjuryCode x).words ∧
    consequence ⟨exciseRecklessInjuryCode x,some true,.exciseRecklessInjury x⟩ = .effect (.exciseRecklessInjury (decidePlan (exciseRecklessInjuryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseAdvocateReleaseCode : ExciseAdvocateReleaseQuestion → Code
  | .ca41172 .. => .ca41172
  | .ca43523 .. => .ca43523
  | .ca9272 .. => .ca9272
  | .ca30459x2 .. => .ca30459x2
  | .ca32472 .. => .ca32472
  | .ca40212 .. => .ca40212
  | .ca45868 .. => .ca45868
  | .ca46623 .. => .ca46623
  | .ca50156x12 .. => .ca50156x12
  | .ca55333 .. => .ca55333
  | .ca60632 .. => .ca60632
  | .ca8272 .. => .ca8272

theorem exciseAdvocateRelease_every_paragraph (x : ExciseAdvocateReleaseQuestion) :
    coveredRows (exciseAdvocateReleasePlan x) (exciseAdvocateReleaseCode x).words ∧
    consequence ⟨exciseAdvocateReleaseCode x,some true,.exciseAdvocateRelease x⟩ = .effect (.exciseAdvocateRelease (decidePlan (exciseAdvocateReleasePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseEmployeeDelayCode : ExciseEmployeeDelayQuestion → Code
  | .ca30283x5 .. => .ca30283x5
  | .ca32256x5 .. => .ca32256x5
  | .ca43158x5 .. => .ca43158x5
  | .ca60212 .. => .ca60212
  | .ca8878x5 .. => .ca8878x5
  | .ca45156x5 .. => .ca45156x5
  | .ca50112x4 .. => .ca50112x4
  | .ca55046 .. => .ca55046
  | .ca11409 .. => .ca11409
  | .ca38455 .. => .ca38455
  | .ca40103x5 .. => .ca40103x5
  | .ca41097x5 .. => .ca41097x5
  | .ca46157x5 .. => .ca46157x5
  | .ca7658x1 .. => .ca7658x1

theorem exciseEmployeeDelay_every_paragraph (x : ExciseEmployeeDelayQuestion) :
    coveredRows (exciseEmployeeDelayPlan x) (exciseEmployeeDelayCode x).words ∧
    consequence ⟨exciseEmployeeDelayCode x,some true,.exciseEmployeeDelay x⟩ = .effect (.exciseEmployeeDelay (decidePlan (exciseEmployeeDelayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseWrittenRelianceCode : ExciseWrittenRelianceQuestion → Code
  | .ca45157 .. => .ca45157
  | .ca46158 .. => .ca46158
  | .ca50112x5 .. => .ca50112x5
  | .ca55045 .. => .ca55045
  | .ca32257 .. => .ca32257
  | .ca38454 .. => .ca38454
  | .ca7657x1 .. => .ca7657x1
  | .ca11408 .. => .ca11408
  | .ca30284 .. => .ca30284
  | .ca40104 .. => .ca40104
  | .ca41098 .. => .ca41098
  | .ca43159 .. => .ca43159
  | .ca60210 .. => .ca60210
  | .ca8879 .. => .ca8879

theorem exciseWrittenReliance_every_paragraph (x : ExciseWrittenRelianceQuestion) :
    coveredRows (exciseWrittenReliancePlan x) (exciseWrittenRelianceCode x).words ∧
    consequence ⟨exciseWrittenRelianceCode x,some true,.exciseWrittenReliance x⟩ = .effect (.exciseWrittenReliance (decidePlan (exciseWrittenReliancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseLicenseWarningCode : ExciseLicenseWarningQuestion → Code
  | .ca30459x6 .. => .ca30459x6
  | .ca60634 .. => .ca60634
  | .ca8276 .. => .ca8276
  | .ca9276 .. => .ca9276

theorem exciseLicenseWarning_every_paragraph (x : ExciseLicenseWarningQuestion) :
    coveredRows (exciseLicenseWarningPlan x) (exciseLicenseWarningCode x).words ∧
    consequence ⟨exciseLicenseWarningCode x,some true,.exciseLicenseWarning x⟩ = .effect (.exciseLicenseWarning (decidePlan (exciseLicenseWarningPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseProcessCode : FranchiseProcessQuestion → Code
  | .ca19179 .. => .ca19179
  | .ca19225 .. => .ca19225
  | .ca21015x5 .. => .ca21015x5

theorem franchiseProcess_every_paragraph (x : FranchiseProcessQuestion) :
    coveredRows (franchiseProcessPlan x) (franchiseProcessCode x).words ∧
    consequence ⟨franchiseProcessCode x,some true,.franchiseProcess x⟩ = .effect (.franchiseProcess (decidePlan (franchiseProcessPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseResidenceCode : FranchiseResidenceQuestion → Code
  | .ca21015x6 .. => .ca21015x6

theorem franchiseResidence_every_paragraph (x : FranchiseResidenceQuestion) :
    coveredRows (franchiseResidencePlan x) (franchiseResidenceCode x).words ∧
    consequence ⟨franchiseResidenceCode x,some true,.franchiseResidence x⟩ = .effect (.franchiseResidence (decidePlan (franchiseResidencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseAdviceAndCostsCode : FranchiseAdviceAndCostsQuestion → Code
  | .ca21012 .. => .ca21012
  | .ca21013 .. => .ca21013

theorem franchiseAdviceAndCosts_every_paragraph (x : FranchiseAdviceAndCostsQuestion) :
    coveredRows (franchiseAdviceAndCostsPlan x) (franchiseAdviceAndCostsCode x).words ∧
    consequence ⟨franchiseAdviceAndCostsCode x,some true,.franchiseAdviceAndCosts x⟩ = .effect (.franchiseAdviceAndCosts (decidePlan (franchiseAdviceAndCostsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseLevyRemediesCode : FranchiseLevyRemediesQuestion → Code
  | .ca21016 .. => .ca21016
  | .ca21017 .. => .ca21017
  | .ca21018 .. => .ca21018
  | .ca21019 .. => .ca21019
  | .ca21020 .. => .ca21020

theorem franchiseLevyRemedies_every_paragraph (x : FranchiseLevyRemediesQuestion) :
    coveredRows (franchiseLevyRemediesPlan x) (franchiseLevyRemediesCode x).words ∧
    consequence ⟨franchiseLevyRemediesCode x,some true,.franchiseLevyRemedies x⟩ = .effect (.franchiseLevyRemedies (decidePlan (franchiseLevyRemediesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseJudicialClaimsCode : FranchiseJudicialClaimsQuestion → Code
  | .ca21021 .. => .ca21021
  | .ca21022 .. => .ca21022
  | .ca21028 .. => .ca21028

theorem franchiseJudicialClaims_every_paragraph (x : FranchiseJudicialClaimsQuestion) :
    coveredRows (franchiseJudicialClaimsPlan x) (franchiseJudicialClaimsCode x).words ∧
    consequence ⟨franchiseJudicialClaimsCode x,some true,.franchiseJudicialClaims x⟩ = .effect (.franchiseJudicialClaims (decidePlan (franchiseJudicialClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseAdjustedRateCode : FranchiseAdjustedRateQuestion → Code
  | .ca19521 .. => .ca19521

theorem franchiseAdjustedRate_every_paragraph (x : FranchiseAdjustedRateQuestion) :
    coveredRows (franchiseAdjustedRatePlan x) (franchiseAdjustedRateCode x).words ∧
    consequence ⟨franchiseAdjustedRateCode x,some true,.franchiseAdjustedRate x⟩ = .effect (.franchiseAdjustedRate (decidePlan (franchiseAdjustedRatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def franchiseRemittanceHistoryCode : FranchiseRemittanceHistoryQuestion → Code
  | .ca19011 .. => .ca19011
  | .ca19011x5 .. => .ca19011x5

theorem franchiseRemittanceHistory_every_paragraph (x : FranchiseRemittanceHistoryQuestion) :
    coveredRows (franchiseRemittanceHistoryPlan x) (franchiseRemittanceHistoryCode x).words ∧
    consequence ⟨franchiseRemittanceHistoryCode x,some true,.franchiseRemittanceHistory x⟩ = .effect (.franchiseRemittanceHistory (decidePlan (franchiseRemittanceHistoryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exciseRemittanceRouteCode : ExciseRemittanceRouteQuestion → Code
  | .ca30192 .. => .ca30192
  | .ca40069 .. => .ca40069
  | .ca43172 .. => .ca43172
  | .ca60252 .. => .ca60252
  | .ca8762 .. => .ca8762
  | .ca45162 .. => .ca45162
  | .ca46162 .. => .ca46162
  | .ca50112x9 .. => .ca50112x9
  | .ca55052 .. => .ca55052
  | .ca32262 .. => .ca32262
  | .ca41062 .. => .ca41062
  | .ca7659x92 .. => .ca7659x92

theorem exciseRemittanceRoute_every_paragraph (x : ExciseRemittanceRouteQuestion) :
    coveredRows (exciseRemittanceRoutePlan x) (exciseRemittanceRouteCode x).words ∧
    consequence ⟨exciseRemittanceRouteCode x,some true,.exciseRemittanceRoute x⟩ = .effect (.exciseRemittanceRoute (decidePlan (exciseRemittanceRoutePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca30459x4 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca30459x4 bankExample)
  | .ca32474 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca32474 bankExample)
  | .ca40214 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca40214 bankExample)
  | .ca41174 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca41174 bankExample)
  | .ca43525 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca43525 bankExample)
  | .ca55335 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca55335 bankExample)
  | .ca60633x1 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca60633x1 bankExample)
  | .ca9274 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca9274 bankExample)
  | .ca45870 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca45870 bankExample)
  | .ca50156x14 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca50156x14 bankExample)
  | .ca46625 => interpretationOf library exciseErrorExpenseCode exciseErrorExpensePlan
      .exciseErrorExpense .exciseErrorExpense exciseErrorExpense_every_paragraph (.ca46625 bankExample)
  | .ca32469 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca32469 dividedHearing)
  | .ca40209 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca40209 dividedHearing)
  | .ca41169 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca41169 dividedHearing)
  | .ca8269 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca8269 dividedHearing)
  | .ca9269 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca9269 dividedHearing)
  | .ca11657 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca11657 dividedHearing)
  | .ca30458x9 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca30458x9 dividedHearing)
  | .ca38708 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca38708 dividedHearing)
  | .ca43520 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca43520 dividedHearing)
  | .ca45865 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca45865 dividedHearing)
  | .ca46620 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca46620 dividedHearing)
  | .ca50156x9 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca50156x9 dividedHearing)
  | .ca55330 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca55330 dividedHearing)
  | .ca60630 => interpretationOf library exciseHearingExpenseCode exciseHearingExpensePlan
      .exciseHearingExpense .exciseHearingExpense exciseHearingExpense_every_paragraph (.ca60630 dividedHearing)
  | .ca32476 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca32476 recklessExample)
  | .ca40216 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca40216 recklessExample)
  | .ca8277 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca8277 recklessExample)
  | .ca9277 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca9277 recklessExample)
  | .ca30459x7 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca30459x7 recklessExample)
  | .ca41176 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca41176 recklessExample)
  | .ca43527 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca43527 recklessExample)
  | .ca45872 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca45872 recklessExample)
  | .ca46627 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca46627 recklessExample)
  | .ca50156x16 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca50156x16 recklessExample)
  | .ca55337 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca55337 recklessExample)
  | .ca60635 => interpretationOf library exciseRecklessInjuryCode exciseRecklessInjuryPlan
      .exciseRecklessInjury .exciseRecklessInjury exciseRecklessInjury_every_paragraph (.ca60635 recklessExample)
  | .ca41172 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca41172 welfareExample)
  | .ca43523 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca43523 welfareExample)
  | .ca9272 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca9272 welfareExample)
  | .ca30459x2 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca30459x2 welfareExample)
  | .ca32472 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca32472 welfareExample)
  | .ca40212 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca40212 welfareExample)
  | .ca45868 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca45868 welfareExample)
  | .ca46623 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca46623 welfareExample)
  | .ca50156x12 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca50156x12 welfareExample)
  | .ca55333 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca55333 welfareExample)
  | .ca60632 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca60632 welfareExample)
  | .ca8272 => interpretationOf library exciseAdvocateReleaseCode exciseAdvocateReleasePlan
      .exciseAdvocateRelease .exciseAdvocateRelease exciseAdvocateRelease_every_paragraph (.ca8272 welfareExample)
  | .ca30283x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca30283x5 staffError)
  | .ca32256x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca32256x5 staffError)
  | .ca43158x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca43158x5 staffError)
  | .ca60212 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca60212 staffError)
  | .ca8878x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca8878x5 staffError)
  | .ca45156x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca45156x5 staffError)
  | .ca50112x4 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca50112x4 staffError)
  | .ca55046 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca55046 staffError)
  | .ca11409 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca11409 staffError)
  | .ca38455 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca38455 staffError)
  | .ca40103x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca40103x5 staffError)
  | .ca41097x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca41097x5 staffError)
  | .ca46157x5 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca46157x5 staffError)
  | .ca7658x1 => interpretationOf library exciseEmployeeDelayCode exciseEmployeeDelayPlan
      .exciseEmployeeDelay .exciseEmployeeDelay exciseEmployeeDelay_every_paragraph (.ca7658x1 staffError)
  | .ca45157 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca45157 paymentAdvice)
  | .ca46158 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca46158 paymentAdvice)
  | .ca50112x5 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca50112x5 paymentAdvice)
  | .ca55045 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca55045 paymentAdvice)
  | .ca32257 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca32257 paymentAdvice)
  | .ca38454 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca38454 paymentAdvice)
  | .ca7657x1 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca7657x1 paymentAdvice)
  | .ca11408 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca11408 paymentAdvice)
  | .ca30284 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca30284 paymentAdvice)
  | .ca40104 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca40104 paymentAdvice)
  | .ca41098 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca41098 paymentAdvice)
  | .ca43159 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca43159 paymentAdvice)
  | .ca60210 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca60210 paymentAdvice)
  | .ca8879 => interpretationOf library exciseWrittenRelianceCode exciseWrittenReliancePlan
      .exciseWrittenReliance .exciseWrittenReliance exciseWrittenReliance_every_paragraph (.ca8879 paymentAdvice)
  | .ca30459x6 => interpretationOf library exciseLicenseWarningCode exciseLicenseWarningPlan
      .exciseLicenseWarning .exciseLicenseWarning exciseLicenseWarning_every_paragraph (.ca30459x6 ⟨"30144",some ⟨2025,1,1⟩,true,⟨2025,3,1⟩⟩)
  | .ca60634 => interpretationOf library exciseLicenseWarningCode exciseLicenseWarningPlan
      .exciseLicenseWarning .exciseLicenseWarning exciseLicenseWarning_every_paragraph (.ca60634 ⟨"60180",some ⟨2025,1,1⟩,true,⟨2025,3,1⟩⟩)
  | .ca8276 => interpretationOf library exciseLicenseWarningCode exciseLicenseWarningPlan
      .exciseLicenseWarning .exciseLicenseWarning exciseLicenseWarning_every_paragraph (.ca8276 ⟨"7507",some ⟨2025,1,1⟩,true,⟨2025,3,1⟩⟩)
  | .ca9276 => interpretationOf library exciseLicenseWarningCode exciseLicenseWarningPlan
      .exciseLicenseWarning .exciseLicenseWarning exciseLicenseWarning_every_paragraph (.ca9276 ⟨"8704",some ⟨2025,1,1⟩,true,⟨2025,3,1⟩⟩)
  | .ca19179 => interpretationOf library franchiseProcessCode franchiseProcessPlan
      .franchiseProcess .franchiseProcess franchiseProcess_every_paragraph (.ca19179 challengedApplication)
  | .ca19225 => interpretationOf library franchiseProcessCode franchiseProcessPlan
      .franchiseProcess .franchiseProcess franchiseProcess_every_paragraph (.ca19225 ⟨initialLevy.record,true,true,true,[],true⟩)
  | .ca21015x5 => interpretationOf library franchiseProcessCode franchiseProcessPlan
      .franchiseProcess .franchiseProcess franchiseProcess_every_paragraph (.ca21015x5 initialLevy)
  | .ca21015x6 => interpretationOf library franchiseResidenceCode franchiseResidencePlan
      .franchiseResidence .franchiseResidence franchiseResidence_every_paragraph (.ca21015x6 formerSpouseCase)
  | .ca21012 => interpretationOf library franchiseAdviceAndCostsCode franchiseAdviceAndCostsPlan
      .franchiseAdviceAndCosts .franchiseAdviceAndCosts franchiseAdviceAndCosts_every_paragraph (.ca21012 stateOpinion)
  | .ca21013 => interpretationOf library franchiseAdviceAndCostsCode franchiseAdviceAndCostsPlan
      .franchiseAdviceAndCosts .franchiseAdviceAndCosts franchiseAdviceAndCosts_every_paragraph (.ca21013 nominalAppeal)
  | .ca21016 => interpretationOf library franchiseLevyRemediesCode franchiseLevyRemediesPlan
      .franchiseLevyRemedies .franchiseLevyRemedies franchiseLevyRemedies_every_paragraph (.ca21016 wageExample)
  | .ca21017 => interpretationOf library franchiseLevyRemediesCode franchiseLevyRemediesPlan
      .franchiseLevyRemedies .franchiseLevyRemedies franchiseLevyRemedies_every_paragraph (.ca21017 (11,⟨true,true,2000,2110⟩))
  | .ca21018 => interpretationOf library franchiseLevyRemediesCode franchiseLevyRemediesPlan
      .franchiseLevyRemedies .franchiseLevyRemedies franchiseLevyRemedies_every_paragraph (.ca21018 olderError)
  | .ca21019 => interpretationOf library franchiseLevyRemediesCode franchiseLevyRemediesPlan
      .franchiseLevyRemedies .franchiseLevyRemedies franchiseLevyRemedies_every_paragraph (.ca21019 lienError)
  | .ca21020 => interpretationOf library franchiseLevyRemediesCode franchiseLevyRemediesPlan
      .franchiseLevyRemedies .franchiseLevyRemedies franchiseLevyRemedies_every_paragraph (.ca21020 (11,⟨"23775",none,true,⟨2025,3,1⟩⟩))
  | .ca21021 => interpretationOf library franchiseJudicialClaimsCode franchiseJudicialClaimsPlan
      .franchiseJudicialClaims .franchiseJudicialClaims franchiseJudicialClaims_every_paragraph (.ca21021 ⟨true,true,true,true,1020,100,2000,9800,15000,[],[nominalCounsel],0,false,none⟩)
  | .ca21022 => interpretationOf library franchiseJudicialClaimsCode franchiseJudicialClaimsPlan
      .franchiseJudicialClaims .franchiseJudicialClaims franchiseJudicialClaims_every_paragraph (.ca21022 professionalCase)
  | .ca21028 => interpretationOf library franchiseJudicialClaimsCode franchiseJudicialClaimsPlan
      .franchiseJudicialClaims .franchiseJudicialClaims franchiseJudicialClaims_every_paragraph (.ca21028 privilegeExample)
  | .ca19521 => interpretationOf library franchiseAdjustedRateCode franchiseAdjustedRatePlan
      .franchiseAdjustedRate .franchiseAdjustedRate franchiseAdjustedRate_every_paragraph (.ca19521 corporateExample)
  | .ca19011 => interpretationOf library franchiseRemittanceHistoryCode franchiseRemittanceHistoryPlan
      .franchiseRemittanceHistory .franchiseRemittanceHistory franchiseRemittanceHistory_every_paragraph (.ca19011 previouslyTriggered)
  | .ca19011x5 => interpretationOf library franchiseRemittanceHistoryCode franchiseRemittanceHistoryPlan
      .franchiseRemittanceHistory .franchiseRemittanceHistory franchiseRemittanceHistory_every_paragraph (.ca19011x5 previouslyTriggered)
  | .ca30192 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca30192 orderedDebit)
  | .ca40069 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca40069 orderedDebit)
  | .ca43172 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca43172 orderedDebit)
  | .ca60252 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca60252 orderedDebit)
  | .ca8762 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca8762 orderedDebit)
  | .ca45162 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca45162 orderedDebit)
  | .ca46162 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca46162 orderedDebit)
  | .ca50112x9 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca50112x9 orderedDebit)
  | .ca55052 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca55052 orderedDebit)
  | .ca32262 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca32262 orderedDebit)
  | .ca41062 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca41062 orderedDebit)
  | .ca7659x92 => interpretationOf library exciseRemittanceRouteCode exciseRemittanceRoutePlan
      .exciseRemittanceRoute .exciseRemittanceRoute exciseRemittanceRoute_every_paragraph (.ca7659x92 orderedDebit)

def catalog : List Code := [
  .ca30459x4, .ca32474, .ca40214, .ca41174, .ca43525,
  .ca55335, .ca60633x1, .ca9274, .ca45870, .ca50156x14,
  .ca46625, .ca32469, .ca40209, .ca41169, .ca8269,
  .ca9269, .ca11657, .ca30458x9, .ca38708, .ca43520,
  .ca45865, .ca46620, .ca50156x9, .ca55330, .ca60630,
  .ca32476, .ca40216, .ca8277, .ca9277, .ca30459x7,
  .ca41176, .ca43527, .ca45872, .ca46627, .ca50156x16,
  .ca55337, .ca60635, .ca41172, .ca43523, .ca9272,
  .ca30459x2, .ca32472, .ca40212, .ca45868, .ca46623,
  .ca50156x12, .ca55333, .ca60632, .ca8272, .ca30283x5,
  .ca32256x5, .ca43158x5, .ca60212, .ca8878x5, .ca45156x5,
  .ca50112x4, .ca55046, .ca11409, .ca38455, .ca40103x5,
  .ca41097x5, .ca46157x5, .ca7658x1, .ca45157, .ca46158,
  .ca50112x5, .ca55045, .ca32257, .ca38454, .ca7657x1,
  .ca11408, .ca30284, .ca40104, .ca41098, .ca43159,
  .ca60210, .ca8879, .ca30459x6, .ca60634, .ca8276,
  .ca9276, .ca19179, .ca19225, .ca21015x5, .ca21015x6,
  .ca21012, .ca21013, .ca21016, .ca21017, .ca21018,
  .ca21019, .ca21020, .ca21021, .ca21022, .ca21028,
  .ca19521, .ca19011, .ca19011x5, .ca30192, .ca40069,
  .ca43172, .ca60252, .ca8762, .ca45162, .ca46162,
  .ca50112x9, .ca55052, .ca32262, .ca41062, .ca7659x92]
end TaxLaw.StateProcedureExciseErrorExpenseLaw
