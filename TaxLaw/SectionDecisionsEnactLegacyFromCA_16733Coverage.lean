import TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Rules
namespace TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Law
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enactLegacyFromCA_16733Code : EnactLegacyFromCA_16733Input → Code
  | .readCA_16733 .. => .readCA_16733
  | .readCA_16734 .. => .readCA_16734
  | .readCA_16751 .. => .readCA_16751
  | .readCA_16752 .. => .readCA_16752
  | .readCA_16760 .. => .readCA_16760
  | .readCA_16761 .. => .readCA_16761
  | .readCA_16821 .. => .readCA_16821
  | .readCA_16852 .. => .readCA_16852
  | .readCA_16862 .. => .readCA_16862
  | .readCA_16870 .. => .readCA_16870
  | .readCA_16890 .. => .readCA_16890
  | .readCA_16903 .. => .readCA_16903
  | .readCA_16904 .. => .readCA_16904
  | .readCA_16911 .. => .readCA_16911

theorem enactLegacyFromCA_16733_every_paragraph (x : EnactLegacyFromCA_16733Input) :
    coveredRows (enactLegacyFromCA_16733Plan x) (enactLegacyFromCA_16733Code x).words ∧
    consequence ⟨enactLegacyFromCA_16733Code x,some true,.enactLegacyFromCA_16733 x⟩ = .effect (.enactLegacyFromCA_16733 (decidePlan (enactLegacyFromCA_16733Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLevyCode : EnactLevyInput → Code
  | .readCA_7237 .. => .readCA_7237
  | .readCA_7283_51 .. => .readCA_7283_51
  | .readCA_7284_13 .. => .readCA_7284_13
  | .readCA_7284_8 .. => .readCA_7284_8
  | .readCA_7287_4 .. => .readCA_7287_4
  | .readCA_7287_8 .. => .readCA_7287_8

theorem enactLevy_every_paragraph (x : EnactLevyInput) :
    coveredRows (enactLevyPlan x) (enactLevyCode x).words ∧
    consequence ⟨enactLevyCode x,some true,.enactLevy x⟩ = .effect (.enactLevy (decidePlan (enactLevyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLevyAuthorityCode : EnactLevyAuthorityInput → Code
  | .readCA_2151 .. => .readCA_2151
  | .readCA_2186 .. => .readCA_2186
  | .readCA_2188_11 .. => .readCA_2188_11
  | .readCA_2191_5 .. => .readCA_2191_5
  | .readCA_2193 .. => .readCA_2193
  | .readCA_2195 .. => .readCA_2195
  | .readCA_2211 .. => .readCA_2211
  | .readCA_2232 .. => .readCA_2232
  | .readCA_2235 .. => .readCA_2235
  | .readCA_2237_5 .. => .readCA_2237_5
  | .readCA_2271_2 .. => .readCA_2271_2
  | .readCA_2192 .. => .readCA_2192

theorem enactLevyAuthority_every_paragraph (x : EnactLevyAuthorityInput) :
    coveredRows (enactLevyAuthorityPlan x) (enactLevyAuthorityCode x).words ∧
    consequence ⟨enactLevyAuthorityCode x,some true,.enactLevyAuthority x⟩ = .effect (.enactLevyAuthority (decidePlan (enactLevyAuthorityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLicenseFeesCode : EnactLicenseFeesInput → Code
  | .readCA_10701 .. => .readCA_10701
  | .readCA_10702 .. => .readCA_10702
  | .readCA_10703 .. => .readCA_10703
  | .readCA_10704 .. => .readCA_10704
  | .readCA_10766 .. => .readCA_10766
  | .readCA_11002 .. => .readCA_11002

theorem enactLicenseFees_every_paragraph (x : EnactLicenseFeesInput) :
    coveredRows (enactLicenseFeesPlan x) (enactLicenseFeesCode x).words ∧
    consequence ⟨enactLicenseFeesCode x,some true,.enactLicenseFees x⟩ = .effect (.enactLicenseFees (decidePlan (enactLicenseFeesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactListedCode : EnactListedInput → Code
  | .readCA_17090 .. => .readCA_17090
  | .readCA_24275 .. => .readCA_24275
  | .readUS_88 .. => .readUS_88

theorem enactListed_every_paragraph (x : EnactListedInput) :
    coveredRows (enactListedPlan x) (enactListedCode x).words ∧
    consequence ⟨enactListedCode x,some true,.enactListed x⟩ = .effect (.enactListed (decidePlan (enactListedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLocalCode : EnactLocalInput → Code
  | .readCA_7202_5 .. => .readCA_7202_5

theorem enactLocal_every_paragraph (x : EnactLocalInput) :
    coveredRows (enactLocalPlan x) (enactLocalCode x).words ∧
    consequence ⟨enactLocalCode x,some true,.enactLocal x⟩ = .effect (.enactLocal (decidePlan (enactLocalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLocalLeviesCode : EnactLocalLeviesInput → Code
  | .readCA_11102 .. => .readCA_11102
  | .readCA_11160 .. => .readCA_11160
  | .readCA_11901 .. => .readCA_11901
  | .readCA_11903 .. => .readCA_11903
  | .readCA_11921 .. => .readCA_11921
  | .readCA_11926 .. => .readCA_11926

theorem enactLocalLevies_every_paragraph (x : EnactLocalLeviesInput) :
    coveredRows (enactLocalLeviesPlan x) (enactLocalLeviesCode x).words ∧
    consequence ⟨enactLocalLeviesCode x,some true,.enactLocalLevies x⟩ = .effect (.enactLocalLevies (decidePlan (enactLocalLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactLossCode : EnactLossInput → Code
  | .readCA_17276_22 .. => .readCA_17276_22
  | .readCA_24416_22 .. => .readCA_24416_22

theorem enactLoss_every_paragraph (x : EnactLossInput) :
    coveredRows (enactLossPlan x) (enactLossCode x).words ∧
    consequence ⟨enactLossCode x,some true,.enactLoss x⟩ = .effect (.enactLoss (decidePlan (enactLossPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMachineCode : EnactMachineInput → Code
  | .readCA_24352 .. => .readCA_24352

theorem enactMachine_every_paragraph (x : EnactMachineInput) :
    coveredRows (enactMachinePlan x) (enactMachineCode x).words ∧
    consequence ⟨enactMachineCode x,some true,.enactMachine x⟩ = .effect (.enactMachine (decidePlan (enactMachinePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMandatedCode : EnactMandatedInput → Code
  | .readCA_61040 .. => .readCA_61040

theorem enactMandated_every_paragraph (x : EnactMandatedInput) :
    coveredRows (enactMandatedPlan x) (enactMandatedCode x).words ∧
    consequence ⟨enactMandatedCode x,some true,.enactMandated x⟩ = .effect (.enactMandated (decidePlan (enactMandatedPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMarketsCode : EnactMarketsInput → Code
  | .readUS_1241 .. => .readUS_1241

theorem enactMarkets_every_paragraph (x : EnactMarketsInput) :
    coveredRows (enactMarketsPlan x) (enactMarketsCode x).words ∧
    consequence ⟨enactMarketsCode x,some true,.enactMarkets x⟩ = .effect (.enactMarkets (decidePlan (enactMarketsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMedicalCode : EnactMedicalInput → Code
  | .readCA_17241 .. => .readCA_17241
  | .readCA_24343_3 .. => .readCA_24343_3

theorem enactMedical_every_paragraph (x : EnactMedicalInput) :
    coveredRows (enactMedicalPlan x) (enactMedicalCode x).words ∧
    consequence ⟨enactMedicalCode x,some true,.enactMedical x⟩ = .effect (.enactMedical (decidePlan (enactMedicalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMerchantsCode : EnactMerchantsInput → Code
  | .readCA_6480_3 .. => .readCA_6480_3
  | .readCA_6592_5 .. => .readCA_6592_5

theorem enactMerchants_every_paragraph (x : EnactMerchantsInput) :
    coveredRows (enactMerchantsPlan x) (enactMerchantsCode x).words ∧
    consequence ⟨enactMerchantsCode x,some true,.enactMerchants x⟩ = .effect (.enactMerchants (decidePlan (enactMerchantsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMultistateCode : EnactMultistateInput → Code
  | .readCA_25101_15 .. => .readCA_25101_15
  | .readCA_25101_1 .. => .readCA_25101_1
  | .readCA_25121 .. => .readCA_25121
  | .readCA_25122 .. => .readCA_25122
  | .readCA_25123 .. => .readCA_25123
  | .readCA_25128_7 .. => .readCA_25128_7
  | .readCA_25132 .. => .readCA_25132
  | .readCA_25134 .. => .readCA_25134

theorem enactMultistate_every_paragraph (x : EnactMultistateInput) :
    coveredRows (enactMultistatePlan x) (enactMultistateCode x).words ∧
    consequence ⟨enactMultistateCode x,some true,.enactMultistate x⟩ = .effect (.enactMultistate (decidePlan (enactMultistatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactMutualCode : EnactMutualInput → Code
  | .readCA_17141 .. => .readCA_17141
  | .readCA_17143 .. => .readCA_17143

theorem enactMutual_every_paragraph (x : EnactMutualInput) :
    coveredRows (enactMutualPlan x) (enactMutualCode x).words ∧
    consequence ⟨enactMutualCode x,some true,.enactMutual x⟩ = .effect (.enactMutual (decidePlan (enactMutualPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactNonDomesticCode : EnactNonDomesticInput → Code
  | .readCA_24325 .. => .readCA_24325

theorem enactNonDomestic_every_paragraph (x : EnactNonDomesticInput) :
    coveredRows (enactNonDomesticPlan x) (enactNonDomesticCode x).words ∧
    consequence ⟨enactNonDomesticCode x,some true,.enactNonDomestic x⟩ = .effect (.enactNonDomestic (decidePlan (enactNonDomesticPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactOverheadCode : EnactOverheadInput → Code
  | .readCA_24426 .. => .readCA_24426
  | .readCA_24430 .. => .readCA_24430
  | .readUS_266 .. => .readUS_266

theorem enactOverhead_every_paragraph (x : EnactOverheadInput) :
    coveredRows (enactOverheadPlan x) (enactOverheadCode x).words ∧
    consequence ⟨enactOverheadCode x,some true,.enactOverhead x⟩ = .effect (.enactOverhead (decidePlan (enactOverheadPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactOwnerRedemptionCode : EnactOwnerRedemptionInput → Code
  | .readCA_4105_1 .. => .readCA_4105_1
  | .readCA_4105 .. => .readCA_4105
  | .readCA_4110 .. => .readCA_4110
  | .readCA_4158 .. => .readCA_4158
  | .readCA_4222 .. => .readCA_4222
  | .readCA_4223 .. => .readCA_4223

theorem enactOwnerRedemption_every_paragraph (x : EnactOwnerRedemptionInput) :
    coveredRows (enactOwnerRedemptionPlan x) (enactOwnerRedemptionCode x).words ∧
    consequence ⟨enactOwnerRedemptionCode x,some true,.enactOwnerRedemption x⟩ = .effect (.enactOwnerRedemption (decidePlan (enactOwnerRedemptionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactParcelCode : EnactParcelInput → Code
  | .readCA_102 .. => .readCA_102
  | .readCA_108 .. => .readCA_108
  | .readCA_128 .. => .readCA_128
  | .readCA_169 .. => .readCA_169
  | .readCA_194_8 .. => .readCA_194_8
  | .readCA_194_9 .. => .readCA_194_9
  | .readCA_195 .. => .readCA_195
  | .readCA_219 .. => .readCA_219

theorem enactParcel_every_paragraph (x : EnactParcelInput) :
    coveredRows (enactParcelPlan x) (enactParcelCode x).words ∧
    consequence ⟨enactParcelCode x,some true,.enactParcel x⟩ = .effect (.enactParcel (decidePlan (enactParcelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactParcelClaimsCode : EnactParcelClaimsInput → Code
  | .readCA_252_1 .. => .readCA_252_1
  | .readCA_254_2 .. => .readCA_254_2
  | .readCA_254 .. => .readCA_254
  | .readCA_259_11 .. => .readCA_259_11
  | .readCA_259_5 .. => .readCA_259_5
  | .readCA_259_7 .. => .readCA_259_7
  | .readCA_259_8 .. => .readCA_259_8
  | .readCA_259_9 .. => .readCA_259_9
  | .readCA_259 .. => .readCA_259
  | .readCA_275_5 .. => .readCA_275_5
  | .readCA_276_5 .. => .readCA_276_5
  | .readCA_280 .. => .readCA_280
  | .readCA_281 .. => .readCA_281
  | .readCA_282_5 .. => .readCA_282_5
  | .readCA_283 .. => .readCA_283
  | .readCA_284 .. => .readCA_284
  | .readCA_286 .. => .readCA_286
  | .readCA_255_3 .. => .readCA_255_3
  | .readCA_255_6 .. => .readCA_255_6
  | .readCA_255_7 .. => .readCA_255_7

theorem enactParcelClaims_every_paragraph (x : EnactParcelClaimsInput) :
    coveredRows (enactParcelClaimsPlan x) (enactParcelClaimsCode x).words ∧
    consequence ⟨enactParcelClaimsCode x,some true,.enactParcelClaims x⟩ = .effect (.enactParcelClaims (decidePlan (enactParcelClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactParcelRefundCode : EnactParcelRefundInput → Code
  | .readCA_5140 .. => .readCA_5140

theorem enactParcelRefund_every_paragraph (x : EnactParcelRefundInput) :
    coveredRows (enactParcelRefundPlan x) (enactParcelRefundCode x).words ∧
    consequence ⟨enactParcelRefundCode x,some true,.enactParcelRefund x⟩ = .effect (.enactParcelRefund (decidePlan (enactParcelRefundPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactPassiveCode : EnactPassiveInput → Code
  | .readCA_24691 .. => .readCA_24691

theorem enactPassive_every_paragraph (x : EnactPassiveInput) :
    coveredRows (enactPassivePlan x) (enactPassiveCode x).words ∧
    consequence ⟨enactPassiveCode x,some true,.enactPassive x⟩ = .effect (.enactPassive (decidePlan (enactPassivePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactPatronCode : EnactPatronInput → Code
  | .readCA_24401 .. => .readCA_24401
  | .readCA_24403 .. => .readCA_24403

theorem enactPatron_every_paragraph (x : EnactPatronInput) :
    coveredRows (enactPatronPlan x) (enactPatronCode x).words ∧
    consequence ⟨enactPatronCode x,some true,.enactPatron x⟩ = .effect (.enactPatron (decidePlan (enactPatronPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactPayrollCode : EnactPayrollInput → Code
  | .readUS_6674 .. => .readUS_6674
  | .readUS_7204 .. => .readUS_7204

theorem enactPayroll_every_paragraph (x : EnactPayrollInput) :
    coveredRows (enactPayrollPlan x) (enactPayrollCode x).words ∧
    consequence ⟨enactPayrollCode x,some true,.enactPayroll x⟩ = .effect (.enactPayroll (decidePlan (enactPayrollPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactPensionCode : EnactPensionInput → Code
  | .readCA_17506 .. => .readCA_17506
  | .readCA_17508 .. => .readCA_17508

theorem enactPension_every_paragraph (x : EnactPensionInput) :
    coveredRows (enactPensionPlan x) (enactPensionCode x).words ∧
    consequence ⟨enactPensionCode x,some true,.enactPension x⟩ = .effect (.enactPension (decidePlan (enactPensionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactPermitsCode : EnactPermitsInput → Code
  | .readCA_6073_1 .. => .readCA_6073_1
  | .readCA_6158 .. => .readCA_6158
  | .readCA_6168 .. => .readCA_6168

theorem enactPermits_every_paragraph (x : EnactPermitsInput) :
    coveredRows (enactPermitsPlan x) (enactPermitsCode x).words ∧
    consequence ⟨enactPermitsCode x,some true,.enactPermits x⟩ = .effect (.enactPermits (decidePlan (enactPermitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enactPersonalCreditCode : EnactPersonalCreditInput → Code
  | .readCA_17056 .. => .readCA_17056

theorem enactPersonalCredit_every_paragraph (x : EnactPersonalCreditInput) :
    coveredRows (enactPersonalCreditPlan x) (enactPersonalCreditCode x).words ∧
    consequence ⟨enactPersonalCreditCode x,some true,.enactPersonalCredit x⟩ = .effect (.enactPersonalCredit (decidePlan (enactPersonalCreditPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .readCA_16733 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16733 ((⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, none, false, none, none, ⟨2025, 5, 15⟩, 125, 125⟩, (125, 125))))
  | .readCA_16734 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16734 (⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, true, true, 125⟩))
  | .readCA_16751 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16751 ((.distribution, ⟨2025, 5, 15⟩)))
  | .readCA_16752 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16752 ((⟨⟨2025, 5, 15⟩, true, true, ⟨2025, 5, 15⟩, none, 125⟩, 125)))
  | .readCA_16760 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16760 ((125, (.cons ⟨92, 500, true⟩ []))))
  | .readCA_16761 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16761 ((125, (125, (125, 125)))))
  | .readCA_16821 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16821 ((true, (true, true))))
  | .readCA_16852 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph ((let (x1,x2,x3) : TaxLaw.Legacy.Standing × TaxLaw.Date × Nat := (.payor, (⟨2025, 5, 15⟩, 125)); .readCA_16852 x1 x2 x3))
  | .readCA_16862 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16862 ((⟨⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩, (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), (.some ⟨2025, 5, 15⟩), 125, true, true⟩, true)))
  | .readCA_16870 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16870 ((125, (.cons ⟨92, 500, true⟩ []))))
  | .readCA_16890 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16890 ((.retrial, (true, false))))
  | .readCA_16903 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16903 ((true, true)))
  | .readCA_16904 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16904 ((true, true)))
  | .readCA_16911 => interpretationOf library enactLegacyFromCA_16733Code enactLegacyFromCA_16733Plan
      .enactLegacyFromCA_16733 .enactLegacyFromCA_16733 enactLegacyFromCA_16733_every_paragraph (.readCA_16911 (⟨true, true, true, true, true, true⟩))
  | .readCA_7237 => interpretationOf library enactLevyCode enactLevyPlan
      .enactLevy .enactLevy enactLevy_every_paragraph (.readCA_7237 (.unit))
  | .readCA_7283_51 => interpretationOf library enactLevyCode enactLevyPlan
      .enactLevy .enactLevy enactLevy_every_paragraph (.readCA_7283_51 ((⟨2025, 5, 15⟩, (false, true))))
  | .readCA_7284_13 => interpretationOf library enactLevyCode enactLevyPlan
      .enactLevy .enactLevy enactLevy_every_paragraph (.readCA_7284_13 (.unit))
  | .readCA_7284_8 => interpretationOf library enactLevyCode enactLevyPlan
      .enactLevy .enactLevy enactLevy_every_paragraph (.readCA_7284_8 (.unit))
  | .readCA_7287_4 => interpretationOf library enactLevyCode enactLevyPlan
      .enactLevy .enactLevy enactLevy_every_paragraph (.readCA_7287_4 ((.paintCan, 1)))
  | .readCA_7287_8 => interpretationOf library enactLevyCode enactLevyPlan
      .enactLevy .enactLevy enactLevy_every_paragraph (.readCA_7287_8 (.unit))
  | .readCA_2151 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2151 (true))
  | .readCA_2186 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2186 (true))
  | .readCA_2188_11 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2188_11 (true))
  | .readCA_2191_5 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2191_5 (true))
  | .readCA_2193 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2193 (true))
  | .readCA_2195 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph ((let (x1,x2,x3,x4) : Bool × Bool × TaxLaw.Secured.Moment × TaxLaw.Secured.Moment := (true, (true, (⟨⟨2025, 5, 15⟩, 125⟩, ⟨⟨2025, 5, 15⟩, 125⟩))); .readCA_2195 x1 x2 x3 x4))
  | .readCA_2211 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph ((let (x1,x2) : TaxLaw.LevyAuthority.LocalKind × Bool := (.city, true); .readCA_2211 x1 x2))
  | .readCA_2232 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2232 (true))
  | .readCA_2235 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2235 (true))
  | .readCA_2237_5 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph ((let (x1,x2,x3) : Nat × Bool × List TaxLaw.LevyAuthority.DebtRate := (125, (true, (.cons ⟨⟨2025, 5, 15⟩, true, true, 125, 125, 2025⟩ []))); .readCA_2237_5 x1 x2 x3))
  | .readCA_2271_2 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph (.readCA_2271_2 (true))
  | .readCA_2192 => interpretationOf library enactLevyAuthorityCode enactLevyAuthorityPlan
      .enactLevyAuthority .enactLevyAuthority enactLevyAuthority_every_paragraph ((let (x1,x2) : Option TaxLaw.Secured.Moment × Nat := (none, 125); .readCA_2192 x1 x2))
  | .readCA_10701 => interpretationOf library enactLicenseFeesCode enactLicenseFeesPlan
      .enactLicenseFees .enactLicenseFees enactLicenseFees_every_paragraph (.readCA_10701 (true))
  | .readCA_10702 => interpretationOf library enactLicenseFeesCode enactLicenseFeesPlan
      .enactLicenseFees .enactLicenseFees enactLicenseFees_every_paragraph (.readCA_10702 (true))
  | .readCA_10703 => interpretationOf library enactLicenseFeesCode enactLicenseFeesPlan
      .enactLicenseFees .enactLicenseFees enactLicenseFees_every_paragraph (.readCA_10703 (true))
  | .readCA_10704 => interpretationOf library enactLicenseFeesCode enactLicenseFeesPlan
      .enactLicenseFees .enactLicenseFees enactLicenseFees_every_paragraph (.readCA_10704 (true))
  | .readCA_10766 => interpretationOf library enactLicenseFeesCode enactLicenseFeesPlan
      .enactLicenseFees .enactLicenseFees enactLicenseFees_every_paragraph (.readCA_10766 (true))
  | .readCA_11002 => interpretationOf library enactLicenseFeesCode enactLicenseFeesPlan
      .enactLicenseFees .enactLicenseFees enactLicenseFees_every_paragraph (.readCA_11002 (true))
  | .readCA_17090 => interpretationOf library enactListedCode enactListedPlan
      .enactListed .enactListed enactListed_every_paragraph (.readCA_17090 ((125, 125)))
  | .readCA_24275 => interpretationOf library enactListedCode enactListedPlan
      .enactListed .enactListed enactListed_every_paragraph (.readCA_24275 ((true, 125)))
  | .readUS_88 => interpretationOf library enactListedCode enactListedPlan
      .enactListed .enactListed enactListed_every_paragraph (.readUS_88 ((true, 125)))
  | .readCA_7202_5 => interpretationOf library enactLocalCode enactLocalPlan
      .enactLocal .enactLocal enactLocal_every_paragraph (.readCA_7202_5 ((true, (125, 125))))
  | .readCA_11102 => interpretationOf library enactLocalLeviesCode enactLocalLeviesPlan
      .enactLocalLevies .enactLocalLevies enactLocalLevies_every_paragraph (.readCA_11102 (true))
  | .readCA_11160 => interpretationOf library enactLocalLeviesCode enactLocalLeviesPlan
      .enactLocalLevies .enactLocalLevies enactLocalLevies_every_paragraph (.readCA_11160 (true))
  | .readCA_11901 => interpretationOf library enactLocalLeviesCode enactLocalLeviesPlan
      .enactLocalLevies .enactLocalLevies enactLocalLevies_every_paragraph (.readCA_11901 (true))
  | .readCA_11903 => interpretationOf library enactLocalLeviesCode enactLocalLeviesPlan
      .enactLocalLevies .enactLocalLevies enactLocalLevies_every_paragraph (.readCA_11903 (true))
  | .readCA_11921 => interpretationOf library enactLocalLeviesCode enactLocalLeviesPlan
      .enactLocalLevies .enactLocalLevies enactLocalLevies_every_paragraph (.readCA_11921 (true))
  | .readCA_11926 => interpretationOf library enactLocalLeviesCode enactLocalLeviesPlan
      .enactLocalLevies .enactLocalLevies enactLocalLevies_every_paragraph ((let (x1,x2) : TaxLaw.LocalLevies.Foreclosure × Nat := (⟨true, true, 125, 125, 125⟩, 125); .readCA_11926 x1 x2))
  | .readCA_17276_22 => interpretationOf library enactLossCode enactLossPlan
      .enactLoss .enactLoss enactLoss_every_paragraph (.readCA_17276_22 ((false, 2025)))
  | .readCA_24416_22 => interpretationOf library enactLossCode enactLossPlan
      .enactLoss .enactLoss enactLoss_every_paragraph (.readCA_24416_22 ((true, 20250101)))
  | .readCA_24352 => interpretationOf library enactMachineCode enactMachinePlan
      .enactMachine .enactMachine enactMachine_every_paragraph (.readCA_24352 ((true, false)))
  | .readCA_61040 => interpretationOf library enactMandatedCode enactMandatedPlan
      .enactMandated .enactMandated enactMandated_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_61040 x1 x2))
  | .readUS_1241 => interpretationOf library enactMarketsCode enactMarketsPlan
      .enactMarkets .enactMarkets enactMarkets_every_paragraph (.readUS_1241 ((.lessee, 125)))
  | .readCA_17241 => interpretationOf library enactMedicalCode enactMedicalPlan
      .enactMedical .enactMedical enactMedical_every_paragraph (.readCA_17241 ((125, (125, 125))))
  | .readCA_24343_3 => interpretationOf library enactMedicalCode enactMedicalPlan
      .enactMedical .enactMedical enactMedical_every_paragraph (.readCA_24343_3 ((true, ⟨2025, 5, 15⟩)))
  | .readCA_6480_3 => interpretationOf library enactMerchantsCode enactMerchantsPlan
      .enactMerchants .enactMerchants enactMerchants_every_paragraph (.readCA_6480_3 ((⟨.motorExAviation, true, true, true, true, false, true⟩, (⟨2025, 5, 15⟩, 125))))
  | .readCA_6592_5 => interpretationOf library enactMerchantsCode enactMerchantsPlan
      .enactMerchants .enactMerchants enactMerchants_every_paragraph (.readCA_6592_5 ((true, (125, (.cons 125 [])))))
  | .readCA_25101_15 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25101_15 ((125, (true, true))))
  | .readCA_25101_1 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25101_1 (125))
  | .readCA_25121 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25121 ((true, true)))
  | .readCA_25122 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25122 ((.netIncome, true)))
  | .readCA_25123 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25123 ((false, (.realRent false))))
  | .readCA_25128_7 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25128_7 ((2025, (⟨2025, 2025, 2025, 2025⟩, (2025, ⟨2025, 2025⟩)))))
  | .readCA_25132 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25132 ((.cons ⟨125, true, true, true, .here, .here, true⟩ [])))
  | .readCA_25134 => interpretationOf library enactMultistateCode enactMultistatePlan
      .enactMultistate .enactMultistate enactMultistate_every_paragraph (.readCA_25134 ((.cons ⟨125, 82000, (.goods true true true true), true⟩ [])))
  | .readCA_17141 => interpretationOf library enactMutualCode enactMutualPlan
      .enactMutual .enactMutual enactMutual_every_paragraph (.readCA_17141 ((true, 125)))
  | .readCA_17143 => interpretationOf library enactMutualCode enactMutualPlan
      .enactMutual .enactMutual enactMutual_every_paragraph (.readCA_17143 (103))
  | .readCA_24325 => interpretationOf library enactNonDomesticCode enactNonDomesticPlan
      .enactNonDomestic .enactNonDomestic enactNonDomestic_every_paragraph (.readCA_24325 ((20251231, ⟨true, true, false, false, false, false, false, false, true, true, 20251231, 20251231, 500, false⟩)))
  | .readCA_24426 => interpretationOf library enactOverheadCode enactOverheadPlan
      .enactOverhead .enactOverhead enactOverhead_every_paragraph (.readCA_24426 ((true, (true, 125))))
  | .readCA_24430 => interpretationOf library enactOverheadCode enactOverheadPlan
      .enactOverhead .enactOverhead enactOverhead_every_paragraph (.readCA_24430 ((true, (.hospitality ⟨true, true, 125, 125, true, true, true, false⟩))))
  | .readUS_266 => interpretationOf library enactOverheadCode enactOverheadPlan
      .enactOverhead .enactOverhead enactOverhead_every_paragraph (.readUS_266 ((true, (true, 125))))
  | .readCA_4105_1 => interpretationOf library enactOwnerRedemptionCode enactOwnerRedemptionPlan
      .enactOwnerRedemption .enactOwnerRedemption enactOwnerRedemption_every_paragraph (.readCA_4105_1 (true))
  | .readCA_4105 => interpretationOf library enactOwnerRedemptionCode enactOwnerRedemptionPlan
      .enactOwnerRedemption .enactOwnerRedemption enactOwnerRedemption_every_paragraph (.readCA_4105 (true))
  | .readCA_4110 => interpretationOf library enactOwnerRedemptionCode enactOwnerRedemptionPlan
      .enactOwnerRedemption .enactOwnerRedemption enactOwnerRedemption_every_paragraph (.readCA_4110 (true))
  | .readCA_4158 => interpretationOf library enactOwnerRedemptionCode enactOwnerRedemptionPlan
      .enactOwnerRedemption .enactOwnerRedemption enactOwnerRedemption_every_paragraph (.readCA_4158 ({ years := [{ applicableParcelRateTax := 240000, certifiedSpecialLien := 10000, supplementalValueShown4154 := true, wholePersonalAndPossessoryTax := 200000, parcelValue := 1, valueWithoutPossessoryImprovementsAndPersonalty := 4, wholeTaxesAndLiens := 1000000, delinquentPenalties := 100000, costs := 2000, monthsCharged := 12 }], perParcelFee := 1500, backPaidOnWhole := 100000, rightDatesValuationsAndOrdinarySection4103RatesVerified := true }))
  | .readCA_4222 => interpretationOf library enactOwnerRedemptionCode enactOwnerRedemptionPlan
      .enactOwnerRedemption .enactOwnerRedemption enactOwnerRedemption_every_paragraph ((let (x1,x2,x3,x4,x5,x6) : Bool × Bool × Bool × TaxLaw.OwnerRedemption.Moment × TaxLaw.OwnerRedemption.Moment × TaxLaw.OwnerRedemption.Moment := (true, (true, (true, (⟨⟨2025, 5, 15⟩, 125⟩, (⟨⟨2025, 5, 15⟩, 125⟩, ⟨⟨2025, 5, 15⟩, 125⟩))))); .readCA_4222 x1 x2 x3 x4 x5 x6))
  | .readCA_4223 => interpretationOf library enactOwnerRedemptionCode enactOwnerRedemptionPlan
      .enactOwnerRedemption .enactOwnerRedemption enactOwnerRedemption_every_paragraph (.readCA_4223 (true))
  | .readCA_102 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_102 (.unit))
  | .readCA_108 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_108 (true))
  | .readCA_128 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_128 (true))
  | .readCA_169 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_169 (.unit))
  | .readCA_194_8 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_194_8 (.unit))
  | .readCA_194_9 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph ((let (x1,x2,x3,x4,x5) : TaxLaw.Parcel.Damaged × TaxLaw.Parcel.Deferral × Bool × TaxLaw.Date × TaxLaw.Date := (⟨true, true, true, ⟨2025, 5, 15⟩, 125, 30⟩, (⟨true, true, (.some ⟨2025, 5, 15⟩), true, (.approved ⟨2025, 5, 15⟩)⟩, (true, (⟨2025, 5, 15⟩, ⟨2025, 5, 15⟩)))); .readCA_194_9 x1 x2 x3 x4 x5))
  | .readCA_195 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_195 (.unit))
  | .readCA_219 => interpretationOf library enactParcelCode enactParcelPlan
      .enactParcel .enactParcel enactParcel_every_paragraph (.readCA_219 ((2025, ⟨false, true, false, false, false, false, false, false⟩)))
  | .readCA_252_1 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_252_1 (true))
  | .readCA_254_2 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_254_2 x1 x2))
  | .readCA_254 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph ((let (x1,x2) : TaxLaw.ParcelClaims.Affidavit × Bool := (.church, true); .readCA_254 x1 x2))
  | .readCA_259_11 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_259_11 ((true, (.cons .solelyWorshipBuildingAndEquipment []))))
  | .readCA_259_5 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_259_5 ((true, (.cons .solelyWorshipBuildingAndEquipment []))))
  | .readCA_259_7 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_259_7 ((true, (.cons .solelyWorshipBuildingAndEquipment []))))
  | .readCA_259_8 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_259_8 ((true, (.cons .solelyWorshipBuildingAndEquipment []))))
  | .readCA_259_9 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_259_9 ((true, (.cons .solelyWorshipBuildingAndEquipment []))))
  | .readCA_259 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_259 ((true, (.cons .solelyWorshipBuildingAndEquipment []))))
  | .readCA_275_5 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_275_5 ((⟨2025, 5, 15⟩, (true, 125))))
  | .readCA_276_5 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_276_5 ((⟨2025, 5, 15⟩, (true, 125))))
  | .readCA_280 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_280 (⟨⟨(.some ⟨2000, 4, 28⟩), (.some ⟨2027, 7, 1⟩), ⟨2024, 9, 1⟩⟩, true, true, true, true, true, true, (.some ⟨1980, 7, 8⟩), true⟩))
  | .readCA_281 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_281 (⟨⟨(.some ⟨2000, 4, 28⟩), (.some ⟨2027, 7, 1⟩), ⟨2024, 9, 1⟩⟩, true, true, true, true, true, true, (.some ⟨1980, 7, 8⟩), true⟩))
  | .readCA_282_5 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_282_5 (⟨⟨(.some ⟨2020, 1, 3⟩), none, ⟨2025, 1, 16⟩⟩, true, false, true, true, false, false, none, false⟩))
  | .readCA_283 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_283 (⟨⟨none, none, ⟨2025, 5, 15⟩⟩, true, true, true, true, true, true, none, true⟩))
  | .readCA_284 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_284 ((⟨⟨(.some ⟨2000, 4, 28⟩), (.some ⟨2027, 7, 1⟩), ⟨2024, 9, 1⟩⟩, true, true, true, true, true, true, (.some ⟨1980, 7, 8⟩), true⟩, true)))
  | .readCA_286 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_286 (true))
  | .readCA_255_3 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph ((let (x1,x2) : Bool × Bool := (true, true); .readCA_255_3 x1 x2))
  | .readCA_255_6 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_255_6 (true))
  | .readCA_255_7 => interpretationOf library enactParcelClaimsCode enactParcelClaimsPlan
      .enactParcelClaims .enactParcelClaims enactParcelClaims_every_paragraph (.readCA_255_7 (true))
  | .readCA_5140 => interpretationOf library enactParcelRefundCode enactParcelRefundPlan
      .enactParcelRefund .enactParcelRefund enactParcelRefund_every_paragraph (.readCA_5140 (⟨⟨2025, 5, 15⟩, (.ordinary ⟨2025, 5, 15⟩), ⟨2025, 5, 15⟩, true, true, true, true, .full, ⟨2025, 5, 15⟩, none, true, false, true⟩))
  | .readCA_24691 => interpretationOf library enactPassiveCode enactPassivePlan
      .enactPassive .enactPassive enactPassive_every_paragraph (.readCA_24691 (⟨(.company true true false), true, true, true, ⟨true, true, true, 125, 125, 125, true, true⟩, ⟨125, none, 125, 125, 125, 125, 125, (.cons ⟨125, true, true, true, true, ⟨true, true, true, true, true, true⟩, 125, 3, true, true, 125⟩ []), true, 125, 125, 125⟩⟩))
  | .readCA_24401 => interpretationOf library enactPatronCode enactPatronPlan
      .enactPatron .enactPatron enactPatron_every_paragraph (.readCA_24401 ((125, 125)))
  | .readCA_24403 => interpretationOf library enactPatronCode enactPatronPlan
      .enactPatron .enactPatron enactPatron_every_paragraph (.readCA_24403 ((true, 125)))
  | .readUS_6674 => interpretationOf library enactPayrollCode enactPayrollPlan
      .enactPayroll .enactPayroll enactPayroll_every_paragraph (.readUS_6674 (⟨true, true, true, true, 125⟩))
  | .readUS_7204 => interpretationOf library enactPayrollCode enactPayrollPlan
      .enactPayroll .enactPayroll enactPayroll_every_paragraph (.readUS_7204 (⟨true, true, true, true, 125⟩))
  | .readCA_17506 => interpretationOf library enactPensionCode enactPensionPlan
      .enactPension .enactPension enactPension_every_paragraph (.readCA_17506 (⟨1983, 1983, 1983, 1983⟩))
  | .readCA_17508 => interpretationOf library enactPensionCode enactPensionPlan
      .enactPension .enactPension enactPension_every_paragraph (.readCA_17508 ((true, (.cons 125 []))))
  | .readCA_6073_1 => interpretationOf library enactPermitsCode enactPermitsPlan
      .enactPermits .enactPermits enactPermits_every_paragraph (.readCA_6073_1 ((true, (true, true))))
  | .readCA_6158 => interpretationOf library enactPermitsCode enactPermitsPlan
      .enactPermits .enactPermits enactPermits_every_paragraph (.readCA_6158 ((.stateDSS, ⟨125, true, true, true, true, true, true⟩)))
  | .readCA_6168 => interpretationOf library enactPermitsCode enactPermitsPlan
      .enactPermits .enactPermits enactPermits_every_paragraph (.readCA_6168 ((125, (125, 125))))
  | .readCA_17056 => interpretationOf library enactPersonalCreditCode enactPersonalCreditPlan
      .enactPersonalCredit .enactPersonalCredit enactPersonalCredit_every_paragraph (.readCA_17056 ((true, (.ordinary ⟨⟨2025, 5, 15⟩, none, (.cons ⟨125, ⟨2025, 5, 15⟩, .sonDaughter, 125, 125, 125, 82000, 125, 125, .employmentSSN, 5, true, true, true, .uncontested, none⟩ []), true, .unmarried, ⟨125, 125⟩, none, .noException, none⟩ ⟨.single, ⟨30, true⟩, none, (.cons ⟨30, true, true, true, 5⟩ []), true, 125, 125, 82000, 82000, 125, 125, 125, 125, 125, 125, 125, 125, 125, 82000, 125, 125, true, 125, 125, 125, 125, 125, 125, 125, 30, 125, 125, 125, (.cons 125 []), 125, 125, 125⟩ ⟨.resident, ⟨125, 30, 125, 125, 125, 125, 125, 30, 125, 125⟩, true, ⟨125, 125, 125, 125, 125, 125⟩, ⟨125, none, 125, 125, none⟩, ⟨none, none, .noClaim, .noClaim, true, (.cons 125 []), 125, 125, 125, 125, (.cons ⟨125, 125, 125, 125⟩ []), 125, 125, 125⟩, none, (.cons 125 []), ⟨125, 125, 125, 125⟩, 125, 125⟩))))

def catalog : List Code := [
  .readCA_16733, .readCA_16734, .readCA_16751, .readCA_16752, .readCA_16760,
  .readCA_16761, .readCA_16821, .readCA_16852, .readCA_16862, .readCA_16870,
  .readCA_16890, .readCA_16903, .readCA_16904, .readCA_16911, .readCA_7237,
  .readCA_7283_51, .readCA_7284_13, .readCA_7284_8, .readCA_7287_4, .readCA_7287_8,
  .readCA_2151, .readCA_2186, .readCA_2188_11, .readCA_2191_5, .readCA_2193,
  .readCA_2195, .readCA_2211, .readCA_2232, .readCA_2235, .readCA_2237_5,
  .readCA_2271_2, .readCA_2192, .readCA_10701, .readCA_10702, .readCA_10703,
  .readCA_10704, .readCA_10766, .readCA_11002, .readCA_17090, .readCA_24275,
  .readUS_88, .readCA_7202_5, .readCA_11102, .readCA_11160, .readCA_11901,
  .readCA_11903, .readCA_11921, .readCA_11926, .readCA_17276_22, .readCA_24416_22,
  .readCA_24352, .readCA_61040, .readUS_1241, .readCA_17241, .readCA_24343_3,
  .readCA_6480_3, .readCA_6592_5, .readCA_25101_15, .readCA_25101_1, .readCA_25121,
  .readCA_25122, .readCA_25123, .readCA_25128_7, .readCA_25132, .readCA_25134,
  .readCA_17141, .readCA_17143, .readCA_24325, .readCA_24426, .readCA_24430,
  .readUS_266, .readCA_4105_1, .readCA_4105, .readCA_4110, .readCA_4158,
  .readCA_4222, .readCA_4223, .readCA_102, .readCA_108, .readCA_128,
  .readCA_169, .readCA_194_8, .readCA_194_9, .readCA_195, .readCA_219,
  .readCA_252_1, .readCA_254_2, .readCA_254, .readCA_259_11, .readCA_259_5,
  .readCA_259_7, .readCA_259_8, .readCA_259_9, .readCA_259, .readCA_275_5,
  .readCA_276_5, .readCA_280, .readCA_281, .readCA_282_5, .readCA_283,
  .readCA_284, .readCA_286, .readCA_255_3, .readCA_255_6, .readCA_255_7,
  .readCA_5140, .readCA_24691, .readCA_24401, .readCA_24403, .readUS_6674,
  .readUS_7204, .readCA_17506, .readCA_17508, .readCA_6073_1, .readCA_6158,
  .readCA_6168, .readCA_17056]
end TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Law
