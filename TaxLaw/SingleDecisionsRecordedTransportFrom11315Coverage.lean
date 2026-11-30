import TaxLaw.SingleDecisionsRecordedTransportFrom11315Rules
namespace TaxLaw.SingleDecisionsRecordedTransportFrom11315Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedTransportFrom11315Code : RecordedTransportFrom11315Question → Code
  | .escapeCA11315 .. => .escapeCA11315
  | .effectiveCA11318 .. => .effectiveCA11318
  | .interestPeriodCA11319 .. => .interestPeriodCA11319
  | .informCA11336 .. => .informCA11336
  | .closedPortionCA11342 .. => .closedPortionCA11342
  | .immediateCA11351 .. => .immediateCA11351
  | .emergencyNoticeCA11352 .. => .emergencyNoticeCA11352
  | .securityCA11353 .. => .securityCA11353
  | .lateCA11354 .. => .lateCA11354
  | .booksCA11652 .. => .booksCA11652
  | .railRecordsCA11653 .. => .railRecordsCA11653
  | .requestCA11654 .. => .requestCA11654
  | .refundCA11702 .. => .refundCA11702
  | .meaningCA38102 .. => .meaningCA38102
  | .areaCA38103_1 .. => .areaCA38103_1
  | .treesCA38103 .. => .treesCA38103
  | .personsCA38106 .. => .personsCA38106
  | .certifyCA38203 .. => .certifyCA38203
  | .registerCA38351 .. => .registerCA38351
  | .booksCA38703 .. => .booksCA38703
  | .examineCA38704 .. => .examineCA38704
  | .protectedCA38705 .. => .protectedCA38705
  | .assessorCA38706 .. => .assessorCA38706
  | .omittedCA38801 .. => .omittedCA38801
  | .fraudCA38802 .. => .fraudCA38802
  | .preclusionCA38805 .. => .preclusionCA38805
  | .remitCA38901 .. => .remitCA38901
  | .spendingCA38908 .. => .spendingCA38908
  | .personsCA40004 .. => .personsCA40004
  | .saleCA40007 .. => .saleCA40007
  | .consumptionCA40008 .. => .consumptionCA40008
  | .consumerCA40009 .. => .consumerCA40009
  | .noticeCA40020 .. => .noticeCA40020
  | .debtCA40021 .. => .debtCA40021
  | .registersCA40172 .. => .registersCA40172
  | .readingsCA40173 .. => .readingsCA40173

theorem recordedTransportFrom11315_every_paragraph (x : RecordedTransportFrom11315Question) :
    coveredRows (recordedTransportFrom11315Plan x) (recordedTransportFrom11315Code x).words ∧
    consequence ⟨recordedTransportFrom11315Code x,some true,.recordedTransportFrom11315 x⟩ = .effect (.recordedTransportFrom11315 (decidePlan (recordedTransportFrom11315Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedTransportFrom40174Code : RecordedTransportFrom40174Question → Code
  | .examCA40174 .. => .examCA40174
  | .supplementCA40175 .. => .supplementCA40175
  | .reportsCA40186 .. => .reportsCA40186
  | .evidenceCA40191 .. => .evidenceCA40191

theorem recordedTransportFrom40174_every_paragraph (x : RecordedTransportFrom40174Question) :
    coveredRows (recordedTransportFrom40174Plan x) (recordedTransportFrom40174Code x).words ∧
    consequence ⟨recordedTransportFrom40174Code x,some true,.recordedTransportFrom40174 x⟩ = .effect (.recordedTransportFrom40174 (decidePlan (recordedTransportFrom40174Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedFuelCode : RecordedFuelQuestion → Code
  | .productionCA60003_1 .. => .productionCA60003_1
  | .terminalClassCA60003 .. => .terminalClassCA60003
  | .refineryClassCA60004 .. => .refineryClassCA60004
  | .approvedCA60005 .. => .approvedCA60005
  | .mechanismCA60006 .. => .mechanismCA60006
  | .removedCA60007 .. => .removedCA60007
  | .fuelPersonCA60008 .. => .fuelPersonCA60008
  | .operatorCA60009 .. => .operatorCA60009
  | .positionCA60010 .. => .positionCA60010
  | .operatorCA60011 .. => .operatorCA60011
  | .blenderCA60012 .. => .blenderCA60012
  | .roadCA60016 .. => .roadCA60016
  | .tankCA60018 .. => .tankCA60018
  | .vehicleCA60019 .. => .vehicleCA60019
  | .entryQtyCA60021 .. => .entryQtyCA60021
  | .gallonCA60025 .. => .gallonCA60025
  | .poweredHighwayCA60026 .. => .poweredHighwayCA60026
  | .highwayCA60027 .. => .highwayCA60027
  | .dyedCA60031 .. => .dyedCA60031
  | .undyedCA60032 .. => .undyedCA60032
  | .ultimateSellerCA60036 .. => .ultimateSellerCA60036
  | .ultimateBuyerCA60037 .. => .ultimateBuyerCA60037
  | .railOperatorCA60041 .. => .railOperatorCA60041
  | .poweredTrainCA60042 .. => .poweredTrainCA60042
  | .retailerCA60044 .. => .retailerCA60044
  | .operatorCA60047_1 .. => .operatorCA60047_1
  | .taxPaidCA60048_1 .. => .taxPaidCA60048_1
  | .vesselOperatorCA60049_1 .. => .vesselOperatorCA60049_1
  | .vesselClassCA60049 .. => .vesselClassCA60049
  | .atRackCA60051 .. => .atRackCA60051
  | .permitCA60106_1 .. => .permitCA60106_1
  | .trainVendorCA60106 .. => .trainVendorCA60106
  | .governmentCA60108 .. => .governmentCA60108
  | .contextCA60110 .. => .contextCA60110
  | .vendorCA60114 .. => .vendorCA60114
  | .priorLicenseCA60120 .. => .priorLicenseCA60120

theorem recordedFuel_every_paragraph (x : RecordedFuelQuestion) :
    coveredRows (recordedFuelPlan x) (recordedFuelCode x).words ∧
    consequence ⟨recordedFuelCode x,some true,.recordedFuel x⟩ = .effect (.recordedFuel (decidePlan (recordedFuelPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedFuelFrom60121Code : RecordedFuelFrom60121Question → Code
  | .nontransferableCA60121 .. => .nontransferableCA60121
  | .useIftaCA60130 .. => .useIftaCA60130
  | .nontransferableCA60133 .. => .nontransferableCA60133
  | .carrierCA60135 .. => .carrierCA60135
  | .nontransferableCA60143 .. => .nontransferableCA60143
  | .governmentPermitCA60146 .. => .governmentPermitCA60146
  | .historyCA60153 .. => .historyCA60153
  | .nontransferableCA60163 .. => .nontransferableCA60163
  | .serviceCA60173 .. => .serviceCA60173
  | .permitCauseCA60180 .. => .permitCauseCA60180
  | .showCauseCA60182 .. => .showCauseCA60182
  | .opportunityCA60183 .. => .opportunityCA60183
  | .remainingStockCA60184 .. => .remainingStockCA60184
  | .restorePermitCA60185 .. => .restorePermitCA60185
  | .revokedCA60186 .. => .revokedCA60186
  | .listAgentsCA60190 .. => .listAgentsCA60190
  | .personnelCA60602 .. => .personnelCA60602
  | .receiptsCA60604 .. => .receiptsCA60604
  | .booksCA60606 .. => .booksCA60606
  | .transferWithScheduleCA60651 .. => .transferWithScheduleCA60651
  | .costsCA60654 .. => .costsCA60654
  | .crossingCA60703 .. => .crossingCA60703
  | .refundClaimCA60704 .. => .refundClaimCA60704
  | .generalCA60706 .. => .generalCA60706
  | .aircraftCA7303 .. => .aircraftCA7303
  | .alcoholCA7304 .. => .alcoholCA7304
  | .approvedCA7305 .. => .approvedCA7305
  | .aviationCA7306 .. => .aviationCA7306
  | .blendedCA7307 .. => .blendedCA7307
  | .blenderCA7308 .. => .blenderCA7308
  | .entryQtyCA7312 .. => .entryQtyCA7312
  | .finishedCA7313 .. => .finishedCA7313
  | .tankCA7314 .. => .tankCA7314
  | .gallonCA7315 .. => .gallonCA7315
  | .gasolineClassCA7316 .. => .gasolineClassCA7316
  | .componentCA7317 .. => .componentCA7317

theorem recordedFuelFrom60121_every_paragraph (x : RecordedFuelFrom60121Question) :
    coveredRows (recordedFuelFrom60121Plan x) (recordedFuelFrom60121Code x).words ∧
    consequence ⟨recordedFuelFrom60121Code x,some true,.recordedFuelFrom60121 x⟩ = .effect (.recordedFuelFrom60121 (decidePlan (recordedFuelFrom60121Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .escapeCA11315 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.escapeCA11315 true true true)
  | .effectiveCA11318 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.effectiveCA11318 true 2025 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩))
  | .interestPeriodCA11319 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.interestPeriodCA11319 2025 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true true)
  | .informCA11336 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.informCA11336 125 true)
  | .closedPortionCA11342 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.closedPortionCA11342 true true true true)
  | .immediateCA11351 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.immediateCA11351 true true ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) true)
  | .emergencyNoticeCA11352 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.emergencyNoticeCA11352 true true true true)
  | .securityCA11353 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.securityCA11353 ⟨2025,4,16⟩ ⟨2025,4,16⟩ true)
  | .lateCA11354 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.lateCA11354 true 15000 ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .booksCA11652 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.booksCA11652 true true)
  | .railRecordsCA11653 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.railRecordsCA11653 true true true)
  | .requestCA11654 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.requestCA11654 true true)
  | .refundCA11702 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.refundCA11702 true 125 125)
  | .meaningCA38102 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.meaningCA38102 true)
  | .areaCA38103_1 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.areaCA38103_1 true 125)
  | .treesCA38103 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.treesCA38103 true true)
  | .personsCA38106 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.personsCA38106 true true true true)
  | .certifyCA38203 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.certifyCA38203 ⟨2025,4,16⟩)
  | .registerCA38351 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.registerCA38351 true true true true)
  | .booksCA38703 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.booksCA38703 true false)
  | .examineCA38704 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.examineCA38704 true true true)
  | .protectedCA38705 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.protectedCA38705 true true true true)
  | .assessorCA38706 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.assessorCA38706 true true true true true)
  | .omittedCA38801 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.omittedCA38801 true true)
  | .fraudCA38802 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.fraudCA38802 true true true)
  | .preclusionCA38805 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.preclusionCA38805 true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .remitCA38901 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.remitCA38901 15000 125 125)
  | .spendingCA38908 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.spendingCA38908 true true)
  | .personsCA40004 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.personsCA40004 true true true true)
  | .saleCA40007 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.saleCA40007 true true true)
  | .consumptionCA40008 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.consumptionCA40008 true false)
  | .consumerCA40009 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.consumerCA40009 true true true)
  | .noticeCA40020 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.noticeCA40020 ⟨2025,4,16⟩ true true true)
  | .debtCA40021 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.debtCA40021 125 125 125)
  | .registersCA40172 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.registersCA40172 true false)
  | .readingsCA40173 => interpretationOf library recordedTransportFrom11315Code recordedTransportFrom11315Plan
      .recordedTransportFrom11315 .recordedTransportFrom11315 recordedTransportFrom11315_every_paragraph (.readingsCA40173 true false)
  | .examCA40174 => interpretationOf library recordedTransportFrom40174Code recordedTransportFrom40174Plan
      .recordedTransportFrom40174 .recordedTransportFrom40174 recordedTransportFrom40174_every_paragraph (.examCA40174 true true true)
  | .supplementCA40175 => interpretationOf library recordedTransportFrom40174Code recordedTransportFrom40174Plan
      .recordedTransportFrom40174 .recordedTransportFrom40174 recordedTransportFrom40174_every_paragraph (.supplementCA40175 true true)
  | .reportsCA40186 => interpretationOf library recordedTransportFrom40174Code recordedTransportFrom40174Plan
      .recordedTransportFrom40174 .recordedTransportFrom40174 recordedTransportFrom40174_every_paragraph (.reportsCA40186 125)
  | .evidenceCA40191 => interpretationOf library recordedTransportFrom40174Code recordedTransportFrom40174Plan
      .recordedTransportFrom40174 .recordedTransportFrom40174 recordedTransportFrom40174_every_paragraph (.evidenceCA40191 true true)
  | .productionCA60003_1 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.productionCA60003_1 true false)
  | .terminalClassCA60003 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.terminalClassCA60003 true true true)
  | .refineryClassCA60004 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.refineryClassCA60004 true true)
  | .approvedCA60005 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.approvedCA60005 true true true)
  | .mechanismCA60006 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.mechanismCA60006 true true)
  | .removedCA60007 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.removedCA60007 true true true)
  | .fuelPersonCA60008 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.fuelPersonCA60008 true true true)
  | .operatorCA60009 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.operatorCA60009 true true true)
  | .positionCA60010 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.positionCA60010 true true true)
  | .operatorCA60011 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.operatorCA60011 true true true)
  | .blenderCA60012 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.blenderCA60012 true true)
  | .roadCA60016 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.roadCA60016 true true)
  | .tankCA60018 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.tankCA60018 true true)
  | .vehicleCA60019 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.vehicleCA60019 true true false)
  | .entryQtyCA60021 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.entryQtyCA60021 true true true 125 15000)
  | .gallonCA60025 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.gallonCA60025 true true 125 125)
  | .poweredHighwayCA60026 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.poweredHighwayCA60026 true true true)
  | .highwayCA60027 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.highwayCA60027 true true true true)
  | .dyedCA60031 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.dyedCA60031 true true)
  | .undyedCA60032 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.undyedCA60032 true true)
  | .ultimateSellerCA60036 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.ultimateSellerCA60036 true true true)
  | .ultimateBuyerCA60037 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.ultimateBuyerCA60037 true true)
  | .railOperatorCA60041 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.railOperatorCA60041 true true)
  | .poweredTrainCA60042 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.poweredTrainCA60042 true true)
  | .retailerCA60044 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.retailerCA60044 true true true)
  | .operatorCA60047_1 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.operatorCA60047_1 true true true)
  | .taxPaidCA60048_1 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.taxPaidCA60048_1 true 125)
  | .vesselOperatorCA60049_1 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.vesselOperatorCA60049_1 true true)
  | .vesselClassCA60049 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.vesselClassCA60049 true true)
  | .atRackCA60051 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.atRackCA60051 125 true true)
  | .permitCA60106_1 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.permitCA60106_1 true true)
  | .trainVendorCA60106 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.trainVendorCA60106 true true true)
  | .governmentCA60108 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.governmentCA60108 125 ⟨2025,4,16⟩)
  | .contextCA60110 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.contextCA60110 true false)
  | .vendorCA60114 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.vendorCA60114 true true true true)
  | .priorLicenseCA60120 => interpretationOf library recordedFuelCode recordedFuelPlan
      .recordedFuel .recordedFuel recordedFuel_every_paragraph (.priorLicenseCA60120 true true true true)
  | .nontransferableCA60121 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.nontransferableCA60121 true true true)
  | .useIftaCA60130 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.useIftaCA60130 true ⟨2025,4,16⟩)
  | .nontransferableCA60133 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.nontransferableCA60133 true true true true true)
  | .carrierCA60135 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.carrierCA60135 true true ⟨2025,4,16⟩ true true)
  | .nontransferableCA60143 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.nontransferableCA60143 true true true true true)
  | .governmentPermitCA60146 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.governmentPermitCA60146 true true true true true)
  | .historyCA60153 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.historyCA60153 true true true true true)
  | .nontransferableCA60163 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.nontransferableCA60163 true true true true true)
  | .serviceCA60173 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.serviceCA60173 true true)
  | .permitCauseCA60180 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.permitCauseCA60180 true true)
  | .showCauseCA60182 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.showCauseCA60182 true ⟨2025,4,16⟩)
  | .opportunityCA60183 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.opportunityCA60183 true true true)
  | .remainingStockCA60184 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.remainingStockCA60184 true true true true 125)
  | .restorePermitCA60185 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.restorePermitCA60185 true true true 125 true)
  | .revokedCA60186 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.revokedCA60186 true true)
  | .listAgentsCA60190 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.listAgentsCA60190 true)
  | .personnelCA60602 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.personnelCA60602 true)
  | .receiptsCA60604 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.receiptsCA60604 true true)
  | .booksCA60606 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.booksCA60606 true true true)
  | .transferWithScheduleCA60651 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.transferWithScheduleCA60651 15000 125)
  | .costsCA60654 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.costsCA60654 true true)
  | .crossingCA60703 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.crossingCA60703 true true true true true)
  | .refundClaimCA60704 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.refundClaimCA60704 true true)
  | .generalCA60706 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.generalCA60706 true true)
  | .aircraftCA7303 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.aircraftCA7303 true false)
  | .alcoholCA7304 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.alcoholCA7304 true true)
  | .approvedCA7305 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.approvedCA7305 true true)
  | .aviationCA7306 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.aviationCA7306 true true)
  | .blendedCA7307 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.blendedCA7307 true true true true)
  | .blenderCA7308 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.blenderCA7308 true true)
  | .entryQtyCA7312 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.entryQtyCA7312 true true true 125 15000)
  | .finishedCA7313 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.finishedCA7313 true true)
  | .tankCA7314 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.tankCA7314 true true)
  | .gallonCA7315 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.gallonCA7315 true true 125 125)
  | .gasolineClassCA7316 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.gasolineClassCA7316 true true)
  | .componentCA7317 => interpretationOf library recordedFuelFrom60121Code recordedFuelFrom60121Plan
      .recordedFuelFrom60121 .recordedFuelFrom60121 recordedFuelFrom60121_every_paragraph (.componentCA7317 true true)

def catalog : List Code := [
  .escapeCA11315, .effectiveCA11318, .interestPeriodCA11319, .informCA11336, .closedPortionCA11342,
  .immediateCA11351, .emergencyNoticeCA11352, .securityCA11353, .lateCA11354, .booksCA11652,
  .railRecordsCA11653, .requestCA11654, .refundCA11702, .meaningCA38102, .areaCA38103_1,
  .treesCA38103, .personsCA38106, .certifyCA38203, .registerCA38351, .booksCA38703,
  .examineCA38704, .protectedCA38705, .assessorCA38706, .omittedCA38801, .fraudCA38802,
  .preclusionCA38805, .remitCA38901, .spendingCA38908, .personsCA40004, .saleCA40007,
  .consumptionCA40008, .consumerCA40009, .noticeCA40020, .debtCA40021, .registersCA40172,
  .readingsCA40173, .examCA40174, .supplementCA40175, .reportsCA40186, .evidenceCA40191,
  .productionCA60003_1, .terminalClassCA60003, .refineryClassCA60004, .approvedCA60005, .mechanismCA60006,
  .removedCA60007, .fuelPersonCA60008, .operatorCA60009, .positionCA60010, .operatorCA60011,
  .blenderCA60012, .roadCA60016, .tankCA60018, .vehicleCA60019, .entryQtyCA60021,
  .gallonCA60025, .poweredHighwayCA60026, .highwayCA60027, .dyedCA60031, .undyedCA60032,
  .ultimateSellerCA60036, .ultimateBuyerCA60037, .railOperatorCA60041, .poweredTrainCA60042, .retailerCA60044,
  .operatorCA60047_1, .taxPaidCA60048_1, .vesselOperatorCA60049_1, .vesselClassCA60049, .atRackCA60051,
  .permitCA60106_1, .trainVendorCA60106, .governmentCA60108, .contextCA60110, .vendorCA60114,
  .priorLicenseCA60120, .nontransferableCA60121, .useIftaCA60130, .nontransferableCA60133, .carrierCA60135,
  .nontransferableCA60143, .governmentPermitCA60146, .historyCA60153, .nontransferableCA60163, .serviceCA60173,
  .permitCauseCA60180, .showCauseCA60182, .opportunityCA60183, .remainingStockCA60184, .restorePermitCA60185,
  .revokedCA60186, .listAgentsCA60190, .personnelCA60602, .receiptsCA60604, .booksCA60606,
  .transferWithScheduleCA60651, .costsCA60654, .crossingCA60703, .refundClaimCA60704, .generalCA60706,
  .aircraftCA7303, .alcoholCA7304, .approvedCA7305, .aviationCA7306, .blendedCA7307,
  .blenderCA7308, .entryQtyCA7312, .finishedCA7313, .tankCA7314, .gallonCA7315,
  .gasolineClassCA7316, .componentCA7317]
end TaxLaw.SingleDecisionsRecordedTransportFrom11315Law
