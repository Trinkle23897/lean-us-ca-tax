import TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Rules
namespace TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Law
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def recordedSurchargesFrom46027Code : RecordedSurchargesFrom46027Question → Code
  | .watersCA46027 .. => .watersCA46027
  | .tankerCA46028 .. => .tankerCA46028
  | .vesselCA46029 .. => .vesselCA46029
  | .debtCA46053 .. => .debtCA46053
  | .recordsCA46602 .. => .recordsCA46602
  | .powerCA46603 .. => .powerCA46603
  | .treasurerCA46651 .. => .treasurerCA46651
  | .drawCA46652 .. => .drawCA46652
  | .recordsSanctionCA46702 .. => .recordsSanctionCA46702
  | .generalCA46704 .. => .generalCA46704
  | .felonyCA46705 .. => .felonyCA46705
  | .previousCA50105 .. => .previousCA50105
  | .auditCA50153 .. => .auditCA50153
  | .drawCA50158 .. => .drawCA50158
  | .successorCA50160 .. => .successorCA50160
  | .unchangedCA50161 .. => .unchangedCA50161
  | .publicAgencyCA41006 .. => .publicAgencyCA41006
  | .purchaseCA41007_4 .. => .purchaseCA41007_4
  | .monthCA41008 .. => .monthCA41008
  | .stateLineCA41010 .. => .stateLineCA41010
  | .publicPhoneCA41012 .. => .publicPhoneCA41012
  | .constitutionalCA41027 .. => .constitutionalCA41027
  | .notifyCA41032 .. => .notifyCA41032
  | .jointCA41045 .. => .jointCA41045
  | .pendingCA41049 .. => .pendingCA41049
  | .retainCA41129 .. => .retainCA41129
  | .auditCA41130 .. => .auditCA41130
  | .accessCA41131 .. => .accessCA41131
  | .trustCA41136_1 .. => .trustCA41136_1
  | .reimburseCA41137_1 .. => .reimburseCA41137_1
  | .firstFiscalCA41139 .. => .firstFiscalCA41139
  | .reimburseCA41141 .. => .reimburseCA41141
  | .noAppropriationCA41142 .. => .noAppropriationCA41142
  | .registerCA42103_2 .. => .registerCA42103_2
  | .annualCA42109 .. => .annualCA42109
  | .sunsetCA42111 .. => .sunsetCA42111

theorem recordedSurchargesFrom46027_every_paragraph (x : RecordedSurchargesFrom46027Question) :
    coveredRows (recordedSurchargesFrom46027Plan x) (recordedSurchargesFrom46027Code x).words ∧
    consequence ⟨recordedSurchargesFrom46027Code x,some true,.recordedSurchargesFrom46027 x⟩ = .effect (.recordedSurchargesFrom46027 (decidePlan (recordedSurchargesFrom46027Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedExcisesCode : RecordedExcisesQuestion → Code
  | .correctCA11426 .. => .correctCA11426
  | .objectionCA11427 .. => .objectionCA11427
  | .recordCA11428 .. => .recordCA11428
  | .payMoreCA11429 .. => .payMoreCA11429
  | .privateCarsCA11430 .. => .privateCarsCA11430
  | .accompanyCA30184 .. => .accompanyCA30184
  | .electronicCA30186 .. => .electronicCA30186
  | .consumerCA30187 .. => .consumerCA30187
  | .electronicCA30188 .. => .electronicCA30188
  | .taxAtOnceCA30210 .. => .taxAtOnceCA30210
  | .liquorCA32251 .. => .liquorCA32251
  | .alternativesCA32251_5 .. => .alternativesCA32251_5
  | .harvestCA38402 .. => .harvestCA38402
  | .accompanyCA38403 .. => .accompanyCA38403
  | .alternativesCA38404 .. => .alternativesCA38404
  | .billCA40052 .. => .billCA40052
  | .contentsCA40062 .. => .contentsCA40062
  | .prescribeCA40063 .. => .prescribeCA40063
  | .accompanyCA40064 .. => .accompanyCA40064
  | .supplierDeadlineCA41051 .. => .supplierDeadlineCA41051
  | .alternativesCA41052_1 .. => .alternativesCA41052_1
  | .accompanyCA41053 .. => .accompanyCA41053
  | .payableCA41055 .. => .payableCA41055
  | .recordsCA41056 .. => .recordsCA41056
  | .leadCA43152_14 .. => .leadCA43152_14
  | .closingCA43160 .. => .closingCA43160
  | .alternativesCA46152 .. => .alternativesCA46152
  | .oilReportCA46154_1 .. => .oilReportCA46154_1
  | .quarterlyCA50109 .. => .quarterlyCA50109
  | .alternativesCA50110 .. => .alternativesCA50110
  | .authenticateCA55040 .. => .authenticateCA55040
  | .alternativesCA55041_1 .. => .alternativesCA55041_1
  | .monthlySupplierCA60201 .. => .monthlySupplierCA60201
  | .floorReturnCA60201_4 .. => .floorReturnCA60201_4
  | .busCA60205 .. => .busCA60205
  | .trainOrHighwayCA60206 .. => .trainOrHighwayCA60206

theorem recordedExcises_every_paragraph (x : RecordedExcisesQuestion) :
    coveredRows (recordedExcisesPlan x) (recordedExcisesCode x).words ∧
    consequence ⟨recordedExcisesCode x,some true,.recordedExcises x⟩ = .effect (.recordedExcises (decidePlan (recordedExcisesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recordedExcisesFrom60360Code : RecordedExcisesFrom60360Question → Code
  | .unlicensedDieselCA60360 .. => .unlicensedDieselCA60360
  | .actionCA60363 .. => .actionCA60363
  | .monthlySupplierCA7651 .. => .monthlySupplierCA7651
  | .floorReturnCA7653_1 .. => .floorReturnCA7653_1
  | .floorReturnCA7653_2 .. => .floorReturnCA7653_2
  | .actionCA7729 .. => .actionCA7729
  | .vendorCreditCA8751_5 .. => .vendorCreditCA8751_5
  | .accompanyCA8753 .. => .accompanyCA8753
  | .alternativesCA8755 .. => .alternativesCA8755
  | .booksUS4102 .. => .booksUS4102
  | .leviableCategoryUS4181 .. => .leviableCategoryUS4181
  | .handicraftUS4225 .. => .handicraftUS4225
  | .continuingProhibitionsUS4422 .. => .continuingProhibitionsUS4422
  | .additionalChecksUS4423 .. => .additionalChecksUS4423
  | .partnershipUS4902 .. => .partnershipUS4902
  | .secondLocationUS4903 .. => .secondLocationUS4903
  | .statePenaltyUS4906 .. => .statePenaltyUS4906
  | .federalServiceUS4907 .. => .federalServiceUS4907
  | .cumulativeCA34021 .. => .cumulativeCA34021

theorem recordedExcisesFrom60360_every_paragraph (x : RecordedExcisesFrom60360Question) :
    coveredRows (recordedExcisesFrom60360Plan x) (recordedExcisesFrom60360Code x).words ∧
    consequence ⟨recordedExcisesFrom60360Code x,some true,.recordedExcisesFrom60360 x⟩ = .effect (.recordedExcisesFrom60360 (decidePlan (recordedExcisesFrom60360Plan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .watersCA46027 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.watersCA46027 true true false)
  | .tankerCA46028 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.tankerCA46028 true true true)
  | .vesselCA46029 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.vesselCA46029 true true)
  | .debtCA46053 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.debtCA46053 125 125)
  | .recordsCA46602 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.recordsCA46602 true false)
  | .powerCA46603 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.powerCA46603 true true)
  | .treasurerCA46651 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.treasurerCA46651 125 125)
  | .drawCA46652 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.drawCA46652 true 125)
  | .recordsSanctionCA46702 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.recordsSanctionCA46702 true)
  | .generalCA46704 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.generalCA46704 true true)
  | .felonyCA46705 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.felonyCA46705 true true)
  | .previousCA50105 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.previousCA50105 true true)
  | .auditCA50153 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.auditCA50153 true true)
  | .drawCA50158 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.drawCA50158 true 125)
  | .successorCA50160 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.successorCA50160 true true true)
  | .unchangedCA50161 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.unchangedCA50161 true)
  | .publicAgencyCA41006 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.publicAgencyCA41006 true true true)
  | .purchaseCA41007_4 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.purchaseCA41007_4 true true)
  | .monthCA41008 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.monthCA41008 ⟨2025,4,16⟩)
  | .stateLineCA41010 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.stateLineCA41010 true true)
  | .publicPhoneCA41012 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.publicPhoneCA41012 true true true)
  | .constitutionalCA41027 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.constitutionalCA41027 true 125)
  | .notifyCA41032 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.notifyCA41032 true true)
  | .jointCA41045 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.jointCA41045 true false)
  | .pendingCA41049 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.pendingCA41049 (some ⟨2025,4,16⟩) true)
  | .retainCA41129 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.retainCA41129 true false)
  | .auditCA41130 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.auditCA41130 true true true)
  | .accessCA41131 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.accessCA41131 true true)
  | .trustCA41136_1 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.trustCA41136_1 125 125)
  | .reimburseCA41137_1 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.reimburseCA41137_1 true true 125 125 125)
  | .firstFiscalCA41139 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.firstFiscalCA41139 true true ⟨2025,4,16⟩)
  | .reimburseCA41141 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.reimburseCA41141 true true 125 125 125)
  | .noAppropriationCA41142 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.noAppropriationCA41142 true false)
  | .registerCA42103_2 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.registerCA42103_2 true false)
  | .annualCA42109 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.annualCA42109 15000 125)
  | .sunsetCA42111 => interpretationOf library recordedSurchargesFrom46027Code recordedSurchargesFrom46027Plan
      .recordedSurchargesFrom46027 .recordedSurchargesFrom46027 recordedSurchargesFrom46027_every_paragraph (.sunsetCA42111 ⟨2025,4,16⟩ true)
  | .correctCA11426 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.correctCA11426 true true ⟨2025,4,16⟩ ⟨2025,4,16⟩)
  | .objectionCA11427 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.objectionCA11427 true 125 125 true)
  | .recordCA11428 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.recordCA11428 ⟨2025,4,16⟩ "Oak County")
  | .payMoreCA11429 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.payMoreCA11429 ⟨2025,4,16⟩ ⟨2025,4,16⟩ 125)
  | .privateCarsCA11430 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.privateCarsCA11430 ⟨2025,4,16⟩ ⟨2025,4,16⟩ 125)
  | .accompanyCA30184 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.accompanyCA30184 15000)
  | .electronicCA30186 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.electronicCA30186 ⟨2025,4,16⟩ true)
  | .consumerCA30187 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.consumerCA30187 ⟨2025,4,16⟩ true true)
  | .electronicCA30188 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.electronicCA30188 ⟨2025,4,16⟩ true)
  | .taxAtOnceCA30210 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.taxAtOnceCA30210 true true true 125)
  | .liquorCA32251 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.liquorCA32251 ⟨2025,4,16⟩)
  | .alternativesCA32251_5 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.alternativesCA32251_5 true 3)
  | .harvestCA38402 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.harvestCA38402 ⟨2025,4,16⟩ true)
  | .accompanyCA38403 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.accompanyCA38403 15000)
  | .alternativesCA38404 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.alternativesCA38404 true 3)
  | .billCA40052 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.billCA40052 true 15000)
  | .contentsCA40062 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.contentsCA40062 125 125 125 125)
  | .prescribeCA40063 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.prescribeCA40063 true)
  | .accompanyCA40064 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.accompanyCA40064 15000)
  | .supplierDeadlineCA41051 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.supplierDeadlineCA41051 ⟨2025,4,16⟩)
  | .alternativesCA41052_1 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.alternativesCA41052_1 true 3)
  | .accompanyCA41053 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.accompanyCA41053 15000)
  | .payableCA41055 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.payableCA41055 125)
  | .recordsCA41056 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.recordsCA41056 ⟨2025,4,16⟩)
  | .leadCA43152_14 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.leadCA43152_14 2025)
  | .closingCA43160 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.closingCA43160 true ⟨2025,4,16⟩)
  | .alternativesCA46152 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.alternativesCA46152 true (some ⟨2025,4,16⟩))
  | .oilReportCA46154_1 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.oilReportCA46154_1 true)
  | .quarterlyCA50109 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.quarterlyCA50109 ⟨2025,4,16⟩)
  | .alternativesCA50110 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.alternativesCA50110 true (some ⟨2025,4,16⟩))
  | .authenticateCA55040 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.authenticateCA55040 true true)
  | .alternativesCA55041_1 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.alternativesCA55041_1 true 3)
  | .monthlySupplierCA60201 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.monthlySupplierCA60201 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) 125 125)
  | .floorReturnCA60201_4 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.floorReturnCA60201_4 true 125)
  | .busCA60205 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.busCA60205 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) 125)
  | .trainOrHighwayCA60206 => interpretationOf library recordedExcisesCode recordedExcisesPlan
      .recordedExcises .recordedExcises recordedExcises_every_paragraph (.trainOrHighwayCA60206 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) 125)
  | .unlicensedDieselCA60360 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.unlicensedDieselCA60360 true 15000)
  | .actionCA60363 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.actionCA60363 true)
  | .monthlySupplierCA7651 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.monthlySupplierCA7651 ⟨2025,4,16⟩ (some ⟨2025,4,16⟩) 125 125)
  | .floorReturnCA7653_1 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.floorReturnCA7653_1 true 125)
  | .floorReturnCA7653_2 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.floorReturnCA7653_2 true 125)
  | .actionCA7729 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.actionCA7729 true)
  | .vendorCreditCA8751_5 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.vendorCreditCA8751_5 true 125 125)
  | .accompanyCA8753 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.accompanyCA8753 15000)
  | .alternativesCA8755 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.alternativesCA8755 true 3)
  | .booksUS4102 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.booksUS4102 true)
  | .leviableCategoryUS4181 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.leviableCategoryUS4181 true true 125)
  | .handicraftUS4225 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.handicraftUS4225 true)
  | .continuingProhibitionsUS4422 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.continuingProhibitionsUS4422 true)
  | .additionalChecksUS4423 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.additionalChecksUS4423 true)
  | .partnershipUS4902 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.partnershipUS4902 125)
  | .secondLocationUS4903 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.secondLocationUS4903 true true false)
  | .statePenaltyUS4906 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.statePenaltyUS4906 true)
  | .federalServiceUS4907 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.federalServiceUS4907 true true false)
  | .cumulativeCA34021 => interpretationOf library recordedExcisesFrom60360Code recordedExcisesFrom60360Plan
      .recordedExcisesFrom60360 .recordedExcisesFrom60360 recordedExcisesFrom60360_every_paragraph (.cumulativeCA34021 125 125)

def catalog : List Code := [
  .watersCA46027, .tankerCA46028, .vesselCA46029, .debtCA46053, .recordsCA46602,
  .powerCA46603, .treasurerCA46651, .drawCA46652, .recordsSanctionCA46702, .generalCA46704,
  .felonyCA46705, .previousCA50105, .auditCA50153, .drawCA50158, .successorCA50160,
  .unchangedCA50161, .publicAgencyCA41006, .purchaseCA41007_4, .monthCA41008, .stateLineCA41010,
  .publicPhoneCA41012, .constitutionalCA41027, .notifyCA41032, .jointCA41045, .pendingCA41049,
  .retainCA41129, .auditCA41130, .accessCA41131, .trustCA41136_1, .reimburseCA41137_1,
  .firstFiscalCA41139, .reimburseCA41141, .noAppropriationCA41142, .registerCA42103_2, .annualCA42109,
  .sunsetCA42111, .correctCA11426, .objectionCA11427, .recordCA11428, .payMoreCA11429,
  .privateCarsCA11430, .accompanyCA30184, .electronicCA30186, .consumerCA30187, .electronicCA30188,
  .taxAtOnceCA30210, .liquorCA32251, .alternativesCA32251_5, .harvestCA38402, .accompanyCA38403,
  .alternativesCA38404, .billCA40052, .contentsCA40062, .prescribeCA40063, .accompanyCA40064,
  .supplierDeadlineCA41051, .alternativesCA41052_1, .accompanyCA41053, .payableCA41055, .recordsCA41056,
  .leadCA43152_14, .closingCA43160, .alternativesCA46152, .oilReportCA46154_1, .quarterlyCA50109,
  .alternativesCA50110, .authenticateCA55040, .alternativesCA55041_1, .monthlySupplierCA60201, .floorReturnCA60201_4,
  .busCA60205, .trainOrHighwayCA60206, .unlicensedDieselCA60360, .actionCA60363, .monthlySupplierCA7651,
  .floorReturnCA7653_1, .floorReturnCA7653_2, .actionCA7729, .vendorCreditCA8751_5, .accompanyCA8753,
  .alternativesCA8755, .booksUS4102, .leviableCategoryUS4181, .handicraftUS4225, .continuingProhibitionsUS4422,
  .additionalChecksUS4423, .partnershipUS4902, .secondLocationUS4903, .statePenaltyUS4906, .federalServiceUS4907,
  .cumulativeCA34021]
end TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Law
