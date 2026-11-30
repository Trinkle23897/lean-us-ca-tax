import TaxLaw.CorporateEarningsEnterpriseLossCarryRules
namespace TaxLaw.CorporateEarningsEnterpriseLossCarryLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def enterpriseLossCarryCode : NOLAcrossYears → Code
  | .tax17276 .. => .tax17276
  | .tax24416 .. => .tax24416
  | .tax25108 .. => .tax25108
  | .tax17276z1 .. => .tax17276z1
  | .tax24416z1 .. => .tax24416z1
  | .tax17276z4 .. => .tax17276z4
  | .tax24416z4 .. => .tax24416z4
  | .tax17276z7 .. => .tax17276z7
  | .tax24416z7 .. => .tax24416z7
  | .tax17276z3 .. => .tax17276z3
  | .tax24416z3 .. => .tax24416z3
  | .tax24416z21 .. => .tax24416z21
  | .tax24416z23 .. => .tax24416z23
  | .tax24416z24 .. => .tax24416z24

theorem enterpriseLossCarry_every_paragraph (x : NOLAcrossYears) :
    coveredRows (enterpriseLossCarryPlan x) (enterpriseLossCarryCode x).words ∧
    consequence ⟨enterpriseLossCarryCode x,some true,.enterpriseLossCarry x⟩ = .effect (.enterpriseLossCarry (decidePlan (enterpriseLossCarryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def firmMeaningCode : CorporateDefinitions → Code
  | .tax23003 .. => .tax23003
  | .tax23031 .. => .tax23031
  | .tax23038 .. => .tax23038
  | .tax23038z5 .. => .tax23038z5
  | .tax23040z1 .. => .tax23040z1
  | .tax23041 .. => .tax23041
  | .tax23042 .. => .tax23042
  | .tax23045 .. => .tax23045
  | .tax23045z6 .. => .tax23045z6
  | .tax23046z5 .. => .tax23046z5
  | .tax23051z5 .. => .tax23051z5
  | .tax23051z7 .. => .tax23051z7
  | .tax23058 .. => .tax23058
  | .tax23060 .. => .tax23060

theorem firmMeaning_every_paragraph (x : CorporateDefinitions) :
    coveredRows (firmMeaningPlan x) (firmMeaningCode x).words ∧
    consequence ⟨firmMeaningCode x,some true,.firmMeaning x⟩ = .effect (.firmMeaning (decidePlan (firmMeaningPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def returnAndPowersCode : PowersOrRail → Code
  | .tax23301 .. => .tax23301
  | .tax23302 .. => .tax23302
  | .tax23304z1 .. => .tax23304z1
  | .tax23305z1 .. => .tax23305z1
  | .tax23305z5 .. => .tax23305z5
  | .tax23310 .. => .tax23310
  | .tax23311 .. => .tax23311
  | .tax23361 .. => .tax23361

theorem returnAndPowers_every_paragraph (x : PowersOrRail) :
    coveredRows (returnAndPowersPlan x) (returnAndPowersCode x).words ∧
    consequence ⟨returnAndPowersCode x,some true,.returnAndPowers x⟩ = .effect (.returnAndPowers (decidePlan (returnAndPowersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def minimumReturnsCACode : MinimumReturns → Code
  | .tax23400 .. => .tax23400
  | .tax17063 .. => .tax17063
  | .tax23453 .. => .tax23453
  | .tax23455 .. => .tax23455
  | .tax23456 .. => .tax23456
  | .tax23457 .. => .tax23457
  | .tax23459 .. => .tax23459

theorem minimumReturnsCA_every_paragraph (x : MinimumReturns) :
    coveredRows (minimumReturnsCAPlan x) (minimumReturnsCACode x).words ∧
    consequence ⟨minimumReturnsCACode x,some true,.minimumReturnsCA x⟩ = .effect (.minimumReturnsCA (decidePlan (minimumReturnsCAPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sStateTaxesCode : WhichSAccount → Code
  | .tax23800z5 .. => .tax23800z5
  | .tax23801 .. => .tax23801
  | .tax23802 .. => .tax23802
  | .tax23802z5 .. => .tax23802z5
  | .tax23803 .. => .tax23803
  | .tax23806 .. => .tax23806
  | .tax23809 .. => .tax23809
  | .tax23811 .. => .tax23811
  | .tax23813 .. => .tax23813

theorem sStateTaxes_every_paragraph (x : WhichSAccount) :
    coveredRows (sStateTaxesPlan x) (sStateTaxesCode x).words ∧
    consequence ⟨sStateTaxesCode x,some true,.sStateTaxes x⟩ = .effect (.sStateTaxes (decidePlan (sStateTaxesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deferredStateMethodsCode : StateAccountChange → Code
  | .tax24601 .. => .tax24601
  | .tax17502 .. => .tax17502
  | .tax24602 .. => .tax24602
  | .tax24611 .. => .tax24611
  | .tax24631 .. => .tax24631
  | .tax24633z5 .. => .tax24633z5
  | .tax24634 .. => .tax24634
  | .tax24636 .. => .tax24636
  | .tax24651 .. => .tax24651
  | .tax24652 .. => .tax24652
  | .tax24652z5 .. => .tax24652z5
  | .tax24652z6 .. => .tax24652z6
  | .tax24654 .. => .tax24654
  | .tax24661z3 .. => .tax24661z3
  | .tax17552z3y20023422 .. => .tax17552z3y20023422
  | .tax17552z3y20023522 .. => .tax17552z3y20023522
  | .tax24685 .. => .tax24685
  | .tax24685z5 .. => .tax24685z5
  | .tax17563z5y20023424 .. => .tax17563z5y20023424
  | .tax17563z5y20023524 .. => .tax17563z5y20023524
  | .tax24710 .. => .tax24710
  | .tax17570 .. => .tax17570
  | .tax24721 .. => .tax24721

theorem deferredStateMethods_every_paragraph (x : StateAccountChange) :
    coveredRows (deferredStateMethodsPlan x) (deferredStateMethodsCode x).words ∧
    consequence ⟨deferredStateMethodsCode x,some true,.deferredStateMethods x⟩ = .effect (.deferredStateMethods (decidePlan (deferredStateMethodsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateIncomePeriodsCode : TermAndAcceleration → Code
  | .tax24667 .. => .tax24667
  | .tax24672 .. => .tax24672
  | .tax24673z2 .. => .tax24673z2
  | .tax17564 .. => .tax17564
  | .tax24674 .. => .tax24674
  | .tax24676 .. => .tax24676
  | .tax24676z5 .. => .tax24676z5
  | .tax24677 .. => .tax24677
  | .tax24678 .. => .tax24678
  | .tax24690 .. => .tax24690
  | .tax24692 .. => .tax24692
  | .tax17561 .. => .tax17561
  | .tax24693 .. => .tax24693

theorem stateIncomePeriods_every_paragraph (x : TermAndAcceleration) :
    coveredRows (stateIncomePeriodsPlan x) (stateIncomePeriodsCode x).words ∧
    consequence ⟨stateIncomePeriodsCode x,some true,.stateIncomePeriods x⟩ = .effect (.stateIncomePeriods (decidePlan (stateIncomePeriodsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxableCaliforniaAssetsCode : StateInvestmentEvent → Code
  | .tax24871 .. => .tax24871
  | .tax24872 .. => .tax24872
  | .tax24872z4 .. => .tax24872z4
  | .tax24872z6 .. => .tax24872z6
  | .tax24872z7 .. => .tax24872z7
  | .tax24875 .. => .tax24875
  | .tax24876 .. => .tax24876
  | .tax17088z1 .. => .tax17088z1
  | .tax24901 .. => .tax24901
  | .tax24905 .. => .tax24905
  | .tax17078 .. => .tax17078
  | .tax24911 .. => .tax24911
  | .tax24914 .. => .tax24914
  | .tax24915 .. => .tax24915
  | .tax24916 .. => .tax24916
  | .tax24918 .. => .tax24918
  | .tax24962 .. => .tax24962
  | .tax24966 .. => .tax24966
  | .tax24990z4 .. => .tax24990z4
  | .tax24990z5 .. => .tax24990z5
  | .tax24990z6 .. => .tax24990z6
  | .tax18165 .. => .tax18165
  | .tax24993 .. => .tax24993
  | .tax18180 .. => .tax18180

theorem taxableCaliforniaAssets_every_paragraph (x : StateInvestmentEvent) :
    coveredRows (taxableCaliforniaAssetsPlan x) (taxableCaliforniaAssetsCode x).words ∧
    consequence ⟨taxableCaliforniaAssetsCode x,some true,.taxableCaliforniaAssets x⟩ = .effect (.taxableCaliforniaAssets (decidePlan (taxableCaliforniaAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .tax17276 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax17276 (lossEnterprise 20000))
  | .tax24416 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416 (lossEnterprise 20000))
  | .tax25108 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax25108 (TaxLaw.CarryLaw.affiliated true))
  | .tax17276z1 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax17276z1 ⟨true,false,false,true,false,false,false⟩)
  | .tax24416z1 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z1 ⟨true,false,false,true,true,false,false⟩)
  | .tax17276z4 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax17276z4 (samePlaceExample false false))
  | .tax24416z4 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z4 (samePlaceExample true false))
  | .tax17276z7 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax17276z7 (samePlaceExample false true))
  | .tax24416z7 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z7 (samePlaceExample true true))
  | .tax17276z3 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax17276z3 (TaxLaw.CarryLaw.nearOne 2003))
  | .tax24416z3 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z3 (TaxLaw.CarryLaw.nearOne 2003))
  | .tax24416z21 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z21 (TaxLaw.CarryLaw.nearOne 2011))
  | .tax24416z23 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z23 (TaxLaw.CarryLaw.nearOne 2021))
  | .tax24416z24 => interpretationOf library enterpriseLossCarryCode enterpriseLossCarryPlan
      .enterpriseLossCarry .enterpriseLossCarry enterpriseLossCarry_every_paragraph (.tax24416z24 (TaxLaw.CarryLaw.nearOne 2025))
  | .tax23003 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23003 (.article,"2",false))
  | .tax23031 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23031 "Board")
  | .tax23038 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23038 (priorLLC false))
  | .tax23038z5 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23038z5 (tieredTrading true))
  | .tax23040z1 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23040z1 (.invested (TaxLaw.ConstructionLaw.ninOne 90000)))
  | .tax23041 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23041 (franchiseStub true))
  | .tax23042 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23042 (franchiseStub true))
  | .tax23045 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23045 (TaxLaw.Conform.examplePolicy 215000 110001,TaxLaw.DefinitionLaw.extraRider .life))
  | .tax23045z6 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23045z6 TaxLaw.DefinitionLaw.serves)
  | .tax23046z5 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23046z5 (true,true,false))
  | .tax23051z5 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23051z5 (midyearEnactment false))
  | .tax23051z7 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23051z7 ⟨some 45000,some 2,1984,150000,-13000,-17000,1987⟩)
  | .tax23058 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23058 (TaxLaw.Conform.october true))
  | .tax23060 => interpretationOf library firmMeaningCode firmMeaningPlan
      .firmMeaning .firmMeaning firmMeaning_every_paragraph (.tax23060 ("Corp. 2104, 191(d)",true))
  | .tax23301 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23301 (suspensionAtSix true))
  | .tax23302 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23302 (suspensionAtSix true))
  | .tax23304z1 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23304z1 (TaxLaw.CompanyGroupLaw.demandContract 3 true))
  | .tax23305z1 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23305z1 (TaxLaw.CompanyGroupLaw.threeDays false none))
  | .tax23305z5 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23305z5 ⟨false,true,false,false,true,true⟩)
  | .tax23310 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23310 (TaxLaw.CompanyGroupLaw.discoveredAssets false))
  | .tax23311 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23311 (TaxLaw.CompanyGroupLaw.discoveredAssets true))
  | .tax23361 => interpretationOf library returnAndPowersCode returnAndPowersPlan
      .returnAndPowers .returnAndPowers returnAndPowers_every_paragraph (.tax23361 (TaxLaw.CompanyGroupLaw.railSample 80 false).facts)
  | .tax23400 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax23400 .electingS)
  | .tax17063 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax17063 (TaxLaw.MinimumLaw.historyOf false))
  | .tax23453 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax23453 (TaxLaw.MinimumLaw.historyOf true))
  | .tax23455 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax23455 ⟨2025,TaxLaw.MinimumLaw.banking .bank,true,false,false⟩)
  | .tax23456 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax23456 fallingEarnings)
  | .tax23457 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax23457 TaxLaw.MinimumLaw.noBond)
  | .tax23459 => interpretationOf library minimumReturnsCACode minimumReturnsCAPlan
      .minimumReturnsCA .minimumReturnsCA minimumReturnsCA_every_paragraph (.tax23459 263)
  | .tax23800z5 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23800z5 (oneSubLastDay 20250101))
  | .tax23801 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23801 (groupOnDate 20250820))
  | .tax23802 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23802 (stateSRentalTrial false))
  | .tax23802z5 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23802z5 stateOwnerItems)
  | .tax23803 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23803 (creditWhenS true))
  | .tax23806 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23806 (TaxLaw.SubSLaw.choice338 true))
  | .tax23809 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23809 stateSixthYear)
  | .tax23811 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23811 (passiveExample 120))
  | .tax23813 => interpretationOf library sStateTaxesCode sStateTaxesPlan
      .sStateTaxes .sStateTaxes sStateTaxes_every_paragraph (.tax23813 (TaxLaw.SubSLaw.finding 119 false))
  | .tax24601 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24601 ⟨1,false,"IRC as applicable to 2025","IRC on 2025-01-01"⟩)
  | .tax17502 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax17502 (oldEmployeeOption 9999))
  | .tax24602 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24602 (oldEmployeeOption 9999))
  | .tax24611 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24611 ⟨2025,false,true,90000,14000⟩)
  | .tax24631 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24631 weekEnding)
  | .tax24633z5 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24633z5 (partnerSale 1))
  | .tax24634 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24634 (TaxLaw.AccountingYear.stateShort true))
  | .tax24636 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24636 shortChapterTrial)
  | .tax24651 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24651 (TaxLaw.EntityIncomeLaw.movingToAccrual true))
  | .tax24652 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24652 (stateMethodAt .farming 1))
  | .tax24652z5 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24652z5 (⟨19980630,19970701,180001,1,1000,14801⟩,true))
  | .tax24652z6 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24652z6 (stateMethodAt .suspense 1))
  | .tax24654 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24654 (stateMethodAt .cash 1))
  | .tax24661z3 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24661z3 farmPayment)
  | .tax17552z3y20023422 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax17552z3y20023422 farmPayment)
  | .tax17552z3y20023522 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax17552z3y20023522 farmPayment)
  | .tax24685 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24685 ⟨true,true,56500,48000,3⟩)
  | .tax24685z5 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24685z5 (TaxLaw.AnnualTaxLaw.yearOfPayment 0))
  | .tax17563z5y20023424 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax17563z5y20023424 (TaxLaw.AnnualTaxLaw.yearOfPayment 0))
  | .tax17563z5y20023524 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax17563z5y20023524 (TaxLaw.AnnualTaxLaw.yearOfPayment 0))
  | .tax24710 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24710 (markFromStateBasis true))
  | .tax17570 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax17570 (markFromStateBasis true))
  | .tax24721 => interpretationOf library deferredStateMethodsCode deferredStateMethodsPlan
      .deferredStateMethods .deferredStateMethods deferredStateMethods_every_paragraph (.tax24721 ⟨true,true,55000,-7000,4,true,true⟩)
  | .tax24667 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24667 (saleInOneYear false))
  | .tax24672 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24672 ⟨true,false,false,2025,20251031,700000⟩)
  | .tax24673z2 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24673z2 augustProject)
  | .tax17564 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax17564 augustProject)
  | .tax24674 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24674 discountAccounts)
  | .tax24676 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24676 (TaxLaw.EntityIncomeLaw.subscriptionExit 15, false))
  | .tax24676z5 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24676z5 (newPublisher true))
  | .tax24677 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24677 (TaxLaw.Accounts.damages 3000 true))
  | .tax24678 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24678 twoYearAntitrust)
  | .tax24690 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24690 (specialFundHere true))
  | .tax24692 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24692 (rentSaleBook false))
  | .tax17561 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax17561 (rentSaleBook false))
  | .tax24693 => interpretationOf library stateIncomePeriodsCode stateIncomePeriodsPlan
      .stateIncomePeriods .stateIncomePeriods stateIncomePeriods_every_paragraph (.tax24693 (specialFundHere false))
  | .tax24871 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24871 (investmentBaseTrial 26000))
  | .tax24872 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24872 eighthSale)
  | .tax24872z4 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24872z4 (⟨false,true,false,200,200,25000⟩,⟨true,true,false⟩))
  | .tax24872z6 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24872z6 ⟨2025,false,.revoked,some 2018⟩)
  | .tax24872z7 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24872z7 ⟨20250101,25000,25000,false,true⟩)
  | .tax24875 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24875 true)
  | .tax24876 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24876 .inflationActAMTreference)
  | .tax17088z1 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax17088z1 .inflationActAMTreference)
  | .tax24901 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24901 (dispositionOfLife false))
  | .tax24905 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24905 (TaxLaw.Overseas.forwardFX false))
  | .tax17078 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax17078 (TaxLaw.Overseas.forwardFX false))
  | .tax24911 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24911 bargainLot)
  | .tax24914 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24914 (⟨2025,5,1⟩,.giftFromLastNongiftOwner (.known 60000) 55000))
  | .tax24915 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24915 TaxLaw.ReplacementLaw.jointGift)
  | .tax24916 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24916 ⟨.wear true 2025 0 1700 2300 (some 2100),false,true,0⟩)
  | .tax24918 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24918 canceledInGroup)
  | .tax24962 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24962 (.earlier TaxLaw.ExchangeGainLaw.began1936))
  | .tax24966 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24966 dividendOnCommonShares)
  | .tax24990z4 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24990z4 (soldBySOwner false))
  | .tax24990z5 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24990z5 (TaxLaw.CarryLaw.firmCapital .ordinary))
  | .tax24990z6 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24990z6 (stateLogo true))
  | .tax18165 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax18165 (stateLogo false))
  | .tax24993 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax24993 (oldCareContract 62))
  | .tax18180 => interpretationOf library taxableCaliforniaAssetsCode taxableCaliforniaAssetsPlan
      .taxableCaliforniaAssets .taxableCaliforniaAssets taxableCaliforniaAssets_every_paragraph (.tax18180 (oldCareContract 62))

def catalog : List Code := [
  .tax17276, .tax24416, .tax25108, .tax17276z1, .tax24416z1,
  .tax17276z4, .tax24416z4, .tax17276z7, .tax24416z7, .tax17276z3,
  .tax24416z3, .tax24416z21, .tax24416z23, .tax24416z24, .tax23003,
  .tax23031, .tax23038, .tax23038z5, .tax23040z1, .tax23041,
  .tax23042, .tax23045, .tax23045z6, .tax23046z5, .tax23051z5,
  .tax23051z7, .tax23058, .tax23060, .tax23301, .tax23302,
  .tax23304z1, .tax23305z1, .tax23305z5, .tax23310, .tax23311,
  .tax23361, .tax23400, .tax17063, .tax23453, .tax23455,
  .tax23456, .tax23457, .tax23459, .tax23800z5, .tax23801,
  .tax23802, .tax23802z5, .tax23803, .tax23806, .tax23809,
  .tax23811, .tax23813, .tax24601, .tax17502, .tax24602,
  .tax24611, .tax24631, .tax24633z5, .tax24634, .tax24636,
  .tax24651, .tax24652, .tax24652z5, .tax24652z6, .tax24654,
  .tax24661z3, .tax17552z3y20023422, .tax17552z3y20023522, .tax24685, .tax24685z5,
  .tax17563z5y20023424, .tax17563z5y20023524, .tax24710, .tax17570, .tax24721,
  .tax24667, .tax24672, .tax24673z2, .tax17564, .tax24674,
  .tax24676, .tax24676z5, .tax24677, .tax24678, .tax24690,
  .tax24692, .tax17561, .tax24693, .tax24871, .tax24872,
  .tax24872z4, .tax24872z6, .tax24872z7, .tax24875, .tax24876,
  .tax17088z1, .tax24901, .tax24905, .tax17078, .tax24911,
  .tax24914, .tax24915, .tax24916, .tax24918, .tax24962,
  .tax24966, .tax24990z4, .tax24990z5, .tax24990z6, .tax18165,
  .tax24993, .tax18180]
end TaxLaw.CorporateEarningsEnterpriseLossCarryLaw
