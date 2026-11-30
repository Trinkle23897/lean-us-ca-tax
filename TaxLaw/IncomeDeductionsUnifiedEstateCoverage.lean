import TaxLaw.IncomeDeductionsUnifiedEstateRules
namespace TaxLaw.IncomeDeductionsUnifiedEstateLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def unifiedEstateCode : EstateMeasure → Code
  | .decedent2001 .. => .decedent2001
  | .unused2010 .. => .unused2010
  | .value2051 .. => .value2051
  | .file6018 .. => .file6018
  | .due6075 .. => .due6075
  | .gifts13301 .. => .gifts13301
  | .pickup13302 .. => .pickup13302
  | .mandate13303 .. => .mandate13303
  | .multi13303 .. => .multi13303
  | .credit13304 .. => .credit13304

theorem unifiedEstate_every_paragraph (x : EstateMeasure) :
    coveredRows (estatePayable x) (unifiedEstateCode x).words ∧
    consequence ⟨unifiedEstateCode x,some true,.unifiedEstate x⟩ = .effect (.unifiedEstate (decidePlan (estatePayable x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deathCreditsCode : DeathCredits → Code
  | .earlier2012 .. => .earlier2012
  | .deaths2013 .. => .deaths2013
  | .country2014 .. => .country2014
  | .residual2015 .. => .residual2015
  | .refund2016 .. => .refund2016

theorem deathCredits_every_paragraph (x : DeathCredits) :
    coveredRows (offsetPlans x) (deathCreditsCode x).words ∧
    consequence ⟨deathCreditsCode x,some true,.deathCredits x⟩ = .effect (.deathCredits (decidePlan (offsetPlans x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def homeOwnerAidCode : DwellingAidTest → Code
  | .title20501 .. => .title20501
  | .cross20502 .. => .cross20502
  | .claimant20503 .. => .claimant20503
  | .claimant20504 .. => .claimant20504
  | .claimant20505 .. => .claimant20505
  | .claimant20506 .. => .claimant20506
  | .claimant20507 .. => .claimant20507
  | .home20508 .. => .home20508
  | .boat20508 .. => .boat20508
  | .occupy20509 .. => .occupy20509
  | .payment20510 .. => .payment20510
  | .family20511 .. => .family20511
  | .accrued20512 .. => .accrued20512
  | .partial20513 .. => .partial20513
  | .threshold20514 .. => .threshold20514
  | .both20541 .. => .both20541
  | .who20542 .. => .who20542
  | .owners20543 .. => .owners20543
  | .tenants20544 .. => .tenants20544
  | .offset20561 .. => .offset20561
  | .waiver20562 .. => .waiver20562
  | .time20563 .. => .time20563
  | .priority20564 .. => .priority20564

theorem homeOwnerAid_every_paragraph (x : DwellingAidTest) :
    coveredRows (aidByLine x) (homeOwnerAidCode x).words ∧
    consequence ⟨homeOwnerAidCode x,some true,.homeOwnerAid x⟩ = .effect (.homeOwnerAid (decidePlan (aidByLine x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownerDeferralCode : DeferralFiling → Code
  | .post20581 .. => .post20581
  | .post20582 .. => .post20582
  | .post20583 .. => .post20583
  | .post20584 .. => .post20584
  | .post20585 .. => .post20585
  | .post20586 .. => .post20586
  | .post20601 .. => .post20601
  | .post20602 .. => .post20602
  | .post20603 .. => .post20603
  | .post20605 .. => .post20605
  | .post20621 .. => .post20621
  | .post20622 .. => .post20622
  | .post20625 .. => .post20625
  | .post20626 .. => .post20626
  | .post20627 .. => .post20627
  | .post20628 .. => .post20628
  | .post20629 .. => .post20629
  | .post20630 .. => .post20630
  | .post20630_5 .. => .post20630_5
  | .post20632 .. => .post20632
  | .post20634 .. => .post20634
  | .post20635 .. => .post20635
  | .post20636 .. => .post20636
  | .post20637 .. => .post20637
  | .post20638 .. => .post20638
  | .post20639 .. => .post20639
  | .post20639_1 .. => .post20639_1
  | .post20639_2 .. => .post20639_2
  | .post20639_4 .. => .post20639_4
  | .post20639_5 .. => .post20639_5
  | .post20639_6 .. => .post20639_6
  | .post20639_7 .. => .post20639_7
  | .post20639_8 .. => .post20639_8
  | .post20639_9 .. => .post20639_9
  | .post20639_10 .. => .post20639_10
  | .post20639_11 .. => .post20639_11
  | .post20639_12 .. => .post20639_12
  | .post20639_13 .. => .post20639_13
  | .post20640 .. => .post20640
  | .post20640_1 .. => .post20640_1
  | .post20640_2 .. => .post20640_2
  | .post20640_3 .. => .post20640_3
  | .post20640_4 .. => .post20640_4
  | .post20640_5 .. => .post20640_5
  | .post20640_6 .. => .post20640_6
  | .post20640_7 .. => .post20640_7
  | .post20640_8 .. => .post20640_8
  | .post20640_9 .. => .post20640_9
  | .post20640_10 .. => .post20640_10
  | .post20640_11 .. => .post20640_11
  | .post20640_12 .. => .post20640_12
  | .post20641 .. => .post20641
  | .post20641_5 .. => .post20641_5
  | .post20642 .. => .post20642
  | .post20643 .. => .post20643
  | .post20644 .. => .post20644
  | .post20644_5 .. => .post20644_5
  | .post20645 .. => .post20645
  | .post20645_1 .. => .post20645_1
  | .post20645_5 .. => .post20645_5
  | .post20645_6 .. => .post20645_6
  | .post20645_7 .. => .post20645_7
  | .post20645_9 .. => .post20645_9
  | .post20646 .. => .post20646

theorem ownerDeferral_every_paragraph (x : DeferralFiling) :
    coveredRows (ptpByLine x) (ownerDeferralCode x).words ∧
    consequence ⟨ownerDeferralCode x,some true,.ownerDeferral x⟩ = .effect (.ownerDeferral (decidePlan (ptpByLine x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .decedent2001 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.decedent2001 (splitIncluded))
  | .unused2010 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.unused2010 ((survivorCase true).first))
  | .value2051 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.value2051 ((survivorCase true).first))
  | .file6018 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.file6018 (filingAtDeath))
  | .due6075 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.due6075 (filingAtDeath))
  | .gifts13301 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.gifts13301 (stateEstateExample 2025))
  | .pickup13302 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.pickup13302 (stateEstateExample 2004))
  | .mandate13303 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.mandate13303 (true))
  | .multi13303 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.multi13303 (stateEstateExample 1989))
  | .credit13304 => interpretationOf library unifiedEstateCode estatePayable
      .unifiedEstate .unifiedEstate unifiedEstate_every_paragraph (.credit13304 (stateEstateExample 2004))
  | .earlier2012 => interpretationOf library deathCreditsCode offsetPlans
      .deathCredits .deathCredits deathCredits_every_paragraph (.earlier2012 (oldEstateExample))
  | .deaths2013 => interpretationOf library deathCreditsCode offsetPlans
      .deathCredits .deathCredits deathCredits_every_paragraph (.deaths2013 (priorExample true))
  | .country2014 => interpretationOf library deathCreditsCode offsetPlans
      .deathCredits .deathCredits deathCredits_every_paragraph (.country2014 (twoCountries))
  | .residual2015 => interpretationOf library deathCreditsCode offsetPlans
      .deathCredits .deathCredits deathCredits_every_paragraph (.residual2015 (⟨true,120000,100000,⟨2030,6,1⟩,⟨2030,5,30⟩,⟨2030,5,31⟩⟩))
  | .refund2016 => interpretationOf library deathCreditsCode offsetPlans
      .deathCredits .deathCredits deathCredits_every_paragraph (.refund2016 (⟨24000,12000,true,500,320⟩))
  | .title20501 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.title20501 (.assistance))
  | .cross20502 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.cross20502 (false))
  | .claimant20503 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.claimant20503 (housePeople))
  | .claimant20504 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.claimant20504 (housePeople))
  | .claimant20505 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.claimant20505 (housePeople))
  | .claimant20506 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.claimant20506 (housePeople))
  | .claimant20507 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.claimant20507 (housePeople))
  | .home20508 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.home20508 (floatingHouse))
  | .boat20508 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.boat20508 (floatingHouse))
  | .occupy20509 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.occupy20509 (⟨true,true,false,true,true⟩))
  | .payment20510 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.payment20510 (partialRental))
  | .family20511 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.family20511 (sharedHomeTax))
  | .accrued20512 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.accrued20512 (⟨⟨2001,6,30⟩,92500,340000,680000,none,true,false,false⟩))
  | .partial20513 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.partial20513 (partialRental))
  | .threshold20514 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.threshold20514 ({aid2001 with baseYear := 2002, factorsFromJuneChanges := [(103,100)]}))
  | .both20541 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.both20541 (⟨withAbsence housePeople,true,some true⟩))
  | .who20542 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.who20542 (aidHeirs))
  | .owners20543 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.owners20543 (aid2001))
  | .tenants20544 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.tenants20544 (aid2001))
  | .offset20561 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.offset20561 (aidOffset))
  | .waiver20562 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.waiver20562 (⟨false,true,true,false⟩))
  | .time20563 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.time20563 ((aidTrial none).timing))
  | .priority20564 => interpretationOf library homeOwnerAidCode aidByLine
      .homeOwnerAid .homeOwnerAid homeOwnerAid_every_paragraph (.priority20564 ((aidOffset,true)))
  | .post20581 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20581 (.ordinary))
  | .post20582 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20582 (false))
  | .post20583 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20583 (Postponement.additionalDebt 1))
  | .post20584 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20584 ((ceilingCase 2026 0).bill))
  | .post20585 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20585 (⟨2026,5700200,none,none⟩))
  | .post20586 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20586 (⟨[5,9],some 9,some 5,none⟩))
  | .post20601 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20601 (ceilingCase 2026 0))
  | .post20602 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20602 (ceilingCase 2026 0))
  | .post20603 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20603 ((true,true)))
  | .post20605 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20605 (⟨false,false,false,true,43900⟩))
  | .post20621 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20621 (ceilingCase 2026 0))
  | .post20622 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20622 (firstOctoberCase.calendar))
  | .post20625 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20625 (.cooperative))
  | .post20626 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20626 (false))
  | .post20627 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20627 (Postponement.shareCase 8000))
  | .post20628 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20628 (Postponement.shareCase 8000))
  | .post20629 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20629 (Postponement.shareCase 8000))
  | .post20630 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20630 (Postponement.notRecognized))
  | .post20630_5 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20630_5 (Postponement.shareCase 8000))
  | .post20632 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20632 (400000))
  | .post20634 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20634 (ptpDue))
  | .post20635 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20635 ((⟨400000,3000⟩,⟨12,410000,10000,4000⟩)))
  | .post20636 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20636 ((true,400000,410000)))
  | .post20637 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20637 (ptpDue))
  | .post20638 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20638 ((true,⟨400000,20000⟩,3400)))
  | .post20639 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639 (.manufactured))
  | .post20639_1 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_1 ((false,false)))
  | .post20639_2 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_2 (⟨true,⟨1976,6,15⟩,true,true⟩))
  | .post20639_4 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_4 (Postponement.movable false))
  | .post20639_5 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_5 (propertyPledge true))
  | .post20639_6 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_6 (Postponement.movable false))
  | .post20639_7 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_7 ((true,true)))
  | .post20639_8 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_8 (firstOctoberCase.calendar))
  | .post20639_9 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_9 (Postponement.movable false))
  | .post20639_10 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_10 (400000))
  | .post20639_11 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_11 (ptpDue))
  | .post20639_12 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_12 (ptpDue))
  | .post20639_13 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20639_13 (⟨2019,7,1⟩))
  | .post20640 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640 (.possessory))
  | .post20640_1 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_1 ((false,false)))
  | .post20640_2 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_2 (Postponement.easementCase 31))
  | .post20640_3 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_3 (Postponement.easementCase 30))
  | .post20640_4 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_4 (Postponement.easementCase 31))
  | .post20640_5 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_5 (propertyPledge false))
  | .post20640_6 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_6 (⟨Postponement.easementCase 31,true,true,false,⟨2026,4,30⟩⟩))
  | .post20640_7 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_7 ((true,true)))
  | .post20640_8 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_8 (firstOctoberCase.calendar))
  | .post20640_9 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_9 (Postponement.easementCase 31))
  | .post20640_10 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_10 (400000))
  | .post20640_11 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_11 (ptpDue))
  | .post20640_12 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20640_12 (ptpDue))
  | .post20641 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20641 (.assistance))
  | .post20641_5 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20641_5 ((.ordinary,2026,true,⟨2027,6,30⟩)))
  | .post20642 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20642 (false))
  | .post20643 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20643 ((true,false)))
  | .post20644 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20644 ((400000,350000,true)))
  | .post20644_5 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20644_5 (400000))
  | .post20645 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20645 (⟨.assistance,false,true,false,true,false⟩))
  | .post20645_1 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20645_1 (⟨.ordinary,false,true,false,true,false⟩))
  | .post20645_5 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20645_5 (delayHome))
  | .post20645_6 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20645_6 (⟨.cooperative,true,420000,380000,1600⟩))
  | .post20645_7 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20645_7 (bankDeposit))
  | .post20645_9 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20645_9 (bankDeposit))
  | .post20646 => interpretationOf library ownerDeferralCode ptpByLine
      .ownerDeferral .ownerDeferral ownerDeferral_every_paragraph (.post20646 ((2026,⟨2026,6,30⟩,none)))

def catalog : List Code := [
  .decedent2001, .unused2010, .value2051, .file6018, .due6075,
  .gifts13301, .pickup13302, .mandate13303, .multi13303, .credit13304,
  .earlier2012, .deaths2013, .country2014, .residual2015, .refund2016,
  .title20501, .cross20502, .claimant20503, .claimant20504, .claimant20505,
  .claimant20506, .claimant20507, .home20508, .boat20508, .occupy20509,
  .payment20510, .family20511, .accrued20512, .partial20513, .threshold20514,
  .both20541, .who20542, .owners20543, .tenants20544, .offset20561,
  .waiver20562, .time20563, .priority20564, .post20581, .post20582,
  .post20583, .post20584, .post20585, .post20586, .post20601,
  .post20602, .post20603, .post20605, .post20621, .post20622,
  .post20625, .post20626, .post20627, .post20628, .post20629,
  .post20630, .post20630_5, .post20632, .post20634, .post20635,
  .post20636, .post20637, .post20638, .post20639, .post20639_1,
  .post20639_2, .post20639_4, .post20639_5, .post20639_6, .post20639_7,
  .post20639_8, .post20639_9, .post20639_10, .post20639_11, .post20639_12,
  .post20639_13, .post20640, .post20640_1, .post20640_2, .post20640_3,
  .post20640_4, .post20640_5, .post20640_6, .post20640_7, .post20640_8,
  .post20640_9, .post20640_10, .post20640_11, .post20640_12, .post20641,
  .post20641_5, .post20642, .post20643, .post20644, .post20644_5,
  .post20645, .post20645_1, .post20645_5, .post20645_6, .post20645_7,
  .post20645_9, .post20646]
end TaxLaw.IncomeDeductionsUnifiedEstateLaw
