import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Law
open Lean

inductive Code where
  | restartingCA4337
  | abstractFormCA4372
  | postEachCA4373
  | certifyCA4374
  | correctCA4375
  | evidenceCA4376
  | presumedSatisfiedCA4378
  | afterOmissionCA4379
  | penaltyAssignedCA4502
  | dateAttachedCA4503
  | remainsCA4504
  | earmarkCA4512
  | owedLimitCA4513
  | eligibleCA4521
  | collectionsEntryCA4522
  | endCollectionCA4525
  | listCertificateCA4529
  | transferCA4530
  | statePortionCA4651_2
  | accountsCA4651_4
  | currentCA4653
  | federalLieuCA4653_2
  | delinquentListCostCA4653_8
  | currentMovableCA4655
  | movablePenaltyCA4655_4
  | priorAssessmentCA4656_1
  | priorTaxCA4656
  | holdPlanCA4656_6
  | distributionOnTerminationCA4656_7
  | delinquentMovableCA4658
  | lateMovablePenaltyCA4658_4
  | trustTaxCA4671
  | trustAssessmentCA4671_3
  | notifyCostCA4672_2
  | releasedCA4674
  | stopAgencyCA4702_7
  | orangeReserveCA4703_3
  | stillExtendCA4704
  | firstSecondCA4706
  | advanceAssessmentCA4713_5
  | limitsOnWithdrawalCA4714
  | depositoryCA4715
  | floorMandatoryCA4716
  | retroactivityCA5096_5
  | notImpoundedCA5097_03
  | veteranCorrectionCA5097_3
  | mayIncludeCA5099
  | stateMoneyCA5100
  | fundSourceCA5101
  | moveToCountyCA5102
  | creditInsteadCA5103
  | chargesBaseCA5106
  | includeChargesCA5107
  | automaticVeteransCA5108
  | partOnlyCA5143
  | judgmentCA5144
  | precedenceCA5149
  | lateBaseCA5149_5
  | courtInterestCA5150_5
  | ancillaryFeesCA5152
  | impoundedInterestCA5153
  | evidenceCA5170
  | registrationPeriodCA10705
  | distributionCA10706
  | subjectCA10751
  | nevadaCA10752_7
  | specialCA10753_5
  | irpCA10754_1
  | prorationCA10755
  | restartCA10756
  | appliesCA10767
  | exceptedCA10768
  | lateCA10769
  | tribalCA10781_1
  | ownershipCA10781
  | campusCA10786
  | airPatrolCA10787
  | receiptCA10852
  | delinquentCA10853
  | dishonorCA10854_1
  | codePenaltyCA10854
  | repossessedCA10857
  | lienCA10876
  | remedyCA10877
  | errorCA10901
  | agencyCA10951
  | staffCA10952
  | coachGeneralCA11003_1
  | cityExclusionCA11005_2
  | electionCA11005_5
  | personCA11204
  | classCA11206
  | inLieuCA11252
  | reportTimeCA11272
  | valueCA11291
  | estimateCA11311
  | serviceCA11312
  | redetermineCA11314
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .restartingCA4337 => "4337"
  | .abstractFormCA4372 => "4372"
  | .postEachCA4373 => "4373"
  | .certifyCA4374 => "4374"
  | .correctCA4375 => "4375"
  | .evidenceCA4376 => "4376"
  | .presumedSatisfiedCA4378 => "4378"
  | .afterOmissionCA4379 => "4379"
  | .penaltyAssignedCA4502 => "4502"
  | .dateAttachedCA4503 => "4503"
  | .remainsCA4504 => "4504"
  | .earmarkCA4512 => "4512"
  | .owedLimitCA4513 => "4513"
  | .eligibleCA4521 => "4521"
  | .collectionsEntryCA4522 => "4522"
  | .endCollectionCA4525 => "4525"
  | .listCertificateCA4529 => "4529"
  | .transferCA4530 => "4530"
  | .statePortionCA4651_2 => "4651.2"
  | .accountsCA4651_4 => "4651.4"
  | .currentCA4653 => "4653"
  | .federalLieuCA4653_2 => "4653.2"
  | .delinquentListCostCA4653_8 => "4653.8"
  | .currentMovableCA4655 => "4655"
  | .movablePenaltyCA4655_4 => "4655.4"
  | .priorAssessmentCA4656_1 => "4656.1"
  | .priorTaxCA4656 => "4656"
  | .holdPlanCA4656_6 => "4656.6"
  | .distributionOnTerminationCA4656_7 => "4656.7"
  | .delinquentMovableCA4658 => "4658"
  | .lateMovablePenaltyCA4658_4 => "4658.4"
  | .trustTaxCA4671 => "4671"
  | .trustAssessmentCA4671_3 => "4671.3"
  | .notifyCostCA4672_2 => "4672.2"
  | .releasedCA4674 => "4674"
  | .stopAgencyCA4702_7 => "4702.7"
  | .orangeReserveCA4703_3 => "4703.3"
  | .stillExtendCA4704 => "4704"
  | .firstSecondCA4706 => "4706"
  | .advanceAssessmentCA4713_5 => "4713.5"
  | .limitsOnWithdrawalCA4714 => "4714"
  | .depositoryCA4715 => "4715"
  | .floorMandatoryCA4716 => "4716"
  | .retroactivityCA5096_5 => "5096.5"
  | .notImpoundedCA5097_03 => "5097.03"
  | .veteranCorrectionCA5097_3 => "5097.3"
  | .mayIncludeCA5099 => "5099"
  | .stateMoneyCA5100 => "5100"
  | .fundSourceCA5101 => "5101"
  | .moveToCountyCA5102 => "5102"
  | .creditInsteadCA5103 => "5103"
  | .chargesBaseCA5106 => "5106"
  | .includeChargesCA5107 => "5107"
  | .automaticVeteransCA5108 => "5108"
  | .partOnlyCA5143 => "5143"
  | .judgmentCA5144 => "5144"
  | .precedenceCA5149 => "5149"
  | .lateBaseCA5149_5 => "5149.5"
  | .courtInterestCA5150_5 => "5150.5"
  | .ancillaryFeesCA5152 => "5152"
  | .impoundedInterestCA5153 => "5153"
  | .evidenceCA5170 => "5170"
  | .registrationPeriodCA10705 => "10705"
  | .distributionCA10706 => "10706"
  | .subjectCA10751 => "10751"
  | .nevadaCA10752_7 => "10752.7"
  | .specialCA10753_5 => "10753.5"
  | .irpCA10754_1 => "10754.1"
  | .prorationCA10755 => "10755"
  | .restartCA10756 => "10756"
  | .appliesCA10767 => "10767"
  | .exceptedCA10768 => "10768"
  | .lateCA10769 => "10769"
  | .tribalCA10781_1 => "10781.1"
  | .ownershipCA10781 => "10781"
  | .campusCA10786 => "10786"
  | .airPatrolCA10787 => "10787"
  | .receiptCA10852 => "10852"
  | .delinquentCA10853 => "10853"
  | .dishonorCA10854_1 => "10854.1"
  | .codePenaltyCA10854 => "10854"
  | .repossessedCA10857 => "10857"
  | .lienCA10876 => "10876"
  | .remedyCA10877 => "10877"
  | .errorCA10901 => "10901"
  | .agencyCA10951 => "10951"
  | .staffCA10952 => "10952"
  | .coachGeneralCA11003_1 => "11003.1"
  | .cityExclusionCA11005_2 => "11005.2"
  | .electionCA11005_5 => "11005.5"
  | .personCA11204 => "11204"
  | .classCA11206 => "11206"
  | .inLieuCA11252 => "11252"
  | .reportTimeCA11272 => "11272"
  | .valueCA11291 => "11291"
  | .estimateCA11311 => "11311"
  | .serviceCA11312 => "11312"
  | .redetermineCA11314 => "11314"

def Code.words : Code → List String
  -- CA:4337@RTC4337.199099210
  | .restartingCA4337 =>
    ["When payment of delinquent taxes in installments on any property was started under any provision of law and payment of delinquent taxes in installments on the property is later started after default in payment, there shall be credited on the amount payable the total amount of back taxes paid during the course of the defaulted plan or plans, including an allowance for interest paid pursuant to Section 4221. This credit is in addition to and not a substitute for the payment of any part of any installment payable and shall be allowed after the first installment is paid."]
  -- CA:4372@RTC4372.1949241
  | .abstractFormCA4372 =>
    ["The abstract list shall contain all information in the rolls from which it is prepared relating to unpaid items and shall be in such form, to be approved by the Controller, as may be most easily and accurately used in effecting the redemption of property thereon."]
  -- CA:4373@RTC4373.198531659
  | .postEachCA4373 =>
    ["Each year after property becomes tax defaulted by operation of law, the tax collector shall insert in the abstract list, or prepare an abstract list of, unpaid items from the roll in which the tax-defaulted properties are recorded."]
  -- CA:4374@RTC4374.1949241
  | .certifyCA4374 =>
    ["Upon completion of any abstract list or the insertion of new information therein the auditor shall certify thereon that it contains a true and correct statement of all information relating to property on which all or any part of the taxes are unpaid which is contained in the rolls specified by the auditor in the certificate. All entries formerly required by law to be made on the specified rolls shall thereafter be made on the abstract lists."]
  -- CA:4375@RTC4375.1945694
  | .correctCA4375 =>
    ["When defects in description or form or clerical errors occur because of the preparation of the abstract list, they may be corrected on the abstract list under the same conditions, except as to time, and in the same manner as they would be corrected if they occurred on any secured roll or delinquent roll."]
  -- CA:4376@RTC4376.19741101
  | .evidenceCA4376 =>
    ["The abstract list, or a copy certified by the tax collector, showing unpaid taxes against any property, is prima facie evidence of the assessment, the property assessed, the delinquency, the amount of taxes due and unpaid, and that there has been compliance with all forms of law relating to assessment, equalization, and levy of the taxes."]
  -- CA:4378@RTC4378.198531660
  | .presumedSatisfiedCA4378 =>
    ["Upon the destruction of the delinquent tax roll and the original secured roll pursuant to Section 4377, any property or interest therein which theretofore became delinquent but does not appear in the abstract list shall conclusively be presumed to have been redeemed and the delinquency satisfied and any notices of tax default and power of sale canceled, unless there then appears of record in the proper county a tax deed on sale thereof pursuant to this division. However, the conclusive presumption of payment and redemption prior to sale pursuant to this division shall not apply as against a tax deed issued within one year prior to the destruction of the delinquent tax roll and original secured roll, unless the tax deed was not recorded, in the proper county, within one year after the date of the deed."]
  -- CA:4379@RTC4379.198531661
  | .afterOmissionCA4379 =>
    ["No proceeding or defense based upon a right or claim under a tax deed issued pursuant to this division upon property or any interest therein not appearing upon the abstract list shall be maintained or asserted after the destruction of the delinquent tax roll and original secured roll pursuant to Section 4377 unless the tax deed was recorded in the proper county at the date of the destruction or within one year after the date of the deed, whichever is later. If the proceeding or defense is barred by this section, the only recourse of the grantee in the tax deed, or the grantee’s successor in interest, shall be to obtain a refund in the manner prescribed in Section 3729 upon claim made within one year after the bar arises."]
  -- CA:4502@RTC4502.19951897
  | .penaltyAssignedCA4502 =>
    ["“Assigned penalties” means, with respect to any taxes and assessments assigned pursuant to a tax certificate, any and all penalties related thereto which are or may be payable pursuant to Sections 2617, 2618, 2704, 2705, 2759, 2760, 2761, 2762, and 4103."]
  -- CA:4503@RTC4503.19951897
  | .dateAttachedCA4503 =>
    ["“Delinquency date” means the date on which a delinquency penalty attaches to taxes pursuant to Section 75.52, 2617, 2618, 2704, 2705, 2759, 2760, 2761, or 2762, as applicable."]
  -- CA:4504@RTC4504.19951897
  | .remainsCA4504 =>
    ["“Secured roll property” means property that remains on the secured roll after taxes thereon have been declared in default."]
  -- CA:4512@RTC4512.19951897
  | .earmarkCA4512 =>
    ["In each county that elects to sell tax certificates, there shall be created a Tax Certificate Redemption Fund. Moneys in the Tax Certificate Redemption Fund shall be used exclusively for the purposes described in Section 4527."]
  -- CA:4513@RTC4513.19951897
  | .owedLimitCA4513 =>
    ["Nothing in this part shall reduce, change, affect, or otherwise alter the rights of any property owner or taxpayer that exist in the absence of this part. Under no circumstances shall the property owner or taxpayer be required to pay more than would have been owed if the sale of a tax certificate had not occurred."]
  -- CA:4521@RTC4521.19951897
  | .eligibleCA4521 =>
    ["Commencing no earlier than the date the property is declared in default, the tax collector may offer for sale as provided in Section 4511 tax certificates for those defaulted taxes in connection with that secured roll property or that property on the supplemental roll, along with any defaulted taxes for any previous year that have not previously been sold."]
  -- CA:4522@RTC4522.19951897
  | .collectionsEntryCA4522 =>
    ["For purposes of Chapter 1A (commencing with Section 4653) and Chapter 3 (commencing with Section 4701) of Part 8, the receipt by the tax collector of the proceeds of the sale of a tax certificate shall be deemed to be the receipt by the tax collector of the due and unpaid taxes and assessments specified in that tax certificate and, if in excess of that amount, the related delinquency penalty set forth in Section 2617, 2618, 2704, 2705, 2759, 2760, 2761, or 2762. The provisions of this part shall not be construed as removing any lien for taxes or extinguishing any unpaid taxes or assessments or fees, penalties, costs, or other amounts related thereto."]
  -- CA:4525@RTC4525.19966997
  | .endCollectionCA4525 =>
    ["The tax collector may stop the collection of amounts in respect of a delinquency by the holder of a tax certificate at any time by canceling that tax certificate and paying to the holder of that tax certificate from amounts on deposit in the Tax Certificate Redemption Fund the amount owed in respect of that delinquency. This action may be taken at the sole discretion of the tax collector."]
  -- CA:4529@RTC4529.19951897
  | .listCertificateCA4529 =>
    ["The tax collector shall make and maintain the tax certificate record which shall be a list of all the tax certificates sold, showing the date of the sale, a description of the parcel, the name of the purchaser (or the successor), the purchase price, the amount of any payments received by the holder, and how those amounts were applied to the taxes, assessments, and assigned penalties."]
  -- CA:4530@RTC4530.19951897
  | .transferCA4530 =>
    ["Any tax certificate may be transferred at any time before it is canceled by endorsement by the tax collector, if the tax certificate is held in physical form, or by electronic transfer, if that tax certificate is held on book-entry form. The tax collector shall modify the tax certificate to indicate the new holder. The official endorsement of a tax certificate by the tax collector with the date and its entry on the tax certificate record, together with a notation showing the new holder, shall be sufficient evidence of the assignment of the tax certificate."]
  -- CA:4651.2@RTC4651.2.1951430
  | .statePortionCA4651_2 =>
    ["Unless otherwise provided by law, any amount distributed to the State pursuant to this part shall be deposited in the State General Fund."]
  -- CA:4651.4@RTC4651.4.1953270
  | .accountsCA4651_4 =>
    ["The county treasurer and the county auditor shall each keep an accurate account of money received which is to be distributed and shall, at the time the treasurer is required to settle with the State for money in his possession belonging to the State, make a detailed, verified report to the Controller, in the form prescribed by the Controller, of all amounts distributed to the State."]
  -- CA:4653@RTC4653.1951430
  | .currentCA4653 =>
    ["As used in this chapter, “taxes” includes all taxes, assessments, installments of assessments charged on the current secured roll, and payments in lieu of taxes on property belonging to the United States."]
  -- CA:4653.2@RTC4653.2.1951430
  | .federalLieuCA4653_2 =>
    ["The county auditor may receive and distribute payments in lieu of taxes, other than city taxes, on property which belongs to the United States and is exempt from taxation. Unless otherwise prescribed by the agency making such payments, the amounts received shall be distributed as prescribed in this chapter."]
  -- CA:4653.8@RTC4653.8.1986142024
  | .delinquentListCostCA4653_8 =>
    ["The cost charge amounts collected by the tax collector shall be distributed to a county fund for use by the tax collector in covering the cost of preparing and maintaining the delinquent list."]
  -- CA:4655@RTC4655.196996
  | .currentMovableCA4655 =>
    ["As used in this chapter, “taxes” includes all taxes and assessments charged on the current unsecured roll."]
  -- CA:4655.4@RTC4655.4.196996
  | .movablePenaltyCA4655_4 =>
    ["Amounts paid as delinquent penalties or accrued legal interest paid on judgments for the recovery of unpaid property taxes rendered by the courts of this state shall be distributed to the county general fund."]
  -- CA:4656.1@RTC4656.1.1974708
  | .priorAssessmentCA4656_1 =>
    ["As used in this chapter “assessments” includes all liens charged on the secured roll which are not determined by the application of an ad valorem tax rate. In the case of property not assessed for any year, “assessments” also includes such liens that would have been charged on the secured roll for such year if the property had been assessed."]
  -- CA:4656@RTC4656.1974708
  | .priorTaxCA4656 =>
    ["As used in this chapter, “taxes” includes all liens charged on the secured roll which are determined by the application of an ad valorem tax rate. In the case of property not assessed for any year, “taxes” also includes such liens that would have been charged on the secured roll for such year if the property had been assessed."]
  -- CA:4656.6@RTC4656.6.1974708
  | .holdPlanCA4656_6 =>
    ["All or any part of moneys received under the provisions of Chapter 3 (commencing with Section 4186) of Part 7 may be held until redemption is made, or may be distibuted as the money is received. The money shall be distributed as provided in this chapter."]
  -- CA:4656.7@RTC4656.7.1974708
  | .distributionOnTerminationCA4656_7 =>
    ["On termination of the right of redemption, amounts collected on defaulted installment plans shall be distributed as provided in this chapter, unless previously distributed."]
  -- CA:4658@RTC4658.196996
  | .delinquentMovableCA4658 =>
    ["As used in this chapter, “taxes” includes all taxes and assessments charged on the delinquent unsecured roll or abstract list of delinquent unsecured taxes."]
  -- CA:4658.4@RTC4658.4.196996
  | .lateMovablePenaltyCA4658_4 =>
    ["Amounts paid as delinquent penalties or accrued legal interest paid on judgments for the recovery of unpaid property taxes rendered by the courts of this state shall be distributed to the county general fund."]
  -- CA:4671@RTC4671.198531663
  | .trustTaxCA4671 =>
    ["As used in this chapter, “taxes” includes all liens determined by the application of an ad valorem tax rate which were, at the time of declaration of default, included in the amount necessary to redeem the property under Chapter 1 (commencing with Section 4101) of Part 7."]
  -- CA:4671.3@RTC4671.3.198531664
  | .trustAssessmentCA4671_3 =>
    ["As used in this chapter, “assessments” includes all liens other than taxes which were, at the time of declaration of default, included in the amount necessary to redeem the property under Chapter 1 (commencing with Section 4101) of Part 7, and included in the amount necessary to redeem the property from sale to any taxing agency entitled to share in the proceeds."]
  -- CA:4672.2@RTC4672.2.20112083
  | .notifyCostCA4672_2 =>
    ["There shall be distributed to the county general fund any fee collected to reimburse the county for its actual and reasonable costs incurred in giving notice pursuant to Sections 3701 and 3799 for all or any portion of each separately valued parcel of real property subject to a power of sale pursuant to Section 3691 and sold to private parties or to taxing agencies. The notice fee for property sold shall be paid from the total amount to be distributed after satisfaction of the amounts specified in Sections 4672 and 4672.1. If the amount is insufficient, the notice fee shall be reduced accordingly."]
  -- CA:4674@RTC4674.20161163
  | .releasedCA4674 =>
    ["Any excess in the proceeds deposited in the delinquent tax sale trust fund remaining after satisfaction of the amounts distributed under Sections 4672, 4672.1, 4672.2, 4673, and 4673.1 shall be retained in the fund on account of, and may be claimed by parties of interest in the property as provided in, Section 4675. At the expiration of the period specified in subdivision (e) of Section 4675, any excess proceeds not claimed under Section 4675 may be transferred to the county general fund of the county by the county auditor, except that prior to the transfer, the county may deduct those costs of maintaining the redemption and tax-defaulted property files, and those costs of administering and processing the claims for excess proceeds, that have not been recovered under any other law."]
  -- CA:4702.7@RTC4702.7.19931303
  | .stopAgencyCA4702_7 =>
    ["In any county electing to follow the procedure authorized by this chapter, the board of supervisors, by resolution adopted in accordance with Section 4702, after holding a public hearing on the matter, may discontinue those procedures with respect to any tax levying agency or assessment levying agency in the county if the rate of secured tax delinquency in that agency in any year exceeds 3 percent of the total of all taxes and assessments levied on the secured rolls in that agency."]
  -- CA:4703.3@RTC4703.3.2006538613
  | .orangeReserveCA4703_3 =>
    ["Notwithstanding any other provision of law, general, special, or local, if Orange County sells or assigns obligations arising out of delinquent assessments or taxes on the secured roll to a joint powers agency pursuant to Section 26220.5 of the Government Code, the Orange County Board of Supervisors may elect to transfer its tax losses reserve fund to the joint powers agency. The tax losses reserve fund shall be maintained by the joint powers agency according to Section 4703 or 4703.2, whichever is applicable, except that the tax losses reserve fund may both be used to cover losses that may occur in the amount of tax liens as a result of special sales of tax-defaulted property and, subject to agreements with bondholders, be pledged as a reserve for bonds issued by the joint powers agency to purchase the obligations arising out of delinquent assessments or taxes on the secured roll."]
  -- CA:4704@RTC4704.198531674
  | .stillExtendCA4704 =>
    ["In order to facilitate tax accounting in connection with the procedure authorized by this chapter each county which adopts the procedure shall enter tax-defaulted property on the rolls in the name of the assessee and extend taxes thereon in the name of the assessee. The amount so extended shall be used in the determination of the cost to redeem that property. If valuations of tax-defaulted property entered on the roll under the provisions of this section exceed 1 percent of the total, the valuations shall not be included by the county auditor in any statement of equalized assessed valuations which he or she may be required to make as the basis for the determination of a bond debt limitation."]
  -- CA:4706@RTC4706.1959482
  | .firstSecondCA4706 =>
    ["Upon completion of the computation of delinquent penalties on unpaid first installments as prescribed by Section 2617 of this code the auditor shall record the additional amount due on the secured taxes receivable accounts. The auditor shall similarly record the accountability for delinquent penalties and costs computed and entered on unpaid second installments as prescribed by Section 2627 of this code."]
  -- CA:4713.5@RTC4713.5.19741101
  | .advanceAssessmentCA4713_5 =>
    ["In any county electing under both Sections 4702 and 4702.5 to follow the procedures authorized by this chapter the tax collector and auditor, or either of them, upon the approval of the county treasurer may apportion assessment levies in the same manner that Section 4713 provides for tax levies except that each fund for which assessments were levied shall be apportioned 100 percent of the assessment levies so determined. Such apportionments shall constitute a full liquidation of the share of each fund in the liens for delinquent assessments appearing on the abstract list and any amounts thereafter received through redemption, sale or rental of the property shall be apportioned in the manner prescribed by Sections 4708, 4710, 4711 and 4712 for years in which the procedure authorized by this chapter has been in effect."]
  -- CA:4714@RTC4714.19491370
  | .limitsOnWithdrawalCA4714 =>
    ["Taxing agencies for which the county levies and collects taxes but for which the county treasury is not the legal depositary may be limited in their withdrawals from the county treasury to amounts proportionate with actual tax collections by the county within their taxing areas."]
  -- CA:4715@RTC4715.19931304
  | .depositoryCA4715 =>
    ["This chapter shall have no application to tax levies made by counties on behalf of public districts for which the county treasury is not the legal depositary unless agreed to by a resolution of the governing board of the public district and the board of supervisors of the county, adopted in accordance with Section 4702 for the fiscal year in which this procedure is to apply to that public district."]
  -- CA:4716@RTC4716.19491370
  | .floorMandatoryCA4716 =>
    ["There shall, notwithstanding any other provision of this chapter, be distributed to each fund not less than the amount which must under the Constitution be distributed thereto."]
  -- CA:5096.5@RTC5096.5.199153248
  | .retroactivityCA5096_5 =>
    ["Any taxes paid which were not erroneously or illegally collected under the law as it existed at the time of collection, but for which an exemption is provided by a retroactive constitutional amendment, shall be refunded after compliance with the provisions of this article, except that the claim for refund may be filed at any time within four years after the date such amendment became effective, or the date that this section became effective, whichever is later."]
  -- CA:5097.03@RTC5097.03.1976499
  | .notImpoundedCA5097_03 =>
    ["When a claim for refund of taxes is filed, the amount of tax computed on the portion of the assessment not in dispute shall not be impounded."]
  -- CA:5097.3@RTC5097.3.20168714
  | .veteranCorrectionCA5097_3 =>
    ["Notwithstanding any other law, any taxes paid before or after delinquency may be refunded by the county tax collector or the county auditor, within eight years after the date of payment, if the amount paid exceeds the amount due on the property as the result of corrections to the roll that relate to the disabled veterans’ exemption described in Section 205.5."]
  -- CA:5099@RTC5099.1957155
  | .mayIncludeCA5099 =>
    ["The refund ordered by the board of supervisors may include county taxes and taxes collected by county officers for a city or revenue district."]
  -- CA:5100@RTC5100.1939154
  | .stateMoneyCA5100 =>
    ["The part of the refund representing amounts paid to the State shall be paid from the county general fund and, when the auditor renders the report which he is required to make to the Controller showing the amount due the State as of the last day of the month preceding the settlement which the county treasurer is required to have with the Controller, the auditor shall certify this amount refunded to the Controller, in the form prescribed by the Controller. On the next settlement of the county treasurer with the State, the Controller, if satisfied of the legality of the refund, shall give the county treasurer credit for the State’s portion of the refund."]
  -- CA:5101@RTC5101.1941664
  | .fundSourceCA5101 =>
    ["Refunds ordered by the board of supervisors under this article in respect of county taxes shall be paid by warrant drawn upon the appropriate fund by the county auditor. Refunds ordered in respect of revenue districts, except chartered cities, may be paid by a warrant drawn by the county auditor, upon such available funds, if any, as the revenue district may have on deposit in the county treasury, or in the event such funds are insufficient, then out of funds subsequently accruing to such revenue district and on deposit in the county treasury. Refunds ordered in respect of chartered cities shall be paid in the manner provided for their payment in the charter or ordinances of the city. Neither any county nor its officers shall refund amounts on behalf of a revenue district from county funds."]
  -- CA:5102@RTC5102.1939154
  | .moveToCountyCA5102 =>
    ["If any payment may be refunded under this article and no claim is filed within the time allowed, the payment may be transferred to the county general fund on order of the board of supervisors."]
  -- CA:5103@RTC5103.1998871
  | .creditInsteadCA5103 =>
    ["Notwithstanding any other provision of law, a taxpayer and the county or city and county may enter into a written settlement agreement to substitute credits against a taxpayer’s future tax liabilities for the payment by the county or city and county to that taxpayer of refunds of tax and any interest accrued thereon. Interest may continue to accrue upon a substituted credit until that credit has been fully offset against future tax liabilities. The authority of a county or city and county to provide for tax credits in accordance with this section shall be vested in that branch of the county or city and county government that is authorized to settle legal disputes on behalf of the county or city and county."]
  -- CA:5106@RTC5106.1941664
  | .chargesBaseCA5106 =>
    ["Where the taxes sought to be refunded or recovered have been paid after delinquency, the amount of penalties, interest or costs refundable or recoverable under this article shall be computed only on the taxes refunded or recovered."]
  -- CA:5107@RTC5107.1941664
  | .includeChargesCA5107 =>
    ["As used in this article, “tax” or “taxes” includes penalties, interest, and costs."]
  -- CA:5108@RTC5108.20249225
  | .automaticVeteransCA5108 =>
    ["Notwithstanding Section 5097, an order for refund of taxes or assessments authorized pursuant to this article may be paid to a disabled veteran or veteran’s surviving spouse, without a claim for refund filed, if the refund is due to a disabled veterans’ exemption described in Section 205.5."]
  -- CA:5143@RTC5143.1976499
  | .partOnlyCA5143 =>
    ["If a claim for refund relates only to the validity of a portion of an assessment, an action may be brought under this article only as to that portion."]
  -- CA:5144@RTC5144.1976499
  | .judgmentCA5144 =>
    ["If the court finds that an assessment is void in whole or in part, it shall render judgment for the plaintiff for the amount of the taxes paid on that portion of the assessment that is found to be void. The taxes paid on the portion of the assessment not found to be void shall constitute valid taxes which, if paid after delinquency, shall carry penalties, interest, and costs."]
  -- CA:5149@RTC5149.198813721
  | .precedenceCA5149 =>
    ["All courts wherein actions brought under this part (with the exclusion of actions brought under Section 5148) are or hereafter may be pending shall give those actions precedence over all other civil actions therein, except actions to which special precedence is given by law, in the matter of setting same for hearing or trial, and in hearing the same, to the end that all those actions shall be quickly heard and determined."]
  -- CA:5149.5@RTC5149.5.1976499
  | .lateBaseCA5149_5 =>
    ["Where the taxes sought to be recovered have been paid after delinquency, the amount of penalties, interest or costs recoverable in actions brought under this article shall be computed only on the taxes recovered."]
  -- CA:5150.5@RTC5150.5.201135212
  | .courtInterestCA5150_5 =>
    ["In any action in which the recovery of a penalty assessed pursuant to paragraph (1), (2), or (3) of subdivision (c) of Section 830 is allowed by the court, the plaintiff shall be entitled to interest on the penalties for which recovery is allowed, at the applicable rate or rates in effect from time to time and payable on a refund of tax, as provided in Section 5151. This interest shall be payable from the date of filing of the claim for refund, but in no event earlier than the date of payment of the penalty or installments thereof sought to be refunded, to the date of entry of judgment. This accrued interest shall be included in the judgment."]
  -- CA:5152@RTC5152.19781188
  | .ancillaryFeesCA5152 =>
    ["In an action in which the recovery of taxes is allowed by the court, if the court finds that the void assessment or void portion of the assessment was made in violation of a specific provision of the Constitution of the State of California, of this division, or of a rule or regulation of the board, and the assessor should have followed the procedures set forth in Section 538 in lieu of making the assessment, the plaintiff shall be entitled to reasonable attorney’s fees as costs in addition to the other allowable costs. This section is ancillary only, and shall not be construed to create a new cause of action nor to be in lieu of any other provision of law."]
  -- CA:5153@RTC5153.19933879
  | .impoundedInterestCA5153 =>
    ["Notwithstanding Sections 5150 and 5151, whenever the auditor has impounded revenues pursuant to subdivision (a) of Section 26906.1 of the Government Code and those revenues are ultimately used to provide a refund of tax to the affected taxpayer or taxpayers, interest due to the taxpayer or taxpayers for the period that those funds were impounded shall be calculated and paid at the rate, or rates where the applicable rate fluctuated, earned by the county on those revenues during the period of impoundment."]
  -- CA:5170@RTC5170.198813722
  | .evidenceCA5170 =>
    ["In suits for the refund of state-assessed property taxes, the trial court shall not be restricted to the administrative record, but shall consider all evidence relating to the valuation of the property admissible under the rules of evidence. The court shall base its decision upon the preponderance of the evidence before it."]
  -- CA:10705@RTC10705.1973889
  | .registrationPeriodCA10705 =>
    ["“Registration year” is the period of time beginning with the date the vehicle is first required to be registered in this state under the provisions of the Vehicle Code and ending on the date designated by the Director of Motor Vehicles for expiration of the registration or the period of time designated for subsequent renewal thereof."]
  -- CA:10706@RTC10706.1973889
  | .distributionCA10706 =>
    ["“Year-round registration” is a system whereby the Director of Motor Vehicles designates a date for the expiration of registration of a vehicle and renewal thereof in order to equalize the volume of such renewals throughout the year."]
  -- CA:10751@RTC10751.1980114948
  | .subjectCA10751 =>
    ["A license fee is hereby imposed for the privilege of operating upon the public highways in this state any vehicle of a type which is subject to registration under the Vehicle Code, or any trailer coach which is required to be moved under permit as authorized in Section 35790 of the Vehicle Code and which is not subject to local property taxation pursuant to Part 13 (commencing with Section 5800) of Division 1. Vehicles of banks, including national banking associations, shall be subject to all provisions of the Vehicle Code to the same extent and same manner as other vehicles, and shall be subject to this part."]
  -- CA:10752.7@RTC10752.7.20117351
  | .nevadaCA10752_7 =>
    ["Designated vehicle license fee revenues shall not, for purposes of an ordinance of the County of Nevada that requires that any revenues derived under this part be expended for any specified purpose, be deemed vehicle license fee revenues as defined in subdivision (a) of Section 15 of Article XI of the California Constitution or this part. For purposes of this section, “designated vehicle license fee revenues” means vehicle license revenues that are collected under this part and are required by this part to be deposited into the Local Law Enforcement Services Account in the Local Revenue Fund 2011."]
  -- CA:10753.5@RTC10753.5.20025281
  | .specialCA10753_5 =>
    ["Notwithstanding any other provisions of this part, the annual amount of the license fee for a vehicle that has been assigned a special identification plate or plates as described in Section 5004 of the Vehicle Code shall be two dollars ($2)."]
  -- CA:10754.1@RTC10754.1.1999761
  | .irpCA10754_1 =>
    ["For purposes of applying paragraph (1) of subdivision (b) of Section 10754, the vehicle license fees, due in 1998 on or before December 31 of that year for a vehicle subject to the International Registration Program as described in Section 8052 of the Vehicle Code, are deemed to have had a final due date in the 1999 calendar year. It is the intent of the Legislature that this section be implemented to apply the 25 percent offset specified in paragraph (1) of subdivision (a) of Section 10754 to the vehicle license fees described in the preceding sentence. The department shall apply the amount of each vehicle license fee reduction resulting from this section against the amount of vehicle license fees due and payable on the part of the relevant registrant in 1999."]
  -- CA:10755@RTC10755.1973889
  | .prorationCA10755 =>
    ["Whenever, by reason of the assignment or reassignment of an expiration date by the Director of Motor Vehicles, the registration year for the vehicle is less than, or more than, 12 months, the fee for the vehicle shall be decreased or increased by one-twelfth of the annual fee for each month of such period less than, or in excess of, 12 months."]
  -- CA:10756@RTC10756.1973889
  | .restartCA10756 =>
    ["If any vehicle which is exempt under Section 10781 or 10782 ceases to be so exempt by reason of change of ownership, the application shall be deemed an application for original registration for the purposes of determining the expiration date of the registration and subsequent renewals thereof."]
  -- CA:10767@RTC10767.19551653
  | .appliesCA10767 =>
    ["The provisions of this part shall apply to trailer coaches except as otherwise provided in this article."]
  -- CA:10768@RTC10768.19551653
  | .exceptedCA10768 =>
    ["Sections 10853, 10854, 10855, and 10856 of this part do not apply to the license fee imposed with respect to trailer coaches."]
  -- CA:10769@RTC10769.19551653
  | .lateCA10769 =>
    ["Whenever any trailer coach is in this State without the license fee having first been paid as required by Section 10851 of this part, the fee is delinquent."]
  -- CA:10781.1@RTC10781.1.19999111
  | .tribalCA10781_1 =>
    ["The license fee imposed by this part does not apply to any vehicle that is owned by a federally recognized Indian tribe, if the vehicle is used exclusively within the boundaries of lands under the jurisdiction of that Indian tribe, including the incidental use of that vehicle on highways within those boundaries."]
  -- CA:10781@RTC10781.19671445
  | .ownershipCA10781 =>
    ["The license fee imposed by this part does not apply to any vehicle owned by the United States, by any foreign government, by a consul or other official representative of any foreign government, by the state, by any political subdivision of the state, or by any city, city and county, county, district, public corporation, or by a public fire department organized as a nonprofit corporation and used exclusively for firefighting purposes or exclusively as an ambulance."]
  -- CA:10786@RTC10786.1951982
  | .campusCA10786 =>
    ["The license fee imposed by this part does not apply to any vehicle owned by an educational institution of collegiate grade, not conducted for profit, having an enrollment of 5,000 students or more and having an acreage of 5,000 acres or more, if such vehicle is used for fire-fighting purposes within the limits of the acreage of such institution, and is operated principally on roads owned by such institution."]
  -- CA:10787@RTC10787.19591
  | .airPatrolCA10787 =>
    ["The license fee imposed by this part does not apply to any vehicle operated by the Civil Air Patrol, when the vehicle has been transferred to the Civil Air Patrol by the United States Government, or any agency thereof, if by federal regulation or directive the use of such vehicle is restricted to defined activities of the Civil Air Patrol, and if by federal regulation or directive the vehicle must be returned to the United States Government when no longer required or suited for use by the Civil Air Patrol."]
  -- CA:10852@RTC10852.194140
  | .receiptCA10852 =>
    ["The department shall collect the license fee and shall give to each person paying the license fee a receipt which shall sufficiently designate and identify the vehicle upon which the fee is paid."]
  -- CA:10853@RTC10853.194140
  | .delinquentCA10853 =>
    ["Whenever any vehicle is operated upon any highway of this State without the license fee having first been paid as required by this part, the fee is delinquent."]
  -- CA:10854.1@RTC10854.1.1969214
  | .dishonorCA10854_1 =>
    ["If a check in payment of a fee or penalty is not paid by the bank on which it is drawn on its first presentation, the person tendering the check remains liable for the payment of the fee, or fee and penalty, as if he had not tendered the check. The department in its discretion may redeposit a check in payment of fee or fee and penalty not more than once without assessing additional penalties."]
  -- CA:10854@RTC10854.198511263
  | .codePenaltyCA10854 =>
    ["Penalties for failure to pay license fees before delinquency are as specified in Section 9554 of the Vehicle Code."]
  -- CA:10857@RTC10857.19842001
  | .repossessedCA10857 =>
    ["No penalty fee shall be assessed for the delinquent payment of a vehicle license fee, when subsequent to the date on which the fee became due, the vehicle is repossessed on behalf of any legal owner, if the license fee is paid within 60 days of taking possession."]
  -- CA:10876@RTC10876.19837592
  | .lienCA10876 =>
    ["Every license fee and any penalty added thereto, from the date on which the fee becomes due, shall constitute a lien upon the vehicle for which due and upon any other vehicle owned by the owner of that vehicle."]
  -- CA:10877@RTC10877.19837593
  | .remedyCA10877 =>
    ["The department shall collect the fee and any penalty by seizure and sale of the vehicle as provided in Article 6 (commencing with Section 9800) of Chapter 6 of Division 3 of the Vehicle Code, or by appropriate civil action."]
  -- CA:10901@RTC10901.19983224
  | .errorCA10901 =>
    ["Whenever the department or the Department of Housing and Community Development erroneously collects any license fee or portion of a fee not required to be paid under this part, or erroneously applies any offset provided under this part, the erroneously collected amount shall be refunded to the person paying it upon application therefor made within three years after the date of the payment. If the department or the Department of Housing and Community Development discovers an error, it may make a refund in the absence of an application therefor."]
  -- CA:10951@RTC10951.194140
  | .agencyCA10951 =>
    ["The department shall enforce the provisions of this part."]
  -- CA:10952@RTC10952.194140
  | .staffCA10952 =>
    ["The director of the department may employ and fix the salaries of employees necessary to administer and enforce the provisions of this part."]
  -- CA:11003.1@RTC11003.1.199269916
  | .coachGeneralCA11003_1 =>
    ["All license fees on trailer coaches levied and collected by the Department of Motor Vehicles pursuant to Section 10751 shall be deposited in the State Treasury to the credit of the General Fund."]
  -- CA:11005.2@RTC11005.2.198712102
  | .cityExclusionCA11005_2 =>
    ["Notwithstanding subdivision (b) of Section 11005, the Controller shall not allocate any revenue pursuant to paragraph (1) of that subdivision to any city which receives revenue pursuant to Section 97.3 or pursuant to Section 56842.2 of the Government Code."]
  -- CA:11005.5@RTC11005.5.1953854
  | .electionCA11005_5 =>
    ["The payments provided under Section 11005 shall not be made to any incorporated city which has not held an election of municipal officers within a period of 10 years preceding the date of such payment. Payments heretofore accumulated on behalf of any such city shall be apportioned to all other cities in the manner provided by Section 11005."]
  -- CA:11204@RTC11204.1994120050
  | .personCA11204 =>
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, corporation, estate, trust, business trust, receiver, syndicate, or any other group or combination acting as a unit."]
  -- CA:11206@RTC11206.19952202
  | .classCA11206 =>
    ["“Class of private railroad cars” means the Association of American Railroad’s, or successor organization’s, one letter alpha component of its car type codes as contained in that organization’s Exhibit D of the UMLER specification manual or successor exhibit."]
  -- CA:11252@RTC11252.19952204
  | .inLieuCA11252 =>
    ["The tax imposed in this part is in lieu of all other state, county, municipal, or district taxes, according to value, upon private railroad cars and their appurtenances."]
  -- CA:11272@RTC11272.197454
  | .reportTimeCA11272 =>
    ["The board for good cause may extend for not to exceed 30 days the time for making a report, provided a written request is filed with the board prior to the period for which the extension may be granted."]
  -- CA:11291@RTC11291.19952205
  | .valueCA11291 =>
    ["The value of private railroad cars shall not include the car owner’s tools, shop equipment, materials, supplies, or other like items of personal property customarily kept or maintained at fixed locations for use in repairing, improving, servicing, or operating the cars."]
  -- CA:11311@RTC11311.194141
  | .estimateCA11311 =>
    ["If any person neglects or refuses to make a report as required by Article 2 of this chapter, the board shall make an estimate of the matters required to enable the board to make the assessment. The estimate shall be made for the year in respect to which the person failed to make the report and shall be based upon any information available to the board."]
  -- CA:11312@RTC11312.194141
  | .serviceCA11312 =>
    ["After making its estimate the board shall give to the person written notice of the estimate and its assessment. The notice shall be served personally or by mail; if by mail, service shall be made pursuant to Section 1013 of the Code of Civil Procedure and shall be addressed to the person at his address as it appears in the records of the board."]
  -- CA:11314@RTC11314.194141
  | .redetermineCA11314 =>
    ["If the board is dissatisfied with the report filed by any person, it may compute and determine the assessment upon the basis of any information available to it."]
end TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Law
