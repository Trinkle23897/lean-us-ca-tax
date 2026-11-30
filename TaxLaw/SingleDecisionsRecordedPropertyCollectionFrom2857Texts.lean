import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Law
open Lean

inductive Code where
  | securedOathCA2857
  | footSecuredCA2858
  | delayedCA2860
  | noCreditCA2861
  | proofCA2862
  | dueCA2901
  | completeCA2902
  | mustCollectCA2903
  | ratesCA2905
  | transmitCA2909_1
  | onRequestCA2910_7
  | transferAuthorityCA2921_5
  | dischargeCA2923
  | formCA2927_1
  | annualListCA2927_2
  | certifyCA2927_3
  | repairCA2927_4
  | proofCA2927_5
  | partialReleaseCA2927_7
  | conclusiveCA2928_1
  | priorRollRetentionCA2928
  | inventoryCA2952
  | alternativeCA2953_1
  | priorityCA2956
  | saleNoticeCA2957
  | priorRedemptionCA2959
  | titleCA2960
  | excessCA2961
  | leftoverCA2962
  | outerDeadlineCA2963
  | movedCA3002
  | civilCollectionCA3003
  | suitEvidenceCA3004
  | serviceCostsCA3005
  | suitPeriodCA3007
  | amountCA3102
  | enforcementChargeCA3104_5
  | renewCA3105
  | executionCA3106
  | postponedSaleCA3201
  | warrantEquivalentCA3202
  | advanceCA3203
  | feesToLienCA3204
  | postingsCA3353
  | publicationContractCA3383
  | mayOrderCA3384
  | incorrectCA3438
  | enterRollCA3439
  | giveListCA3442
  | notifyAssessorCA3443
  | alternativeCA3443_5
  | originalVoidCA3444
  | formPaymentCA3451
  | dishonorCA3455
  | descriptionByCA3691_3
  | creditSaleCA3693_1
  | necessaryCA3694
  | removeParcelCA3698_8
  | lateResolutionCA3699
  | copyPublicationCA3700
  | stateCopyCA3700_5
  | publicBidderCA3705
  | deliveredCA3708_1
  | executeCA3708
  | clericalCA3708_5
  | conclusiveCA3711
  | rankOfDeedsCA3713
  | trustCA3719
  | claimBasisCA3721
  | stayShareCA3723
  | defendCA3726
  | quietBuyerCA3727
  | agreementTaxCA3771
  | trusteeCA3772
  | equivalentCA3773
  | statePriceCA3775
  | noSaleCA3776
  | priorAgencyCA3791
  | otherPublicCA3791_3
  | jointCA3792
  | maxOptionCA3794
  | controllerCA3795
  | publishAgreementCA3798
  | costToAgencyCA3800
  | fixRequiredCA3804_2
  | trustFundCA3808
  | crossProceedCA3810
  | saleMarginCA3813
  | coagencyCA3841
  | knownClaimantCA3951
  | unknownCA3952
  | unknownOrdinaryCA3953
  | specialLienNameCA3954
  | necessaryPartiesCA3955
  | pendenceCA3956
  | summonsContentsCA3957
  | postingCA3958
  | knownServiceCA3959
  | unknownServiceCA3960
  | rightsByPublicationCA3961
  | proceedsToTreasurerCA3965
  | bindingCA3968
  | treasurerCA3971
  | specificCA3972
  | stillRedeemCA4101
  | additionalCA4101_5
  | chargeCollectorCA4104_3
  | receiptCA4106_1
  | quietTitleCA4113
  | removeCreditCA4142
  | remainderRulesCA4159
  | backTaxCA4187
  | firstFifthCA4219
  | usualCA4226
  | allPlansCA4336
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .securedOathCA2857 => "2857"
  | .footSecuredCA2858 => "2858"
  | .delayedCA2860 => "2860"
  | .noCreditCA2861 => "2861"
  | .proofCA2862 => "2862"
  | .dueCA2901 => "2901"
  | .completeCA2902 => "2902"
  | .mustCollectCA2903 => "2903"
  | .ratesCA2905 => "2905"
  | .transmitCA2909_1 => "2909.1"
  | .onRequestCA2910_7 => "2910.7"
  | .transferAuthorityCA2921_5 => "2921.5"
  | .dischargeCA2923 => "2923"
  | .formCA2927_1 => "2927.1"
  | .annualListCA2927_2 => "2927.2"
  | .certifyCA2927_3 => "2927.3"
  | .repairCA2927_4 => "2927.4"
  | .proofCA2927_5 => "2927.5"
  | .partialReleaseCA2927_7 => "2927.7"
  | .conclusiveCA2928_1 => "2928.1"
  | .priorRollRetentionCA2928 => "2928"
  | .inventoryCA2952 => "2952"
  | .alternativeCA2953_1 => "2953.1"
  | .priorityCA2956 => "2956"
  | .saleNoticeCA2957 => "2957"
  | .priorRedemptionCA2959 => "2959"
  | .titleCA2960 => "2960"
  | .excessCA2961 => "2961"
  | .leftoverCA2962 => "2962"
  | .outerDeadlineCA2963 => "2963"
  | .movedCA3002 => "3002"
  | .civilCollectionCA3003 => "3003"
  | .suitEvidenceCA3004 => "3004"
  | .serviceCostsCA3005 => "3005"
  | .suitPeriodCA3007 => "3007"
  | .amountCA3102 => "3102"
  | .enforcementChargeCA3104_5 => "3104.5"
  | .renewCA3105 => "3105"
  | .executionCA3106 => "3106"
  | .postponedSaleCA3201 => "3201"
  | .warrantEquivalentCA3202 => "3202"
  | .advanceCA3203 => "3203"
  | .feesToLienCA3204 => "3204"
  | .postingsCA3353 => "3353"
  | .publicationContractCA3383 => "3383"
  | .mayOrderCA3384 => "3384"
  | .incorrectCA3438 => "3438"
  | .enterRollCA3439 => "3439"
  | .giveListCA3442 => "3442"
  | .notifyAssessorCA3443 => "3443"
  | .alternativeCA3443_5 => "3443.5"
  | .originalVoidCA3444 => "3444"
  | .formPaymentCA3451 => "3451"
  | .dishonorCA3455 => "3455"
  | .descriptionByCA3691_3 => "3691.3"
  | .creditSaleCA3693_1 => "3693.1"
  | .necessaryCA3694 => "3694"
  | .removeParcelCA3698_8 => "3698.8"
  | .lateResolutionCA3699 => "3699"
  | .copyPublicationCA3700 => "3700"
  | .stateCopyCA3700_5 => "3700.5"
  | .publicBidderCA3705 => "3705"
  | .deliveredCA3708_1 => "3708.1"
  | .executeCA3708 => "3708"
  | .clericalCA3708_5 => "3708.5"
  | .conclusiveCA3711 => "3711"
  | .rankOfDeedsCA3713 => "3713"
  | .trustCA3719 => "3719"
  | .claimBasisCA3721 => "3721"
  | .stayShareCA3723 => "3723"
  | .defendCA3726 => "3726"
  | .quietBuyerCA3727 => "3727"
  | .agreementTaxCA3771 => "3771"
  | .trusteeCA3772 => "3772"
  | .equivalentCA3773 => "3773"
  | .statePriceCA3775 => "3775"
  | .noSaleCA3776 => "3776"
  | .priorAgencyCA3791 => "3791"
  | .otherPublicCA3791_3 => "3791.3"
  | .jointCA3792 => "3792"
  | .maxOptionCA3794 => "3794"
  | .controllerCA3795 => "3795"
  | .publishAgreementCA3798 => "3798"
  | .costToAgencyCA3800 => "3800"
  | .fixRequiredCA3804_2 => "3804.2"
  | .trustFundCA3808 => "3808"
  | .crossProceedCA3810 => "3810"
  | .saleMarginCA3813 => "3813"
  | .coagencyCA3841 => "3841"
  | .knownClaimantCA3951 => "3951"
  | .unknownCA3952 => "3952"
  | .unknownOrdinaryCA3953 => "3953"
  | .specialLienNameCA3954 => "3954"
  | .necessaryPartiesCA3955 => "3955"
  | .pendenceCA3956 => "3956"
  | .summonsContentsCA3957 => "3957"
  | .postingCA3958 => "3958"
  | .knownServiceCA3959 => "3959"
  | .unknownServiceCA3960 => "3960"
  | .rightsByPublicationCA3961 => "3961"
  | .proceedsToTreasurerCA3965 => "3965"
  | .bindingCA3968 => "3968"
  | .treasurerCA3971 => "3971"
  | .specificCA3972 => "3972"
  | .stillRedeemCA4101 => "4101"
  | .additionalCA4101_5 => "4101.5"
  | .chargeCollectorCA4104_3 => "4104.3"
  | .receiptCA4106_1 => "4106.1"
  | .quietTitleCA4113 => "4113"
  | .removeCreditCA4142 => "4142"
  | .remainderRulesCA4159 => "4159"
  | .backTaxCA4187 => "4187"
  | .firstFifthCA4219 => "4219"
  | .usualCA4226 => "4226"
  | .allPlansCA4336 => "4336"

def Code.words : Code → List String
  -- CA:2857@RTC2857.1949239
  | .securedOathCA2857 =>
    ["The auditor shall then administer an oath to the tax collector, to be written and subscribed on the secured roll, that all property on the secured roll on which taxes have been paid has been credited with the payment on the secured roll."]
  -- CA:2858@RTC2858.1949239
  | .footSecuredCA2858 =>
    ["The auditor shall foot the amount unpaid on the secured roll, credit the tax collector with the amount, and have a final settlement with him."]
  -- CA:2860@RTC2860.1949239
  | .delayedCA2860 =>
    ["If the tax collector refuses or neglects for five days to make payments or settlements as required in this division, he is liable for the full amount of taxes charged against him."]
  -- CA:2861@RTC2861.1949239
  | .noCreditCA2861 =>
    ["The district attorney shall bring suit against the tax collector and his sureties for this amount. The controller or the board of supervisors may require the district attorney to bring this suit if he neglects his duty. After the suit is commenced, no credit shall be made to the tax collector for taxes outstanding."]
  -- CA:2862@RTC2862.1949239
  | .proofCA2862 =>
    ["The roll, showing unpaid taxes against any property, is prima facie evidence of the assessment, the property assessed, the delinquency, the amount of taxes due and unpaid, and that there has been compliance with all forms of law relating to assessment and levy of the taxes."]
  -- CA:2901@RTC2901.1943689
  | .dueCA2901 =>
    ["Taxes on unsecured property are due on the lien date."]
  -- CA:2902@RTC2902.1943689
  | .completeCA2902 =>
    ["The assessment of unsecured property shall be deemed complete for the purpose of enforcing the collection thereof when the assessor has made a record in writing of the assessment in such form as the board may prescribe."]
  -- CA:2903@RTC2903.1974166
  | .mustCollectCA2903 =>
    ["The tax collector shall collect taxes on unsecured property."]
  -- CA:2905@RTC2905.19781207
  | .ratesCA2905 =>
    ["In collecting taxes on unsecured property the tax rate to be used is the rate for property of the same kind on the secured roll last fixed before the lien date for the taxes to be collected. In the event that the assessment ratio is changed, the tax rate for unsecured property shall reflect the difference in ratios and shall be based on the assessment ratio for the current year. In collecting taxes on unsecured property that escaped taxation in any prior year or years the rate to be used shall be the rate to which the property would have been subject if it appeared upon the roll in the year when it should have been lawfully assessed. In the event the assessment ratio is changed, the assessed value utilized in determining the amount of the escape assessment shall be that which would have been employed in the year when it should have been lawfully assessed. The taxes on unsecured property shall be computed in dollars and cents, rejecting the fractions of a cent."]
  -- CA:2909.1@RTC2909.1.1974166
  | .transmitCA2909_1 =>
    ["To enable the tax collector to collect taxes on unsecured property on or after the due date, the assessor shall deliver to the tax collector, as soon as practicable after that date, a record in writing of the assessment of the unsecured property in such form as the board may prescribe."]
  -- CA:2910.7@RTC2910.7.19551457
  | .onRequestCA2910_7 =>
    ["Any person who receives a tax bill respecting property which has been assessed to another and who has power, pursuant to written or oral authorization, to pay the taxes on behalf of another shall after the taxes have been paid in full and within 30 days of the receipt of the written request of the assessee, either deposit the orginal or a copy of the bill in the United States mail in an envelope addressed to the last known address of the assessee as shown on the bill, postage being prepaid, or deliver it otherwise to the assessee within said 30 days."]
  -- CA:2921.5@RTC2921.5.200362276
  | .transferAuthorityCA2921_5 =>
    ["Taxes, penalties, and costs on unsecured property, as defined in subdivision (b) of Section 134, shall be transferred from the “secured roll” to the “unsecured roll” of the corresponding year by the county auditor on order of the board of supervisors with the written consent of the county legal advisor pursuant to Article 5 (commencing with Section 5081) of Chapter 4 of Part 9 at the same time the taxes are canceled on the property, and shall be collected in the same manner as other delinquent taxes on the “unsecured roll.” Amounts transferred pursuant to this section continue to be subject to delinquent penalties until the amounts are paid and are collectible from either the person from whom the property was acquired or the public entity that acquired the property."]
  -- CA:2923@RTC2923.20113524
  | .dischargeCA2923 =>
    ["Any county department, officer, or employee charged by law with the collection of any delinquent taxes on unsecured property may file a verified application with the board of supervisors for a discharge from accountability for the collection of the taxes, penalty, interest, or any other charge pertaining thereto, in accordance with Sections 25257, 25258, 25259, and 25259.5 of the Government Code."]
  -- CA:2927.1@RTC2927.1.1961489
  | .formCA2927_1 =>
    ["The delinquent roll or abstract list shall contain all the essential information relating to unpaid items shown in the rolls from which it is prepared and shall be in a form approved by the auditor and board of supervisors."]
  -- CA:2927.2@RTC2927.2.1961489
  | .annualListCA2927_2 =>
    ["Annually, after the taxes on the unsecured roll become delinquent, the collector shall insert in the abstract list or prepare a delinquent roll or an abstract list of, all unpaid items."]
  -- CA:2927.3@RTC2927.3.1961489
  | .certifyCA2927_3 =>
    ["Upon completion of any delinquent roll or abstract list, or the insertion of new information on an abstract list, the auditor shall certify thereon that it contains a true and correct statement of all essential information necessary to the collection of and relating to upaid taxes on unsecured property recorded in the rolls specified by the auditor in the certificate. All entries formerly required by law to be made on the specified rolls shall thereafter be made on the delinquent roll or the abstract list."]
  -- CA:2927.4@RTC2927.4.1961489
  | .repairCA2927_4 =>
    ["Errors occurring in the delinquent roll or abstract list may be corrected under the same conditions, except as to time, and in the same manner as they would be corrected if they occurred on the original unsecured roll."]
  -- CA:2927.5@RTC2927.5.1961489
  | .proofCA2927_5 =>
    ["The delinquent roll, abstract list, or a copy certified by the collector, showing unpaid taxes against any unsecured property, is prima facie evidence of the assessment, the property assessed, the delinquency, the amount of taxes due and unpaid, and that there has been compliance with all forms of law relating to assessment, equalization and levy of taxes."]
  -- CA:2927.7@RTC2927.7.199012622
  | .partialReleaseCA2927_7 =>
    ["Notwithstanding any other provision of law, if the tax collector can determine that an assessee on the unsecured roll has a recorded, undivided interest in the property assessed, the tax collector may, at the assessee’s request, accept pro rata payment of taxes due. The assessee shall pay to the tax collector an amount equal to the percentage of the total property comprised by the assessee’s undivided interest assessed as a pro rata payment to the total amount due at the time of payment. Upon proper payment, the assessee shall be discharged from the tax lien."]
  -- CA:2928.1@RTC2928.1.1961489
  | .conclusiveCA2928_1 =>
    ["Upon destruction of the original unsecured roll pursuant to Section 2928, any taxes on any property or any interest therein which theretofore became delinquent but does not appear in the delinquent roll or abstract list shall conclusively be presumed to have been paid and the delinquency satisfied."]
  -- CA:2928@RTC2928.199012623
  | .priorRollRetentionCA2928 =>
    ["Any original unsecured roll containing the information set forth in the delinquent roll or in an abstract list may be destroyed by the county officer in possession of the rolls if (a) the destruction, in all cases, has first been approved by order of the board of supervisors, (b) the delinquent roll or abstract list has first been certified as correct and complete by the county auditor, and (c) a certified, permanent record on a substitute media has been prepared in accordance with Section 26205 of the Government Code and the substitute media will be retained for at least five years from the date of the creation of the original document. The substitute media may also be destroyed following the expiration of the five-year retention period."]
  -- CA:2952@RTC2952.1974908
  | .inventoryCA2952 =>
    ["A record shall be kept of the property seized and sold."]
  -- CA:2953.1@RTC2953.1.199466824
  | .alternativeCA2953_1 =>
    ["Notwithstanding the provisions of Section 2953, any property which is assessed on the unsecured roll and is advertised for sale pursuant to Sections 6101 to 6111, inclusive, of the Uniform Commercial Code, or which is advertised to be sold at public auction, or which has been seized for prior year’s delinquent taxes may be seized by the tax collector prior to delinquency without filing a declaration with the clerk of the board of supervisors."]
  -- CA:2956@RTC2956.1974908
  | .priorityCA2956 =>
    ["In all special proceedings for a writ brought under this article, all courts in which such proceedings are pending shall, upon the request of any party thereto, give such proceedings precedence over all other civil actions and proceedings, except actions and proceedings to which special precedence is otherwise given by law, in the matter of the setting of them for hearing or trial and in their hearing or trial, to the end that all such proceedings shall be quickly heard and determined."]
  -- CA:2957@RTC2957.1974908
  | .saleNoticeCA2957 =>
    ["Notice of the time and place of sale shall be given at least one week before the sale by publication in a newspaper in the county, or by posting in three public places. In the event that it is necessary to continue the sale to a later date, notice shall be given as provided above."]
  -- CA:2959@RTC2959.1974908
  | .priorRedemptionCA2959 =>
    ["Property seized may be redeemed by the owner thereof by the payment of taxes, penalties and costs at any time before such property is sold. Prior to the time the property is sold such payment may be made at the office of the tax collector or to the auctioneer at the place of sale as designated in the notice of sale. For purposes of this section, property is sold when the bid is accepted by the auctioneer."]
  -- CA:2960@RTC2960.1974908
  | .titleCA2960 =>
    ["On payment of the price bid for property sold, the delivery of the property with a bill of sale vests title in the purchaser."]
  -- CA:2961@RTC2961.1974908
  | .excessCA2961 =>
    ["Any excess in the proceeds of the sale over the taxes, penalties, and costs shall be returned to the owner of the property. Until claimed the excess shall be deposited in the county treasury, subject to the order of the owner or his successor in interest. Any excess in the proceeds of any sale heretofore or hereafter made becomes the property of the county if not claimed within three years after the date of sale."]
  -- CA:2962@RTC2962.1974908
  | .leftoverCA2962 =>
    ["The unsold portion of any property may be left at the place of sale at the risk of the owner."]
  -- CA:2963@RTC2963.199153224
  | .outerDeadlineCA2963 =>
    ["Property shall not be seized and sold for taxes on the unsecured roll after three years from the date taxes due become delinquent. The limitation period shall be tolled for any period during which collection actions are prohibited by bankruptcy laws or rules, or by court order."]
  -- CA:3002@RTC3002.1939154
  | .movedCA3002 =>
    ["If an assessee of property on the unsecured roll moves to another county, the official collecting taxes on the unsecured roll in the county in which the property was assessed may employ an attorney to sue for and collect the taxes in such official’s name. This does not relieve such official from any duties."]
  -- CA:3003@RTC3003.199012624
  | .civilCollectionCA3003 =>
    ["Where delinquent taxes or assessments, including those on personal property, are not a lien on real property sufficient, in the judgment of the tax collector or the board of supervisors, to secure the payment of the taxes or assessments, the county may, in any civil action, sue the taxpayer in its own name, including general partners of a partnership assessee, persons who have assumed the liability to pay the assessed taxes by contract or lease, or those persons who are the alter ego or successor in interest of a corporate assessee, for the recovery of the delinquent taxes or assessments, with penalties and costs. The county seat of the county in which the property was assessed shall be a proper place of trial."]
  -- CA:3004@RTC3004.1939154
  | .suitEvidenceCA3004 =>
    ["In any suit for taxes the roll, or a duly certified copy of any entry, showing the assessee, the property, and unpaid taxes or assessments, is prima facie evidence of the plaintiff’s right to recover."]
  -- CA:3005@RTC3005.1996872140
  | .serviceCostsCA3005 =>
    ["When a civil action is brought by the tax collector to recover delinquent unsecured property taxes, the sheriff or marshal shall specify, when the summons or process is returned, the costs which he or she would ordinarily be entitled to for that service and those costs shall be made a part of any judgment recovered by the tax collector and on payment or satisfaction of the judgment the costs shall be deposited in the county general fund."]
  -- CA:3007@RTC3007.199153225
  | .suitPeriodCA3007 =>
    ["Civil actions for delinquent taxes or assessments pursuant to Section 3003 shall be commenced within three years of the date upon which unsecured taxes became delinquent. The limitation period of this section shall be tolled for any and all periods during which a civil action described by this section is prohibited by federal bankruptcy laws or rules, or by a court order."]
  -- CA:3102@RTC3102.20011214
  | .amountCA3102 =>
    ["The clerk of the court immediately upon the filing of the certificate shall enter a judgment for the county against the assessee in the amount of the tax, penalty, and interest set forth in the certificate. The clerk of the court may file the judgment in a looseleaf book entitled “County Unsecured Property Tax Judgments.”"]
  -- CA:3104.5@RTC3104.5.19781126
  | .enforcementChargeCA3104_5 =>
    ["In addition to any penalty or fee imposed pursuant to this part, a penalty equal to the amount of any bond premium posted, or other costs incurred to enforce the judgment entered pursuant to this chapter shall be imposed."]
  -- CA:3105@RTC3105.1968911
  | .renewCA3105 =>
    ["Within 10 years from the date of the recording or within 10 years from the date of the last extension of the lien in the manner provided for in this section, the lien may be extended by recording in the office of the county recorder of the county an abstract or copy of the judgment. From the time of the recording the lien extends to the property for 10 years unless sooner released or otherwise discharged."]
  -- CA:3106@RTC3106.1968911
  | .executionCA3106 =>
    ["Execution shall issue upon the judgment upon request of the official collecting taxes on the unsecured roll in the same manner as execution may issue upon other judgments, and sales shall be held under such execution as prescribed in the Code of Civil Procedure."]
  -- CA:3201@RTC3201.19771242
  | .postponedSaleCA3201 =>
    ["Upon being directed by the Controller to sell a residential dwelling, pursuant to Chapter 4.5 (commencing with Section 14735) of Part 5.5 of Division 3 of Title 2 of the Government Code, the Department of General Services shall issue a warrant for the enforcement of the lien for postponed property taxes and the collection of all amounts secured thereby."]
  -- CA:3202@RTC3202.19771242
  | .warrantEquivalentCA3202 =>
    ["The warrant shall be recorded in the county in which the real property is located in such manner as will impart constructive notice of its recordation and shall be directed to the sheriff or marshal and shall have the same force and effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same force and effect as a levy of and sale pursuant to a writ of execution."]
  -- CA:3203@RTC3203.19771242
  | .advanceCA3203 =>
    ["The Department of General Services shall pay or advance to the sheriff or marshal, the same fees, commissions, and expenses as are provided by law for similar services pursuant to a writ of execution. The Department of General Services, and not the court, shall approve the fees for newspaper publication."]
  -- CA:3204@RTC3204.19771242
  | .feesToLienCA3204 =>
    ["The fees, commissions, and expenses incurred by the Department of General Services in the issuance, recordation, and enforcement of the warrant for collection of postponed property taxes shall be added to and become a part of the lien for postponed taxes."]
  -- CA:3353@RTC3353.1967894
  | .postingsCA3353 =>
    ["Publication shall be made pursuant to Section 6063 of the Government Code in the county. If no newspaper of general circulation is published in the county, the publication shall be made by posting in three public places in the county. The cost of publication shall be at no more than the rate fixed by the board of supervisors for other county advertising."]
  -- CA:3383@RTC3383.1967894
  | .publicationContractCA3383 =>
    ["The contracts for the publications shall include the publication of the proper portion of the published list and all other items relating to that portion of the published list required by law to be published."]
  -- CA:3384@RTC3384.1967894
  | .mayOrderCA3384 =>
    ["The board of supervisors may provide by order for mailing to each assessee on the published delinquent list a copy of the items delinquent assessed to him and, if so ordered, the copy shall be mailed to the assessee at his address as shown on the roll. This section gives no one any right to receive the copy of items delinquent, and neither the county nor any office or employee is liable for failure of the assessee to receive the copy or for any mistake in connection with the mailing."]
  -- CA:3438@RTC3438.198498821
  | .incorrectCA3438 =>
    ["If the tax collector discovers before the declaration that because of any error the tax on a parcel of real property should not be declared in default, he or she shall not declare it in default and the board of supervisors shall cause the assessor to enter the uncollected taxes on the next roll, to be collected like other taxes on that roll."]
  -- CA:3439@RTC3439.198498822
  | .enterRollCA3439 =>
    ["In appropriate columns on the delinquent roll, or the secured roll if the delinquent roll has been dispensed with, opposite each parcel separately valued the taxes on which have been declared in default, the tax collector shall enter “tax defaulted,” the date of the declaration, and the total amount declared to be in default."]
  -- CA:3442@RTC3442.198498825
  | .giveListCA3442 =>
    ["Within 30 days after the declaration of default, the tax collector shall furnish the auditor with a list of all tax-defaulted property. The auditor shall enter on the current roll immediately after the description of the property the fact and date of declaration of default."]
  -- CA:3443@RTC3443.198498826
  | .notifyAssessorCA3443 =>
    ["The tax collector shall transmit the list of property to the assessor who shall enter on his or her records the fact and date of the declaration of default."]
  -- CA:3443.5@RTC3443.5.198498827
  | .alternativeCA3443_5 =>
    ["In lieu of the procedure specified in Section 3443, where a machine-prepared roll is used, the fact and date of the declaration of default may be entered upon the reproduced roll."]
  -- CA:3444@RTC3444.198498828
  | .originalVoidCA3444 =>
    ["If the original declaration of default by operation of law is ever canceled or held void, the property shall be treated for all purposes as if in default in the next subsequent year for which it would have been validly declared in default but for the previous declaration of default."]
  -- CA:3451@RTC3451.20041948
  | .formPaymentCA3451 =>
    ["The tax collector may, in his or her discretion, accept any method of payment authorized by Section 2502, 2503.2, or 2504 in payment for tax-defaulted property and tax-defaulted property sold at public auction."]
  -- CA:3455@RTC3455.198883013
  | .dishonorCA3455 =>
    ["If any negotiable paper is not paid on due presentation for any reason, any record of payment made on any official record because of its acceptance shall be canceled, and the bid upon which the negotiable paper was accepted shall be voided as if no bid had been made, and the original owner’s right of redemption is revived."]
  -- CA:3691.3@RTC3691.3.198498837
  | .descriptionByCA3691_3 =>
    ["By June 15 of the year property is to become subject to a power of sale under Section 3691, the assessor shall furnish to the tax collector a metes and bounds or lot-block-tract description of the property."]
  -- CA:3693.1@RTC3693.1.200526411
  | .creditSaleCA3693_1 =>
    ["Notwithstanding Section 3693, the tax collector may make the sale of any property sold under this chapter a cash or deferred-payment transaction. If the tax collector approves the sale as a deferred-payment transaction, the tax collector may require a deposit in the amount of five thousand dollars ($5,000) or 10 percent of the minimum bid price, whichever is greater. The balance of the purchase price shall be paid by any method of payment authorized by Section 2502, 2503.2, or 2504, as specified by the tax collector and within a period specified by the tax collector not to exceed 90 days from the date of the close of auction as a condition precedent to the transfer of title to the purchaser. If the purchaser was required to pay a deposit prior to the date of the sale, the deposit shall be applied toward the purchase price of the property. Failure on the part of the successful bidder to consummate the sale within the period specified by the tax collector shall result in the forfeiture of the deposit and all rights he or she may have with respect to that property. Any forfeiture of deposit shall be distributed to the county general fund and shall not apply to outstanding delinquent taxes. Upon forfeiture the right of redemption shall revive."]
  -- CA:3694@RTC3694.199849714
  | .necessaryCA3694 =>
    ["A sale under this chapter shall take place only if approved by the board of supervisors."]
  -- CA:3698.8@RTC3698.8.20113525
  | .removeParcelCA3698_8 =>
    ["The tax collector, upon the recommendation of county counsel, may remove a parcel from the tax sale if it is deemed the removal is in the best interest of the county."]
  -- CA:3699@RTC3699.2009177
  | .lateResolutionCA3699 =>
    ["On receipt of the notice described in Section 3698, the board of supervisors shall by resolution either approve or disapprove the proposed sale and shall transmit a certified copy of the resolution to the tax collector within five days after its action. Failure to adopt or to transmit the resolution within the prescribed times shall not affect the validity of a sale approved by a board of supervisors."]
  -- CA:3700@RTC3700.20224517
  | .copyPublicationCA3700 =>
    ["Upon providing notice to the board of supervisors as required by Section 3698, the tax collector shall forward one copy to the clerk or secretary of the governing board of each taxing agency, other than the county, having the right to levy taxes or assessments on the property and may forward one copy to each nonprofit organization that has submitted, within one year prior to the next scheduled tax sale or prior to July 31 of the current calendar year, a written request to the tax collector for notification. The copy or copies shall be mailed, sent electronically, or delivered at least 30 days before the first publication or posting of the notice of intended sale. However, where the tax collector has on file a consent from each taxing agency, the tax collector may proceed to publish or post the notice of sale."]
  -- CA:3700.5@RTC3700.5.199849716
  | .stateCopyCA3700_5 =>
    ["Not less than 45 days nor more than 120 days before the proposed sale, the tax collector shall send notice of the proposed sale to the Controller. The notice shall state the date, time, and place of the proposed sale. The tax collector shall notify the Controller of any postponement of the tax sale and the date, time, and place of the sale."]
  -- CA:3705@RTC3705.1943669
  | .publicBidderCA3705 =>
    ["Any city or the State or any taxing agency or revenue district may bid on property."]
  -- CA:3708.1@RTC3708.1.199470534
  | .deliveredCA3708_1 =>
    ["Upon execution the tax collector shall immediately record the deed with the county recorder and pay the recording fees. Recording of the deed shall constitute delivery thereof to the grantee named in the deed."]
  -- CA:3708@RTC3708.199849718
  | .executeCA3708 =>
    ["On receiving the full purchase price at any sale under this chapter, the tax collector shall, without charge, execute a deed to the purchaser."]
  -- CA:3708.5@RTC3708.5.199470533
  | .clericalCA3708_5 =>
    ["If a deed to the purchaser contains a clerical error or misstatement of fact, a corrected deed may be issued by the tax collector and recorded with the county recorder without charge. The new deed shall contain a statement of reasons for its issuance and, as far as practical, shall be the same as the original except where corrected."]
  -- CA:3711@RTC3711.1939529
  | .conclusiveCA3711 =>
    ["Except as against actual fraud, the deed duly acknowledged or proved is conclusive evidence of the regularity of all proceedings from the assessment of the assessor to the execution of the deed, both inclusive."]
  -- CA:3713@RTC3713.198531623
  | .rankOfDeedsCA3713 =>
    ["It is hereby declared to be the policy of the state and the intent of the provisions of this code, that the final tax deed or deeds of all taxing agencies, including counties, cities and counties, cities, irrigation districts, reclamation districts, and other taxing agencies that annually levy, assess, and collect, or cause to be collected, taxes or assessments upon real property within the state, should be, and are hereby declared to be, upon a parity with each other, and that regardless of when the levy of those taxes or assessments is or has been made, and regardless of when the final tax deed or assessment deed is or has been taken by the taxing agency, that the rights of all taxing agencies and all those deeds shall be equal and upon a parity with each other."]
  -- CA:3719@RTC3719.19751053
  | .trustCA3719 =>
    ["The amount of the cost of advertising the sale, including but not limited to the published notice required by Section 3702, shall be deposited in the county general fund and the balance, excepting the recorder’s fee, shall be deposited in the delinquent tax sale trust fund."]
  -- CA:3721@RTC3721.198531631
  | .claimBasisCA3721 =>
    ["On receipt of the notice for claims, the governing board of each taxing agency, not also a revenue district, having taxes or assessments levied on the property for the fiscal year preceding that in which the property was sold, shall forward a share claim to the county auditor, stating, in detail, the amounts due on the property still unpaid to the taxing agency, claiming their share of the proceeds from the sale as is determined by the distribution made under this division. The claim shall set out all the municipal and special district tax rates applicable to the deeded property for the fiscal year preceding that in which the property was sold."]
  -- CA:3723@RTC3723.1939154
  | .stayShareCA3723 =>
    ["If the board of supervisors dispute the correctness of any share claim, the money received from the sale of the parcel involved in the disputed claim shall remain in the delinquent tax sale trust fund until the settlement of the claim by agreement of the governing boards or officers of the taxing agencies having delinquent taxes or assessments on the parcel or by judgment of a court."]
  -- CA:3726@RTC3726.20154549
  | .defendCA3726 =>
    ["A defense based on the alleged invalidity or irregularity of any proceeding instituted under this chapter can be maintained only in a proceeding commenced within one year after the date of execution of the tax collector’s deed or within one year of the date the board of supervisors determines that a tax deed sold under this part should not be rescinded pursuant to Section 3731, whichever is later."]
  -- CA:3727@RTC3727.198531632
  | .quietBuyerCA3727 =>
    ["Whenever property has been purchased at tax sale, the purchaser or any other person claiming through the purchaser may bring suit to quiet title to all or any portion of the property and prosecute it to final judgment."]
  -- CA:3771@RTC3771.1939154
  | .agreementTaxCA3771 =>
    ["As used in this chapter, “taxes” includes assessments."]
  -- CA:3772@RTC3772.1939154
  | .trusteeCA3772 =>
    ["As used in this chapter, “taxing agency” includes a county treasurer acting as trustee for a reclamation district and the “governing body” of a taxing agency includes such a county treasurer acting with the consent of the board of trustees of the reclamation district."]
  -- CA:3773@RTC3773.198531635
  | .equivalentCA3773 =>
    ["Whenever property becomes subject to a power of sale pursuant to Section 3691 for taxes, including taxes levied by a city or any taxing agency or for a revenue district the taxes of which are collected by county officers, the city or taxing agency or revenue district has all the rights under this chapter of a taxing agency to which property has been deeded for taxes."]
  -- CA:3775@RTC3775.1943669
  | .statePriceCA3775 =>
    ["Whenever the county or the State is the purchaser the price shall be agreed upon between the county board of supervisors and the State Controller and the governing body of any city in which such property may be located and such price shall be paid to the county tax collector for distribution."]
  -- CA:3776@RTC3776.19966993
  | .noSaleCA3776 =>
    ["Notwithstanding anything to the contrary, no parcel for which a tax certificate has been sold and not canceled shall be sold or deeded to any taxing agency unless the taxing agency deposits into the applicable tax certificate redemption fund, held by the tax collector, the total amount required to be paid to the holder of the tax certificate pursuant to Section 4527."]
  -- CA:3791@RTC3791.20049445
  | .priorAgencyCA3791 =>
    ["Whenever property tax defaulted for five years or more, or three years or more in the case of nonresidential commercial property, as defined in Section 3691, in an applicable county, has been sold for taxes for two or more years or has been deeded for taxes to a taxing agency other than the state, the governing body of the taxing agency may, as provided in this article, make an agreement with the board of supervisors of the county in which the property is situated for the purchase of, or for an option to purchase, all or any of the tax-defaulted property or any part thereof including a right-of-way or other easement. When a part of a tax-defaulted parcel is sold the balance continues subject to redemption, if the right of redemption has not been terminated, and shall be separately valued for the purpose of redemption in the manner provided by Chapter 2 (commencing with Section 4131) of Part 7 of this division, except that no application need be made."]
  -- CA:3791.3@RTC3791.3.20049446
  | .otherPublicCA3791_3 =>
    ["Whenever property has been tax defaulted for five years or more, or three years or more in the case of nonresidential commercial property, as defined in Section 3691, in an applicable county, whether or not the property is subject to or has been sold or deeded for taxes to a taxing agency other than the state, the state, county, any revenue district the taxes of which on the property are collected by county officers, or a redevelopment agency created pursuant to the California Community Redevelopment Law, may purchase the property or any part thereof, including any right-of-way or other easement, pursuant to this chapter. A redevelopment agency, however, may only purchase this tax-defaulted property located within a designated survey area."]
  -- CA:3792@RTC3792.20049447
  | .jointCA3792 =>
    ["If property tax defaulted for more than five years, or more than three years in the case of nonresidential commercial property, as defined in Section 3691, in an applicable county, has been sold for taxes for two or more years or has been deeded for taxes to two or more taxing agencies, they may make a joint agreement with the board of supervisors under this article. The joint agreement may provide for the conveyance of all or any interest in the property to one of them or to any combination of them."]
  -- CA:3794@RTC3794.1939154
  | .maxOptionCA3794 =>
    ["No option to purchase property under this article shall be given for longer than three years."]
  -- CA:3795@RTC3795.20006069
  | .controllerCA3795 =>
    ["The agreement shall be submitted to the Controller. If he or she does not approve the agreement, he or she shall return the agreement to each party with a statement of his or her objections to it, and thereafter a new or modified agreement may be made. If the Controller approves the agreement, he or she shall sign the executed copy, return the signed agreement to the tax collector, and keep a copy on file in his or her office."]
  -- CA:3798@RTC3798.1947852
  | .publishAgreementCA3798 =>
    ["The notice of agreement shall be published once a week for three successive weeks in a newspaper of general circulation published in the county, or, if none, then by posting copies of the notice in three public places in the county."]
  -- CA:3800@RTC3800.19771120
  | .costToAgencyCA3800 =>
    ["The cost of giving the notice of agreement shall be paid by the taxing agency or nonprofit organization by which the property is to be or may be purchased."]
  -- CA:3804.2@RTC3804.2.199252329
  | .fixRequiredCA3804_2 =>
    ["If a deed to the purchaser contains a clerical error or misstatement of fact, a corrected deed shall be issued by the tax collector and recorded with the county recorder without charge. The new deed shall contain a statement of reasons for its issuance and, as far as practical, shall be the same as the original except where corrected. The tax collector shall send a conformed copy of the new deed to the Controller."]
  -- CA:3808@RTC3808.1983128128
  | .trustFundCA3808 =>
    ["Any payment required by an agreement under this chapter shall be made to the county tax collector and, except as provided for in Section 3791.5, shall be deposited, like tax collections, in the delinquent tax sale trust fund and shall be distributed under Chapter 1.3 (commencing with Section 4671) of Part 8."]
  -- CA:3810@RTC3810.1971244
  | .crossProceedCA3810 =>
    ["A defense or cross-complaint based on the alleged invalidity or irregularity of any agreement or deed executed under this article can only be maintained in a proceeding commenced within a year after the execution of the instrument."]
  -- CA:3813@RTC3813.19741101
  | .saleMarginCA3813 =>
    ["The tax collector shall note the fact and date of a sale under this chapter on the margin of each delinquent and current roll on which the property appears, opposite the property sold. Any charges against the collector having custody of the delinquent and current rolls shall be reduced accordingly."]
  -- CA:3841@RTC3841.198531640
  | .coagencyCA3841 =>
    ["If any property, whether subject to a power of sale pursuant to Section 3691 or not, is deeded for taxes to two or more taxing agencies, any one or more of them may sell and convey its or their interest in all or any portion of the property to any one or more of them for any agreed price and terms. Any one of them may, by itself or with another taxing agency, make the purchase."]
  -- CA:3951@RTC3951.198531642
  | .knownClaimantCA3951 =>
    ["The complaint shall include as defendants to the action, all persons who are known to plaintiff or who appear of record to have some interest in or claim or cloud on the land described in plaintiff’s complaint, arising prior to the date of the tax deed, other than persons owning a special assessment unless plaintiff seeks to determine the interest or claim of those persons. The state may be made a party defendant where the property was sold prior to September 10, 1984."]
  -- CA:3952@RTC3952.198531643
  | .unknownCA3952 =>
    ["The complaint may further include as defendants persons unknown to plaintiff who claim any right, interest, lien, or claim on the land or cloud upon the title of plaintiff thereto arising prior to the date of the tax deed. In any case in which any person who appears to have had an interest in the land or any claim or cloud upon the title of the plaintiff thereto is known to be dead, the heirs and devisees of that person may be sued as “the heirs and devisees” of the person, naming him or her, or if the person is believed to be dead and that belief is alleged in the complaint on information and belief then the heirs and devisees of that person may also be sued as “the heirs and devisees” of that person, naming him or her, provided that the person is also named as a defendant."]
  -- CA:3953@RTC3953.1943897
  | .unknownOrdinaryCA3953 =>
    ["All unknown defendants, except unknown defendants owning a special assessment, shall be described in the complaint, as follows: “Also all other persons unknown, claiming any right, title, estate, lien or interest in the real property described in the complaint, adverse to plaintiff’s ownership or any cloud upon plaintiff’s title thereto.”"]
  -- CA:3954@RTC3954.1943897
  | .specialLienNameCA3954 =>
    ["Unknown defendants owning or claiming an interest in a special assessment shall be described in the complaint, as follows: “The owner or any person claiming an interest in a special assessment lien (here describe said lien as it is described in the bond or assessment records of the district in which it was issued).”"]
  -- CA:3955@RTC3955.1943897
  | .necessaryPartiesCA3955 =>
    ["Whenever unknown defendants owning or claiming an interest in special assessments are made parties defendant, the following persons shall also be made parties defendant: (a) The payee, as shown by the bond representing the special assessment, if any; (b) the owner of the special assessment, or any person claiming an interest therein, as shown by the treasurer’s records; and (c) the treasurer, as collecting agent and trustee of the funds collected for unknown owners of a special assessment or persons claiming an interest therein."]
  -- CA:3956@RTC3956.1943897
  | .pendenceCA3956 =>
    ["Within 10 days after the filing of the complaint, plaintiff shall file or cause to be filed in the office of the county recorder of the county where the property is situated, a notice of the pendency of the action, containing the matters required by Section 409 of the Code of Civil Procedure."]
  -- CA:3957@RTC3957.19691611
  | .summonsContentsCA3957 =>
    ["Any summons that is issued shall contain the matters required by Section 412.20 of the Code of Civil Procedure, and in addition, a description of the property and a statement of the object of the action. In the summons, the unknown defendants shall be designated as they are in the complaint."]
  -- CA:3958@RTC3958.1943897
  | .postingCA3958 =>
    ["Within 30 days after the issuance of the summons, the plaintiff shall post, or cause to be posted, a copy thereof in a conspicuous place on the property."]
  -- CA:3959@RTC3959.19691611
  | .knownServiceCA3959 =>
    ["All known defendants shall be served in the manner provided by law for the service of a summons in a civil action."]
  -- CA:3960@RTC3960.19691611
  | .unknownServiceCA3960 =>
    ["All unknown defendants shall be served by publication as provided for in Section 415.50 of the Code of Civil Procedure, but it must appear by affidavit that the plaintiff used reasonable diligence to ascertain the identity of the unknown defendants and to ascertain the identity of any persons sued as heirs and devisees."]
  -- CA:3961@RTC3961.1943897
  | .rightsByPublicationCA3961 =>
    ["All unknown defendants served by publication shall have the same rights as are provided by law for other defendants upon whom personal service or service by publication is made. The action shall proceed against the unknown defendants in the same manner as against the other defendants who are served personally or by publication. Regardless of any legal disability, any unknown defendant, who has been served, and anyone claiming under him, who has or claims to have any right, title, estate, lien or interest in the property, or cloud upon the title thereto, or who owns or claims to own an interest in a special assessment lien adverse to plaintiff at the time of the commencement of the action, shall be concluded by a judgment in the action as if the action were brought against and personal service made upon that person by his or her name. Service shall be deemed complete upon the completion of the publication."]
  -- CA:3965@RTC3965.197673
  | .proceedsToTreasurerCA3965 =>
    ["If the court orders a sale of the property or a partition thereof, the same shall be made in accordance with the provisions of Title 10.5 (commencing with Section 872.010) of Part 2, of the Code of Civil Procedure, except that proceeds of sale belonging to unknown special assessment owners, or persons claiming an interest in said special assessments, shall be paid to the treasurer, to be held by him as in like instances of collections by said treasurer of special assessments."]
  -- CA:3968@RTC3968.19451126
  | .bindingCA3968 =>
    ["The decree, after it has become final, is conclusive against all the persons named in the complaint who have been served and all unknown persons and the heirs and devisees of any named defendant served as in this chapter provided."]
  -- CA:3971@RTC3971.1943897
  | .treasurerCA3971 =>
    ["“Treasurer,” as used in this chapter, means any person who is the custodian of the funds collected on special assessments and/or has the duty to cancel the assessments upon the payment thereof."]
  -- CA:3972@RTC3972.1943897
  | .specificCA3972 =>
    ["“Special assessment,” as used in this chapter, means any assessment levied pursuant to any of the improvement acts of the State of California, whether or not represented by a bond, and which are liens upon a specific parcel of real property."]
  -- CA:4101@RTC4101.198498869
  | .stillRedeemCA4101 =>
    ["Tax-defaulted property may be redeemed until the right of redemption is terminated."]
  -- CA:4101.5@RTC4101.5.199552711
  | .additionalCA4101_5 =>
    ["The tax collector may provide notification of the tax defaulted status of the property to the property owner. This notice is in addition to the notification required by Section 2612."]
  -- CA:4104.3@RTC4104.3.1976156
  | .chargeCollectorCA4104_3 =>
    ["After the settlement under Section 2630, the delinquent roll, or a photographic copy thereof, shall remain on file in the tax collector’s office and the auditor shall charge the tax collector with the amount of taxes, penalties and costs unpaid as shown on the delinquent roll."]
  -- CA:4106.1@RTC4106.1.19711177
  | .receiptCA4106_1 =>
    ["With the approval of the board of supervisors the tax collector may establish a procedure for making and preserving a record of individual redemption and installment payments. When such a procedure is established, receipts for redemption and installment payments made by mail shall only be issued when a receipt is requested by the person making payment. The redemption certificate or installment plan form shall contain a statement that receipts will not be issued for payments made by mail unless a receipt is requested by the person making payment, and an appropriate place in which the taxpayer may request a receipt shall be provided on the redemption certificate and the installment plan form. Receipts requested shall be furnished without cost to the taxpayer."]
  -- CA:4113@RTC4113.198531648
  | .quietTitleCA4113 =>
    ["Whenever tax-defaulted property is redeemed, the redemptioner or any other person claiming through the redemptioner may bring suit to quiet title to all or any portion of the property and prosecute it to final judgment."]
  -- CA:4142@RTC4142.19681293
  | .removeCreditCA4142 =>
    ["Where delinquent taxes are being paid in installments, and a lien is sought to be satisfied and removed under this chapter, there shall be credited on the amount required to satisfy and remove the lien an amount which bears the same proportion to the amount which has been paid in installments on the whole assessment as the amount required to satisfy and remove the lien, excepting the redemption fee, bears to the amount necessary to redeem the whole assessment, excepting the redemption fee."]
  -- CA:4159@RTC4159.19681293
  | .remainderRulesCA4159 =>
    ["In all other respects, the redemption shall be made in the ordinary manner."]
  -- CA:4187@RTC4187.1939154
  | .backTaxCA4187 =>
    ["As used in this chapter, “back taxes” means all payments required to be made under any provision of law allowing payment of delinquent taxes in installments, except payments of current taxes due on the property and the penalties and costs on the current taxes."]
  -- CA:4219@RTC4219.1968784
  | .firstFifthCA4219 =>
    ["Election to pay delinquent taxes in installments is made by payment, in the same manner as a redemption, of 20 percent, or more, of the redemption amount. All current taxes, with penalties thereon, due or coming due in the fiscal year in which this first payment is made shall be paid before the delinquency date of the last installment of current taxes, except that if the election to pay delinquent taxes in installments is made on or after the delinquency date of the last installment of current taxes in any fiscal year, the current taxes, with penalties and costs thereon, shall be paid with or prior to the installment payment."]
  -- CA:4226@RTC4226.19391076
  | .usualCA4226 =>
    ["Except as provided in this article, the redemption shall be made in the usual manner."]
  -- CA:4336@RTC4336.19909929
  | .allPlansCA4336 =>
    ["When property is redeemed on which delinquent taxes have been paid in installments, there shall be credited on the amount necessary to redeem the total amount of back taxes previously paid, including an allowance for interest paid pursuant to Section 4221. The credit shall be allowed after computation of the amount necessary to redeem."]
end TaxLaw.SingleDecisionsRecordedPropertyCollectionFrom2857Law
