import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Law
open Lean

inductive Code where
  | newDistrictCA2263_2
  | replaceByVoteCA2265
  | timberDistributionCA2266_2
  | baseErrorCA2267
  | beyondCA2270
  | laborCA2271_15
  | obligatoryPurposeCA2272
  | publicLeaseCA2273_2
  | disasterNoteCA2275
  | incorrectRateDebtCA2276
  | rateElectionCA2277
  | organizationChargesCA2278
  | interest54902CA2279_1
  | municipalityCA2280_1
  | combineVoteCA2289
  | organizationCA2295
  | boundaryCA2296
  | carryOverCA2297
  | exceedCA2298
  | impartialCA2299
  | functionalTestCA2305
  | articleEightCA2306
  | singleResetCA2309
  | rateErrorCA2325_1
  | localReportCA2325
  | missedFilingCA2326
  | countyCA11101
  | operativeCA11104
  | repealCA11105
  | transferCA11107
  | residenceCA11108
  | payCountyCA11155
  | countySitusCA11156
  | countyCA11902
  | numberCA11911_1
  | paysCA11912
  | mobileCA11913
  | publicAcquisitionCA11922
  | reconveyCA11928
  | financingCA11929
  | giftCA11930
  | recordFaceCA11932
  | recordingCA11933
  | refundCA11934
  | registryUS5802
  | consistentUS5846
  | maximaUS5871
  | continuingCA36036
  | fundNetCA36041
  | invalidityCA36043
  | byReferenceCA7203_2
  | protectedHireCA7233
  | boardCollectionCA7283
  | remainderCA7284_14
  | endActCA7284_16
  | defaultLawCA75_53
  | notReimbursableCA75_66
  | accessoryChargesCA75_72
  | coinsCA2502
  | eftCA2503_1
  | specialFundsCA2503
  | bankDepositCA2507
  | refundBankCA2508
  | warrantOrderCA2511
  | notePenaltyCA2516
  | collectAllCA2602
  | initialChargeCA2603
  | subsequentChargeCA2604
  | publicationCA2610
  | thirdPartyBillCA2610_6
  | dischargeFilingCA2611_1
  | orderAmountCA2611_3
  | markDefaultCA2612
  | substituteCA2612_6
  | placeCA2613
  | entryOnRollCA2614
  | listsCA2614_5
  | ineligibilityNoticeCA2615_5
  | defaultDetailsCA2624
  | auditorReportCA2628
  | oathCA2629
  | creditAtFinalCA2630
  | personalExposureCA2632
  | officeSuitCA2633
  | initialEvidenceCA2634
  | delinquentRollCA2707
  | retentionBurdenCA2780
  | identityCA2780_5
  | wrongStubCA2783
  | remainderCA2812
  | auditPartCA2824
  | eliminateCA2851
  | bookCA2853
  | makeAvailableCA2856
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .newDistrictCA2263_2 => "2263.2"
  | .replaceByVoteCA2265 => "2265"
  | .timberDistributionCA2266_2 => "2266.2"
  | .baseErrorCA2267 => "2267"
  | .beyondCA2270 => "2270"
  | .laborCA2271_15 => "2271.15"
  | .obligatoryPurposeCA2272 => "2272"
  | .publicLeaseCA2273_2 => "2273.2"
  | .disasterNoteCA2275 => "2275"
  | .incorrectRateDebtCA2276 => "2276"
  | .rateElectionCA2277 => "2277"
  | .organizationChargesCA2278 => "2278"
  | .interest54902CA2279_1 => "2279.1"
  | .municipalityCA2280_1 => "2280.1"
  | .combineVoteCA2289 => "2289"
  | .organizationCA2295 => "2295"
  | .boundaryCA2296 => "2296"
  | .carryOverCA2297 => "2297"
  | .exceedCA2298 => "2298"
  | .impartialCA2299 => "2299"
  | .functionalTestCA2305 => "2305"
  | .articleEightCA2306 => "2306"
  | .singleResetCA2309 => "2309"
  | .rateErrorCA2325_1 => "2325.1"
  | .localReportCA2325 => "2325"
  | .missedFilingCA2326 => "2326"
  | .countyCA11101 => "11101"
  | .operativeCA11104 => "11104"
  | .repealCA11105 => "11105"
  | .transferCA11107 => "11107"
  | .residenceCA11108 => "11108"
  | .payCountyCA11155 => "11155"
  | .countySitusCA11156 => "11156"
  | .countyCA11902 => "11902"
  | .numberCA11911_1 => "11911.1"
  | .paysCA11912 => "11912"
  | .mobileCA11913 => "11913"
  | .publicAcquisitionCA11922 => "11922"
  | .reconveyCA11928 => "11928"
  | .financingCA11929 => "11929"
  | .giftCA11930 => "11930"
  | .recordFaceCA11932 => "11932"
  | .recordingCA11933 => "11933"
  | .refundCA11934 => "11934"
  | .registryUS5802 => "US:5802"
  | .consistentUS5846 => "US:5846"
  | .maximaUS5871 => "US:5871"
  | .continuingCA36036 => "36036"
  | .fundNetCA36041 => "36041"
  | .invalidityCA36043 => "36043"
  | .byReferenceCA7203_2 => "7203.2"
  | .protectedHireCA7233 => "7233"
  | .boardCollectionCA7283 => "7283"
  | .remainderCA7284_14 => "7284.14"
  | .endActCA7284_16 => "7284.16"
  | .defaultLawCA75_53 => "75.53"
  | .notReimbursableCA75_66 => "75.66"
  | .accessoryChargesCA75_72 => "75.72"
  | .coinsCA2502 => "2502"
  | .eftCA2503_1 => "2503.1"
  | .specialFundsCA2503 => "2503"
  | .bankDepositCA2507 => "2507"
  | .refundBankCA2508 => "2508"
  | .warrantOrderCA2511 => "2511"
  | .notePenaltyCA2516 => "2516"
  | .collectAllCA2602 => "2602"
  | .initialChargeCA2603 => "2603"
  | .subsequentChargeCA2604 => "2604"
  | .publicationCA2610 => "2610"
  | .thirdPartyBillCA2610_6 => "2610.6"
  | .dischargeFilingCA2611_1 => "2611.1"
  | .orderAmountCA2611_3 => "2611.3"
  | .markDefaultCA2612 => "2612"
  | .substituteCA2612_6 => "2612.6"
  | .placeCA2613 => "2613"
  | .entryOnRollCA2614 => "2614"
  | .listsCA2614_5 => "2614.5"
  | .ineligibilityNoticeCA2615_5 => "2615.5"
  | .defaultDetailsCA2624 => "2624"
  | .auditorReportCA2628 => "2628"
  | .oathCA2629 => "2629"
  | .creditAtFinalCA2630 => "2630"
  | .personalExposureCA2632 => "2632"
  | .officeSuitCA2633 => "2633"
  | .initialEvidenceCA2634 => "2634"
  | .delinquentRollCA2707 => "2707"
  | .retentionBurdenCA2780 => "2780"
  | .identityCA2780_5 => "2780.5"
  | .wrongStubCA2783 => "2783"
  | .remainderCA2812 => "2812"
  | .auditPartCA2824 => "2824"
  | .eliminateCA2851 => "2851"
  | .bookCA2853 => "2853"
  | .makeAvailableCA2856 => "2856"

def Code.words : Code → List String
  -- CA:2263.2@RTC2263.2.1973358
  | .newDistrictCA2263_2 =>
    ["After the effective date of this section the formation of a special district shall not be effective for property tax purposes unless a maximum property tax rate has been established by the voters of the district pursuant to the provisions of Article 6 (commencing with Section 2285) provided, however, that the maximum property tax rate for a maintenance district formed pursuant to the Improvement Act of 1911 or the Municipal Improvement Act of 1913 may be established prior to or concurrently with the formation of such district by any petition or by supplemental written consent executed by property owners holding at least 60 percent in area of the land to be benefited. The procedures for such petition or supplemental written consent shall follow the procedures provided in the Majority Protest Act of 1931."]
  -- CA:2265@RTC2265.1973358
  | .replaceByVoteCA2265 =>
    ["In lieu of the maximum property tax rates established by other provisions of this article, the voters of a local agency may establish a maximum property tax rate for such agency pursuant to the provisions of Article 6 (commencing with Section 2285)."]
  -- CA:2266.2@RTC2266.2.1976176
  | .timberDistributionCA2266_2 =>
    ["As used in Section 2266, “property tax revenue” includes revenue distributed in the prior fiscal year to local government by the state pursuant to the Timber Yield Tax Law (Part 18.5 (commencing with Section 38101), Division 2)."]
  -- CA:2267@RTC2267.1973358
  | .baseErrorCA2267 =>
    ["In the event that an error or omission occurred in determining the property tax rate which was levied by, or on behalf of, a local agency in either the 1971–1972 fiscal year or the 1972–1973 fiscal year, the maximum property tax rate for such agency for purposes of this chapter shall be the property tax rate which would have been levied, in either such fiscal year, if such error or omission had not occurred."]
  -- CA:2270@RTC2270.1975486
  | .beyondCA2270 =>
    ["A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) to pay the cost of: (1) interest and redemption charges on bonded or other indebtedness authorized prior to the effective date of this section, together with any reserve or sinking funds required in connection therewith; (2) interest and redemption charges on bonded or other indebtedness authorized after the effective date of this section by the voters of such agency, together with any reserve or sinking funds required in connection therewith; (3) interest charges on notes of a local agency issued in anticipation of bonds, if such bonds were authorized prior to the effective date of this section or were authorized by the voters of such agency after the effective date of this section, and if the principal amount of any such notes is payable only from proceeds of the sale of such bonds; (4) interest and redemption charges on refunding bonds or on bonds issued pursuant to Section 53541 of the Government Code or Section 71960 of the Water Code, together with any reserve or sinking funds required in connection therewith; (5) retirement and pension benefits or plans which are being provided pursuant to provisions of a city or county charter or which have been specifically approved by the voters of a local agency; and (6) payments or contributions which are required to be made to a special fund by specific provision of a city or county charter; provided, however, that this subdivision shall not apply to any city or county whose charter contains a provision permitting the governing body to suspend or defer such payments or contributions upon making a finding that statutory limitations on ad valorem property taxation limit the ability of the city or county to make such payments or contributions."]
  -- CA:2271.15@RTC2271.15.1976586
  | .laborCA2271_15 =>
    ["Notwithstanding the provisions of Section 2271.1, an additional levy made prior to January 1, 1976, pursuant to the provisions of Section 2271 to pay costs mandated by the 1974 amendments to the Fair Labor Standards Act, or regulations issued pursuant thereto, shall not be invalidated and may continue to be made to meet recurring costs resulting from any program or activity undertaken or implemented by a local agency in order to comply with such amendments or regulations, notwithstanding the repeal, stay or invalidation of such amendments or regulations, if the repeal, stay or invalidation of such amendments or regulations occurs or occurred after the local agency has made such additional levy or has incurred continuing obligations in order to implement the mandated program or activity."]
  -- CA:2272@RTC2272.1973358
  | .obligatoryPurposeCA2272 =>
    ["A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) for the purpose of complying with Sections 5302.5, 6467, 6468, 8809, and 10206 of the Streets and Highways Code or with Section 43240 of the Government Code or with Article 1 (commencing with Section 13371) of Chapter 7.5 of Division 6 of the Public Utilities Code."]
  -- CA:2273.2@RTC2273.2.19741261
  | .publicLeaseCA2273_2 =>
    ["If, prior to January 1, 1973, a local agency was a party to any contract or lease, the terms of which provide (1) that the local agency shall make payments to the federal government, the State of California or any other local agency and (2) that the governing body of such local agency shall, whenever necessary, levy an ad valorem property tax sufficient to provide for all payments under the contract or lease in a timely manner, such local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) for the purpose of making such payments as are required by such contract or lease; provided, that, the provisions of this section shall apply to a contract or lease signed after January 1, 1973, which contains the terms stated in (1) and (2) above if the terms of such contract or lease are designed to prevent an increase in the burden on the taxpayers of the local agency by means of providing for a reduction in payments under a contract or lease signed before January 1, 1973, to which this section is applicable, in amounts at least equal to the payments required under the contract or lease signed after January 1, 1973."]
  -- CA:2275@RTC2275.1973358
  | .disasterNoteCA2275 =>
    ["A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) to pay the cost of interest and redemption charges, together with any reserve or sinking funds required in connection therewith, on any note or other evidence of indebtedness which such agency is authorized by statute to issue in the event of emergencies involving major damage to, and destruction of, such agency’s works or facilities. Such rate shall be levied without regard to the provisions of Section 2274."]
  -- CA:2276@RTC2276.1973358
  | .incorrectRateDebtCA2276 =>
    ["A local agency to which Section 2267 is applicable, may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to Section 2267 for the purpose of repaying any indebtedness which was incurred in order to pay the operating costs of such agency during the fiscal years in which an error or omission occurred in determining the property tax rate for such agency."]
  -- CA:2277@RTC2277.1973358
  | .rateElectionCA2277 =>
    ["A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) for the purpose of paying the actual cost of holding an election pursuant to the provisions of Article 6 (commencing with Section 2285)."]
  -- CA:2278@RTC2278.1973358
  | .organizationChargesCA2278 =>
    ["In the event that a local agency is required to pay or is authorized to collect any fees, assessments, charges or obligations as a term or condition of a “governmental reorganization,” as such term is defined in Section 2295, the local agency may levy, or have levied on its behalf, a rate, in addition to the maximum property tax rate established pursuant to this chapter, for the purpose of paying or collecting the actual amount of such fees, assessments, charges, or obligations."]
  -- CA:2279.1@RTC2279.1.1979516
  | .interest54902CA2279_1 =>
    ["A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter for interest and redemption charges on amounts borrowed pursuant to Section 54902.1 of the Government Code."]
  -- CA:2280.1@RTC2280.1.1977309
  | .municipalityCA2280_1 =>
    ["A city may levy, or have levied on its behalf, a rate in addition to the maximum tax rate established pursuant to this chapter in order to comply with the provisions of Section 43073 of the Government Code."]
  -- CA:2289@RTC2289.1973358
  | .combineVoteCA2289 =>
    ["Whenever possible, elections to approve maximum property tax rates shall be consolidated with other elections. In the event that an election to approve a maximum property tax rate is not consolidated with another election, the governing body calling the election shall state, in the resolution calling the election, the reasons why such consolidation is impracticable."]
  -- CA:2295@RTC2295.1973358
  | .organizationCA2295 =>
    ["As used in this article “governmental reorganization” means any formation of, annexation to, detachment from, consolidation of, dissolution of, or other territorial adjustment in the boundaries of, a local agency. “Governmental reorganization” includes those boundary adjustments of local agencies which are not subject to the provisions of Chapter 6.6 (commencing with Section 54773) of Part 1, Division 2, Title 5 or of Division 1 (commencing with Section 56000) of Title 6 of the Government Code, as well as those boundary adjustments of local agencies which are subject to such provisions of the Government Code."]
  -- CA:2296@RTC2296.1973358
  | .boundaryCA2296 =>
    ["Except as provided in Section 2263.2, whenever a governmental reorganization occurs, the maximum property tax rate for any local agency whose boundaries are changed by such reorganization shall be determined as provided in this article."]
  -- CA:2297@RTC2297.19741085
  | .carryOverCA2297 =>
    ["In the event that the boundaries of a local agency are altered by a governmental reorganization, or that a local agency becomes responsible, as a result of a governmental reorganization, for providing a program or service it has not heretofore provided, the maximum property tax rate for such an agency, after the reorganization has occurred, shall continue to be the maximum property tax rate which had been established, pursuant to the provisions of this article or of Article 4, for such agency prior to the reorganization."]
  -- CA:2298@RTC2298.1973358
  | .exceedCA2298 =>
    ["In the event that a governmental reorganization makes it necessary or desirable for a local agency to exceed the maximum property tax rate provided in Section 2297, the governing body of such agency shall call an election pursuant to the provisions of Article 6 to establish a new maximum property tax rate for such agency. Such an election may be consolidated with any election which may be called on the proposed governmental reorganization."]
  -- CA:2299@RTC2299.1973358
  | .impartialCA2299 =>
    ["In the event than an election is required in order to approve and effectuate a governmental reorganization, the impartial analysis of the governmental reorganization prepared for the ballot pamphlet shall indicate the maximum property tax rate which will be applicable in the event the governmental reorganization is approved."]
  -- CA:2305@RTC2305.19741085
  | .functionalTestCA2305 =>
    ["As used in this article “functional consolidation” means the transfer, from one local agency to another, of both of the following: (1) the responsibility for providing a program or a service to an area within the jurisdiction of the transferring agency and (2) the responsibility for levying a property tax rate within such area to pay the cost of such service or program. Functional consolidation does not refer to any transfer of responsibility for providing a program or a service when such transfer occurs as a result of a “governmental reorganization” as such term is defined in Section 2295; in such event, the maximum property tax rates for any affected local agency shall be determined solely as provided in Article 7 (commencing with Section 2295) of this chapter."]
  -- CA:2306@RTC2306.1973358
  | .articleEightCA2306 =>
    ["Whenever a functional consolidation occurs, the maximum property tax rate for any local agency affected by such functional consolidation shall be determined as provided in this article."]
  -- CA:2309@RTC2309.1973358
  | .singleResetCA2309 =>
    ["Any adjustment in the maximum property tax rate of a local agency made pursuant to Section 2308 shall only be made in the first full fiscal year after the functional consolidation has occurred."]
  -- CA:2325.1@RTC2325.1.1977309
  | .rateErrorCA2325_1 =>
    ["In the event that the Controller determines that an error has occurred in establishing a property tax rate levied pursuant to any provision of this chapter, he shall immediately notify the local agency of such error and the local agency shall reduce its property tax rate by an appropriate amount for the next succeeding fiscal year. In the event that a local agency fails to make such a reduction in its property tax rate, the Controller shall request the Attorney General to bring an action under Chapter 2 (commencing with Section 1084) of Title 1 of Part 3 of the Code of Civil Procedure to force a reduction in the rate."]
  -- CA:2325@RTC2325.1983128122
  | .localReportCA2325 =>
    ["Annually, no later than 15 days after the property tax rate for a local agency has been fixed, each local agency shall report to the Controller, on a form to be specified by the Controller, the property tax rate levied by, or on behalf of, the agency for the current fiscal year. That information shall show the amount of the rate, if any, levied pursuant to Sections 2260, 2261, 2262, 2263, 2263.1, 2263.2, 2264, 2265, 2266, 2266.1, 2267, 2270, 2271, 2272, 2273, 2274, 2275, 2276, 2277, 2278, 2279 and 2280. That information shall also show any property tax rate authorized or levied pursuant to the provisions of Article 6 (commencing with Section 2285), Article 7 (commencing with Section 2295), and Article 8 (commencing with Section 2305). Information with respect to any rate levied pursuant to Section 2270 shall also indicate the rate levied to pay interest and redemption charges on bonded indebtedness, the rate levied to pay the cost of retirement and pension benefits and the rate levied to make payments to special funds as required by charter. The Controller shall, by regulation, require any tax rate exempt from rate limitations imposed by this chapter to be reported in the manner specified by this section."]
  -- CA:2326@RTC2326.1973358
  | .missedFilingCA2326 =>
    ["If a local agency fails to file the report required by Section 2325 by October 15, the Controller, in the succeeding fiscal year, shall reduce by 10 percent or five thousand dollars ($5,000), whichever is less, the payment he is required to make to such agency based on claims filed pursuant to Section 16113 of the Government Code."]
  -- CA:11101@RTC11101.19671221
  | .countyCA11101 =>
    ["This part is applicable only in a county which has adopted a general plan providing for a network of county expressways and has financed the first phase of the construction of such highways from a county highway bond issue totaling at least seventy million dollars ($70,000,000). This part is necessary to provide needed revenue to continue further construction of such an expressway system without increasing the property tax."]
  -- CA:11104@RTC11104.19671221
  | .operativeCA11104 =>
    ["No vehicle license fee ordinance adopted pursuant to this part shall be effective for any calendar year prior to 1968, nor unless it is adopted and a certified copy thereof delivered to the Department of Motor Vehicles at least four months prior to the first day of January for the calendar year for which it is to be operative."]
  -- CA:11105@RTC11105.19671221
  | .repealCA11105 =>
    ["A vehicle license fee ordinance adopted pursuant to this part may be repealed by action of the board of supervisors of the county. A repeal of any vehicle license fee ordinance adopted pursuant to this part shall not be effective for any calendar year unless the board of supervisors takes action to repeal the ordinance at least four months prior to the first day of January the year for which it is to be repealed."]
  -- CA:11107@RTC11107.19671221
  | .transferCA11107 =>
    ["All vehicle license fees shall be collected by the Department of Motor Vehicles pursuant to a contract with the county and shall be transmitted to the county by the department periodically as promptly as feasible, and the department shall charge the county for the department’s services specified in this section and Section 11106 such amount as will reimburse the department for the actual additional cost to it in rendering the services. Refunds to licensees pursuant to Part 5 of Division 2 of this code as incorporated in the vehicle license fee ordinance shall be made and administered as provided in such contract."]
  -- CA:11108@RTC11108.19671221
  | .residenceCA11108 =>
    ["A person shall, for the purposes provided in this part, be presumed to be operating a vehicle on the public highways only in the county of residence as it is reflected in the registration records of the Department of Motor Vehicles and he shall be subject to a vehicle license fee under this part only in that county. The department is authorized to establish administrative procedures for the collection of vehicle license fees. In determining the place of residence of a person the department shall be entitled to rely upon the address reflected in its records unless any such person or persons or county or district shall establish to the satisfaction of the department that the place of residence is elsewhere."]
  -- CA:11155@RTC11155.19939661
  | .payCountyCA11155 =>
    ["All local vehicle license fee surcharge revenues, less refunds, collected by the department pursuant to a contract with a county, after deduction of the administrative costs incurred by the department in carrying out this part, shall be paid to that county."]
  -- CA:11156@RTC11156.19939661
  | .countySitusCA11156 =>
    ["A person shall, for the purposes provided for in Section 11154, be presumed to be operating a vehicle on the public highways only in the county in which he or she resides, or, in the case of other than a natural person, only in the county in which the vehicle is principally garaged, and he or she shall be subject to a local vehicle license fee surcharge only in that county."]
  -- CA:11902@RTC11902.196817
  | .countyCA11902 =>
    ["“County” shall include a city and county."]
  -- CA:11911.1@RTC11911.1.1971102
  | .numberCA11911_1 =>
    ["Any ordinance which imposes the documentary transfer tax may require that each deed, instrument or writing by which lands, tenements, or other realty is sold, granted, assigned, transferred, or otherwise conveyed, shall have noted upon it the tax roll parcel number. The number will be used only for administrative and procedural purposes and will not be proof of title and in the event of any conflicts, the stated legal description noted upon the document shall govern. The validity of such a document shall not be affected by the fact that such parcel number is erroneous or omitted, and there shall be no liability attaching to any person for an error in such number or for omission of such number."]
  -- CA:11912@RTC11912.19671332
  | .paysCA11912 =>
    ["Any tax imposed pursuant to Section 11911 shall be paid by any person who makes, signs or issues any document or instrument subject to the tax, or for whose use or benefit the same is made, signed or issued."]
  -- CA:11913@RTC11913.19791160
  | .mobileCA11913 =>
    ["The transfer of any mobilehome installed on a foundation system, pursuant to Section 18551 of the Health and Safety Code, and subject to local property taxation shall be subject to this part."]
  -- CA:11922@RTC11922.19691108
  | .publicAcquisitionCA11922 =>
    ["Any deed, instrument or writing to which the United States or any agency or instrumentality thereof, any state or territory, or political subdivision thereof, is a party shall be exempt from any tax imposed pursuant to this part when the exempt agency is acquiring title."]
  -- CA:11928@RTC11928.19873011
  | .reconveyCA11928 =>
    ["Any tax imposed pursuant to this part shall not apply with respect to any deed, instrument, or other writing by which realty is conveyed by the State of California, any political subdivision thereof, or agency or instrumentality of either thereof, pursuant to an agreement whereby the purchaser agrees to immediately reconvey the realty to the exempt agency."]
  -- CA:11929@RTC11929.19873012
  | .financingCA11929 =>
    ["Any tax imposed pursuant to this part shall not apply with respect to any deed, instrument, or other writing by which the State of California, any political subdivision thereof, or agency or instrumentality of either thereof, conveys to a nonprofit corporation realty the acquisition, construction, or improvement of which was financed or refinanced by obligations issued by the nonprofit corporation on behalf of a governmental unit, within the meaning of Section 1.103-1 (b) of Title 26 of the Code of Federal Regulations."]
  -- CA:11930@RTC11930.199686248
  | .giftCA11930 =>
    ["Any tax imposed pursuant to this part shall not apply to any deed, instrument, or other writing which purports to grant, assign, transfer, convey, divide, allocate, or vest lands, tenements, or realty, or any interest therein, if by reason of such inter vivos gift or by reason of the death of any person, such lands, tenements, realty, or interests therein are transferred outright to, or in trust for the benefit of, any person or entity."]
  -- CA:11932@RTC11932.2014201
  | .recordFaceCA11932 =>
    ["If a county has imposed a tax pursuant to this part, every document subject to tax that is submitted for recordation shall show on the face of the document the amount of tax due and the incorporated or unincorporated location of the lands, tenements, or other realty described in the document."]
  -- CA:11933@RTC11933.2014202
  | .recordingCA11933 =>
    ["If a county has imposed a tax pursuant to this part, the recorder shall not record any deed, instrument, or writing subject to the tax imposed pursuant to this part, unless the tax is paid at the time of recording. A declaration of the amount of tax due, signed by the party determining the tax or his or her agent, shall appear on the face of the document in compliance with Section 11932, and the recorder may rely on that declaration if the recorder has no reason to believe that the full amount of the tax due has not been paid. The declaration shall include a statement that the consideration or value on which the tax due was computed either was, or was not, exclusive of the value of a lien or encumbrance remaining on the interest or property conveyed at the time of sale. Failure to collect the tax due shall not affect the constructive notice otherwise imparted by recording a deed, instrument, or writing."]
  -- CA:11934@RTC11934.196817
  | .refundCA11934 =>
    ["Claims for refunds of taxes imposed pursuant to this part shall be governed by the provisions of Chapter 5 (commencing with Section 5096) of Part 9 of Division 1 of this code."]
  -- US:5802
  | .registryUS5802 =>
    ["On first engaging in business and thereafter on or before the first day of July of each year, each importer, manufacturer, and dealer in firearms shall register with the Secretary in each internal revenue district in which such business is to be carried on, his name, including any trade name, and the address of each location in the district where he will conduct such business. An individual required to register under this section shall include a photograph and fingerprints of the individual with the initial application. Where there is a change during the taxable year in the location of, or the trade name used in, such business, the importer, manufacturer, or dealer shall file an application with the Secretary to amend his registration. Firearms operations of an importer, manufacturer, or dealer may not be commenced at the new location or under a new trade name prior to approval by the Secretary of the application."]
  -- US:5846
  | .consistentUS5846 =>
    ["All provisions of law relating to special taxes imposed by chapter 51 and to engraving, issuance, sale, accountability, cancellation, and distribution of stamps for tax payment shall, insofar as not inconsistent with the provisions of this chapter, be applicable with respect to the taxes imposed by sections 5801, 5811, and 5821."]
  -- US:5871
  | .maximaUS5871 =>
    ["Any person who violates or fails to comply with any provision of this chapter shall, upon conviction, be fined not more than $10,000, or be imprisoned not more than ten years, or both."]
  -- CA:36036@RTC36036.20232317
  | .continuingCA36036 =>
    ["The department shall issue a certificate of registration to each eligible applicant that has properly registered pursuant to Section 36035. A certificate of registration issued pursuant to this section shall be valid until canceled or revoked."]
  -- CA:36041@RTC36041.20232317
  | .fundNetCA36041 =>
    ["All amounts required to be paid pursuant to Section 36011 shall be paid to the department in the form of remittances payable to the department, and those revenues, net of refunds, and costs of administration, shall be deposited in the Gun Violence Prevention and School Safety Fund, established pursuant to Section 36005."]
  -- CA:36043@RTC36043.20232317
  | .invalidityCA36043 =>
    ["If any provision of this act or its application is held invalid, the department shall be authorized to issue guidance or adopt regulations necessary to address any such invalidity and to promote the purposes of this act, including, but not limited to, guidance or regulations to modify or provide additional exemptions from the tax imposed by this act. Such guidance or regulations are exempt from the Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) and shall seek to ensure minimal disruption to funding and operations of programs and initiatives supported by the Gun Violence Prevention and School Safety Fund."]
  -- CA:7203.2@RTC7203.2.19855918
  | .byReferenceCA7203_2 =>
    ["The sales and use tax ordinance of a county, city, city and county, or redevelopment agency adopted pursuant to this part, shall be deemed to adopt by reference the provisions of Sections 7202 to 7203, inclusive, as now in effect or as later amended, which are required to be included in the ordinance, regardless of whether or not the ordinance was adopted or amended, prior to or after the effective date of this section."]
  -- CA:7233@RTC7233.1996104248
  | .protectedHireCA7233 =>
    ["No city, county, or city and county, shall assess, levy, or collect an excise or license tax of any kind, character, or description whatever upon the transportation business conducted on or after the effective date of this chapter, by any for-hire motor carrier of property."]
  -- CA:7283@RTC7283.1993118728
  | .boardCollectionCA7283 =>
    ["A board of supervisors may, by ordinance or resolution, establish procedures for the collection of delinquent amounts of any tax levied pursuant to this chapter."]
  -- CA:7284.14@RTC7284.14.2018611
  | .remainderCA7284_14 =>
    ["If any provision of this chapter or its application to any person or circumstance is held invalid, the remainder of the chapter or the application of the provision to other persons or circumstances is not affected."]
  -- CA:7284.16@RTC7284.16.2018611
  | .endActCA7284_16 =>
    ["This chapter shall become inoperative on January 1, 2031, and shall be repealed as of that date."]
  -- CA:75.53@RTC75.53.198614205
  | .defaultLawCA75_53 =>
    ["If all delinquent amounts which are a lien on real property are not paid in full by the time fixed in the publication of the notice of impending default for failure to pay real property taxes next following the date of delinquency of the second installment of the supplemental taxes, the property shall be subject to the provisions of Section 3436."]
  -- CA:75.66@RTC75.66.1983110216.5
  | .notReimbursableCA75_66 =>
    ["It is the intent of the Legislature that no further appropriation shall be made, other than that provided by Section 75.65, and no reimbursement is required by this chapter pursuant to Section 6 of Article XIIIB of the California Constitution or Section 2231, because the county has authority pursuant to Section 75.60 to allocate additional revenues generated pursuant to this chapter to pay for administrative costs mandated by this chapter."]
  -- CA:75.72@RTC75.72.1985106118
  | .accessoryChargesCA75_72 =>
    ["Any penalties, costs, or other charges resulting from delinquency of supplemental taxes shall be distributed pursuant to Part 8 (commencing with Section 4651)."]
  -- CA:2502@RTC2502.199252310
  | .coinsCA2502 =>
    ["Taxes may be paid in legal tender or in money receivable in payment of taxes by the United States. The tax collector shall have the right to refuse the payment in coins of property taxes, penalties and interest, and any other charges associated with the payment of property taxes."]
  -- CA:2503.1@RTC2503.1.20041944
  | .eftCA2503_1 =>
    ["As used in this division, “electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, which is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape so as to order, instruct, or authorize a financial institution to credit or debit an account."]
  -- CA:2503@RTC2503.1939154
  | .specialFundsCA2503 =>
    ["A tax levied for a special purpose shall be paid in such funds as may be directed."]
  -- CA:2507@RTC2507.19451033
  | .bankDepositCA2507 =>
    ["The officer accepting negotiable paper may deposit it daily with a bank for collection and receive from the bank cashier’s checks in an amount equal to the total deposits. The cashier’s checks shall be deposited in the county treasury like cash received for the same purpose. The officer accepting negotiable paper may at his option deposit such negotiable paper daily in the county treasury instead of in a bank; and the county treasurer shall handle such negotiable paper like any other negotiable paper accepted by him."]
  -- CA:2508@RTC2508.200522180
  | .refundBankCA2508 =>
    ["If any negotiable paper is returned unpaid to the bank with which it was deposited pursuant to any requirement of this division, the bank shall return it to the officer who deposited it and, if its amount has been included in any cashier’s check given by the bank, the bank is entitled to a refund in the amount of the unpaid negotiable paper. Any negotiable paper redeemed by or charged back to the county treasurer by reason of nonpayment shall be returned to the officer who deposited it in exchange for currency or other negotiable paper or for the warrant of the county auditor drawn on the fund into which the original deposit was made."]
  -- CA:2511@RTC2511.1939154
  | .warrantOrderCA2511 =>
    ["By resolution of the board of supervisors passed by a four-fifths vote, any county warrant for a particular fiscal year may be received in payment of taxes for the same fiscal year levied by the county issuing the warrants if the amount of the warrant does not exceed the amount of taxes being paid. If registered, warrants shall be received only in the order of registration."]
  -- CA:2516@RTC2516.1979242
  | .notePenaltyCA2516 =>
    ["Upon the failure of a transferee to file a change in ownership statement required by Section 480, the assessor or the auditor shall immediately enter on the assessment records applicable to the real property, the fact that a penalty has been added to the assessment roll and specify the date and amount thereof."]
  -- CA:2602@RTC2602.1974166
  | .collectAllCA2602 =>
    ["The tax collector shall collect all property taxes."]
  -- CA:2603@RTC2603.198126121
  | .initialChargeCA2603 =>
    ["At the time the auditor delivers the local assessment roll to the tax collector, he shall charge the collector with the taxes extended thereon, together with the taxes extended on the board roll."]
  -- CA:2604@RTC2604.1939154
  | .subsequentChargeCA2604 =>
    ["When property the taxes on which are to be collected by the tax collector is placed on the roll after it has been delivered to the tax collector, the auditor shall immediately compute and enter the tax and other charges and make the necessary changes in his account with the tax collector."]
  -- CA:2610@RTC2610.1939154
  | .publicationCA2610 =>
    ["The notice shall be published once a week for two weeks in a newspaper, if there is one published in the county, or, if none, by posting it in three public places in each township."]
  -- CA:2610.6@RTC2610.6.19888308
  | .thirdPartyBillCA2610_6 =>
    ["When the tax collector sends a tax bill to any person respecting property which has been assessed to another and who has the power, pursuant to written or oral authorization, to pay the taxes on behalf of another, the tax collector shall send to the assessee an information copy of the tax bill, except, that the copy shall state plainly that the copy is not a bill and that the original bill has been sent to another person for payment."]
  -- CA:2611.1@RTC2611.1.20113523
  | .dischargeFilingCA2611_1 =>
    ["Any county department, officer, or employee charged by law with the collection of any county tax assessment, penalty or cost, license fees or money owing the county for any reason, that is due and payable, may file a verified application with the board of supervisors for a discharge from accountability for the collection of the tax assessment, penalty or cost, license fees or money owing the county for any reason in accordance with Sections 25257, 25258, 25259, and 25259.5 of the Government Code."]
  -- CA:2611.3@RTC2611.3.19571360
  | .orderAmountCA2611_3 =>
    ["The board of supervisors may make an order discharging the department, officer, or employee, from further accountability and direct the county auditor to adjust any charge against said department, officer, or employee, in a like amount."]
  -- CA:2612@RTC2612.19849886
  | .markDefaultCA2612 =>
    ["On the tax bill for tax-defaulted property shall appear in writing the fact that prior year taxes are in default. The tax bill may contain language such as “prior year taxes delinquent,” “prior year taxes in default,” “unpaid prior year taxes jeopardize property,” or any other language which would indicate the fact that the property is in jeopardy as a result of delinquent prior year taxes."]
  -- CA:2612.6@RTC2612.6.1957850
  | .substituteCA2612_6 =>
    ["The auditor shall enter the descriptions and the separate valuations on the roll in lieu of the original assessment, shall compute the taxes and penalties thereon and notify the tax collector thereof."]
  -- CA:2613@RTC2613.20073404
  | .placeCA2613 =>
    ["All taxes shall be paid at the tax collector’s office unless the board of supervisors, upon recommendation of the tax collector and on or before the day when payments may be made, orders that taxes be collected in any other or additional location, in addition to a location within the county."]
  -- CA:2614@RTC2614.1943409
  | .entryOnRollCA2614 =>
    ["The tax collector shall mark the fact and date of payment on the roll or delinquent roll, opposite the tax to which the payment relates."]
  -- CA:2614.5@RTC2614.5.1965835
  | .listsCA2614_5 =>
    ["The tax collector may, when approved by resolution of the board of supervisors of such county, adopt a procedure showing the fact and date of payment on machine-prepared lists."]
  -- CA:2615.5@RTC2615.5.197965
  | .ineligibilityNoticeCA2615_5 =>
    ["When the county sends a tax bill or copy thereof to any homeowner who received the homeowners’ exemption in the immediately preceding year, except where such person has transferred title in the property since the immediately preceding lien date, or to any person who has filed an exemption claim during the preceding assessment year, the tax bill or copy shall be accompanied by a notice concerning ineligibility for the homeowners’ exemption. The notice shall inform the taxpayer of the circumstances under which he becomes ineligible for the exemption, of the penalties which are applicable if he allows the exemption to continue when he is not eligible for the exemption, and of his duty to inform the assessor when he is no longer eligible for the exemption. Failure to receive the notice shall not excuse the taxpayer of the duty to inform the assessor of his ineligibility for the exemption."]
  -- CA:2624@RTC2624.1943409
  | .defaultDetailsCA2624 =>
    ["After the second half of taxes on real property is delinquent, the tax collector shall prepare a delinquent roll. In numerical or alphabetical order, the delinquent roll shall show all information on the secured roll relating to property the taxes on which are delinquent."]
  -- CA:2628@RTC2628.1976142
  | .auditorReportCA2628 =>
    ["Annually, on or before August 10th, the tax collector shall make a collections report on the secured roll and, if one is prepared, the delinquent roll, and make it or them available to the auditor for purposes of audit."]
  -- CA:2629@RTC2629.1943409
  | .oathCA2629 =>
    ["The auditor shall then administer an oath to the tax collector, to be written and subscribed on the delinquent roll, that all property on the delinquent roll on which taxes have been paid has been credited with the payment on the delinquent roll."]
  -- CA:2630@RTC2630.1945694
  | .creditAtFinalCA2630 =>
    ["The auditor shall foot the amount unpaid on the delinquent roll, credit the tax collector with the amount, and have a final settlement with him."]
  -- CA:2632@RTC2632.1939154
  | .personalExposureCA2632 =>
    ["If the tax collector refuses or neglects for five days to make payments or settlements as required in this division, he is liable for the full amount of taxes charged against him."]
  -- CA:2633@RTC2633.1939154
  | .officeSuitCA2633 =>
    ["The district attorney shall bring suit against the tax collector and his sureties for this amount. The controller or the board of supervisors may require the district attorney to bring this suit if he neglects his duty. After the suit is commenced, no credit shall be made to the collector for taxes outstanding."]
  -- CA:2634@RTC2634.19741101
  | .initialEvidenceCA2634 =>
    ["The roll or delinquent roll or a copy certified by the tax collector, showing unpaid taxes against any property, is prima facie evidence of the assessment, the property assessed, the delinquency, the amount of taxes due and unpaid, and that there has been compliance with all forms of law relating to assessment and levy of the taxes."]
  -- CA:2707@RTC2707.1945976
  | .delinquentRollCA2707 =>
    ["After the second half of taxes on the secured roll is delinquent, the tax collector shall prepare a delinquent roll. In numerical or alphabetical order, the delinquent roll shall show all information on the secured roll relating to property the taxes on which are delinquent."]
  -- CA:2780@RTC2780.198612011
  | .retentionBurdenCA2780 =>
    ["The Legislature finds and declares that the retention by counties of replicated property tax payments and the failure to return any replicated payment to the tendering party for a period of time greater than two months works a hardship on taxpayers and businesses engaged in processing real estate transfers."]
  -- CA:2780.5@RTC2780.5.19884211
  | .identityCA2780_5 =>
    ["For purposes of this chapter, “replicated payment” means a payment, submitted by or on behalf of a taxpayer, which is indicated for application to a specific tax or tax installment which has already been paid, whether or not the prior payment and the replicated payment are in the same amount."]
  -- CA:2783@RTC2783.198612011
  | .wrongStubCA2783 =>
    ["The provisions of this chapter shall not be construed as prohibiting a tax collector’s exercise of reasonable judgment in applying a payment for which the wrong payment stub has been returned by the payor or in any case in which no indication of intended application has been made."]
  -- CA:2812@RTC2812.19681293
  | .remainderCA2812 =>
    ["The amount due on the remainder of the assessment shall be the difference between the amount due on the whole assessment and the amount paid to satisfy and remove the lien."]
  -- CA:2824@RTC2824.19681293
  | .auditPartCA2824 =>
    ["The assessor shall transmit the application to the auditor, who shall enter the descriptions and the valuations of the parcels on the roll, and shall compute the amount due thereon."]
  -- CA:2851@RTC2851.1976142
  | .eliminateCA2851 =>
    ["It is hereby declared to be the purpose of this chapter to provide an alternative procedure for the collection of property taxes on the secured roll after the second installment of such taxes is delinquent. It is further declared to be the object of this alternative procedure to eliminate the preparation of a delinquent roll by the county tax collector in those counties in which the tax collector has prepared an abstract list of the unpaid items from all delinquent rolls of the county."]
  -- CA:2853@RTC2853.198531618
  | .bookCA2853 =>
    ["When this alternative method of collection of taxes on the secured roll is adopted all entries formerly required by law to be made on the delinquent roll shall thereafter be made on the secured roll except that after the date of the declaration of default for delinquent taxes the entries shall be made on the abstract list."]
  -- CA:2856@RTC2856.1976142
  | .makeAvailableCA2856 =>
    ["Annually, on or before August 10th, the tax collector shall make a collections report on the secured roll and, if one is prepared, the delinquent roll, and make it or them available to the auditor for purposes of audit."]
end TaxLaw.SingleDecisionsRecordedLevyFrom2263_2Law
