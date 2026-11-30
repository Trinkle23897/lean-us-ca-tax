import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsLaw
open Lean

inductive Code where
  | carrierCA1016
  | contentCA1021
  | transitPenaltyCA1022
  | crossingCA1136
  | outsideDocumentationCA1138
  | faaCA1150
  | federalLimitCA1156
  | missingHeirCA982_1
  | litigatedCA983
  | tollRoadCA984
  | artistCA986
  | localOutsideCA987
  | noPawnbrokerCA989
  | migratoryCA990
  | preserveSettlementCA401_12
  | boardDataCA401_5
  | cultivationCA402
  | mustRecordCA402_2
  | healthLimitsCA402_3
  | landPatentCA403
  | locationCA404
  | periodicCA405_5
  | statisticsCA407
  | coverageCA601
  | splitCA607
  | entryCA607_5
  | sameAssesseeCA608
  | improvementLiabilityCA609
  | absentOwnerCA611
  | representativeCA612
  | entryDefaultCA614
  | indexToCollectorCA615
  | giveAuditorCA617
  | alternativeLayoutCA618
  | leaseCA623
  | officialInspectionCA646
  | unsecuredDescriptionCA648
  | copiesCA649
  | limitedAppraiserCA673
  | limitedAnalystCA677
  | interimAnalystCA678
  | canPrepareCA679
  | optInCA680
  | agEasementCA422_5
  | mustUse435CA423_9
  | mayModifyCA424
  | mayIncludeMineralsCA427
  | noResidenceCA428
  | bearingCropsCA429
  | bestAgUseCA430
  | priorSubmissionCA430_5
  | designationCA433
  | provisionalGradingCA434
  | advisoryCA434_2
  | exemptTreesCA436
  | qualifiesCA439_1
  | restrictionCA439
  | historicRecordCA439_4
  | exteriorCA5304
  | guideValueCA5363
  | reviewCommercialCA5364
  | ownerStatementCA5365
  | airportOwnerCA5366
  | movementsCA5368
  | equalSchoolCA5454
  | educationCA5455
  | uniformHorseCA5701
  | personCA5704
  | yearDaysCA5706
  | priorYearCA5707
  | maleCA5710
  | broodCA5711
  | noFoalCA5712
  | stakesWinnerCA5713
  | stakesProducerCA5714
  | stakesYoungCA5715
  | youngYearCA5716
  | currentFoalCA5716_5
  | threeDaysCA5719
  | immediateCA5764
  | periodCA5766
  | filingPenaltyCA5767
  | businessBooksCA5768
  | transferTaxCA5783
  | homeBasisCA5804
  | generalRulesCA5810
  | resaleCA5815
  | newTitlesCA5841
  | exchangeCA5842
  | appraiserCA5907
  | historicReportCA5910
  | contextCA101
  | machineCA109_5
  | platCA116
  | sittingCA119
  | revenueDistrictCA122
  | currentRollCA125
  | rollEntriesCA136
  | regulationSalesCA158
  | toAgencyCA175
  | reportChangeCA90
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .carrierCA1016 => "1016"
  | .contentCA1021 => "1021"
  | .transitPenaltyCA1022 => "1022"
  | .crossingCA1136 => "1136"
  | .outsideDocumentationCA1138 => "1138"
  | .faaCA1150 => "1150"
  | .federalLimitCA1156 => "1156"
  | .missingHeirCA982_1 => "982.1"
  | .litigatedCA983 => "983"
  | .tollRoadCA984 => "984"
  | .artistCA986 => "986"
  | .localOutsideCA987 => "987"
  | .noPawnbrokerCA989 => "989"
  | .migratoryCA990 => "990"
  | .preserveSettlementCA401_12 => "401.12"
  | .boardDataCA401_5 => "401.5"
  | .cultivationCA402 => "402"
  | .mustRecordCA402_2 => "402.2"
  | .healthLimitsCA402_3 => "402.3"
  | .landPatentCA403 => "403"
  | .locationCA404 => "404"
  | .periodicCA405_5 => "405.5"
  | .statisticsCA407 => "407"
  | .coverageCA601 => "601"
  | .splitCA607 => "607"
  | .entryCA607_5 => "607.5"
  | .sameAssesseeCA608 => "608"
  | .improvementLiabilityCA609 => "609"
  | .absentOwnerCA611 => "611"
  | .representativeCA612 => "612"
  | .entryDefaultCA614 => "614"
  | .indexToCollectorCA615 => "615"
  | .giveAuditorCA617 => "617"
  | .alternativeLayoutCA618 => "618"
  | .leaseCA623 => "623"
  | .officialInspectionCA646 => "646"
  | .unsecuredDescriptionCA648 => "648"
  | .copiesCA649 => "649"
  | .limitedAppraiserCA673 => "673"
  | .limitedAnalystCA677 => "677"
  | .interimAnalystCA678 => "678"
  | .canPrepareCA679 => "679"
  | .optInCA680 => "680"
  | .agEasementCA422_5 => "422.5"
  | .mustUse435CA423_9 => "423.9"
  | .mayModifyCA424 => "424"
  | .mayIncludeMineralsCA427 => "427"
  | .noResidenceCA428 => "428"
  | .bearingCropsCA429 => "429"
  | .bestAgUseCA430 => "430"
  | .priorSubmissionCA430_5 => "430.5"
  | .designationCA433 => "433"
  | .provisionalGradingCA434 => "434"
  | .advisoryCA434_2 => "434.2"
  | .exemptTreesCA436 => "436"
  | .qualifiesCA439_1 => "439.1"
  | .restrictionCA439 => "439"
  | .historicRecordCA439_4 => "439.4"
  | .exteriorCA5304 => "5304"
  | .guideValueCA5363 => "5363"
  | .reviewCommercialCA5364 => "5364"
  | .ownerStatementCA5365 => "5365"
  | .airportOwnerCA5366 => "5366"
  | .movementsCA5368 => "5368"
  | .equalSchoolCA5454 => "5454"
  | .educationCA5455 => "5455"
  | .uniformHorseCA5701 => "5701"
  | .personCA5704 => "5704"
  | .yearDaysCA5706 => "5706"
  | .priorYearCA5707 => "5707"
  | .maleCA5710 => "5710"
  | .broodCA5711 => "5711"
  | .noFoalCA5712 => "5712"
  | .stakesWinnerCA5713 => "5713"
  | .stakesProducerCA5714 => "5714"
  | .stakesYoungCA5715 => "5715"
  | .youngYearCA5716 => "5716"
  | .currentFoalCA5716_5 => "5716.5"
  | .threeDaysCA5719 => "5719"
  | .immediateCA5764 => "5764"
  | .periodCA5766 => "5766"
  | .filingPenaltyCA5767 => "5767"
  | .businessBooksCA5768 => "5768"
  | .transferTaxCA5783 => "5783"
  | .homeBasisCA5804 => "5804"
  | .generalRulesCA5810 => "5810"
  | .resaleCA5815 => "5815"
  | .newTitlesCA5841 => "5841"
  | .exchangeCA5842 => "5842"
  | .appraiserCA5907 => "5907"
  | .historicReportCA5910 => "5910"
  | .contextCA101 => "101"
  | .machineCA109_5 => "109.5"
  | .platCA116 => "116"
  | .sittingCA119 => "119"
  | .revenueDistrictCA122 => "122"
  | .currentRollCA125 => "125"
  | .rollEntriesCA136 => "136"
  | .regulationSalesCA158 => "158"
  | .toAgencyCA175 => "175"
  | .reportChangeCA90 => "90"

def Code.words : Code → List String
  -- CA:1016@RTC1016.1939154
  | .carrierCA1016 =>
    ["As used in this article, “intrastate water carrier” means a person engaged in the intrastate transportation of goods by water."]
  -- CA:1021@RTC1021.1939154
  | .contentCA1021 =>
    ["The copy of the bill of lading or manifest shall show the description, value, consignor and consignee of the goods."]
  -- CA:1022@RTC1022.1939154
  | .transitPenaltyCA1022 =>
    ["Every person who violates any provision of this article is guilty of a misdemeanor."]
  -- CA:1136@RTC1136.1939154
  | .crossingCA1136 =>
    ["A ferry is a place where passengers and freight are regularly transported by water between two fixed termini under authority of law so to do."]
  -- CA:1138@RTC1138.1939154
  | .outsideDocumentationCA1138 =>
    ["Vessels documented outside of this State and plying in whole or in part in its waters, the owners of which reside in this State, shall be assessed in this State."]
  -- CA:1150@RTC1150.201135115
  | .faaCA1150 =>
    ["As used in this article, “certificated aircraft” means aircraft operated by an air carrier or foreign air carrier engaged in air transportation, as defined in Section 40102(a)(2), (5), (6), and (21) of Title 49 of the United States Code, while there is in force a certificate or permit issued by the Federal Aviation Administration, or its successor, authorizing such air carrier to engage in such transportation."]
  -- CA:1156@RTC1156.19681306
  | .federalLimitCA1156 =>
    ["Nothing in this article shall be construed to enlarge the right of any taxing agency to tax certificated aircraft in a manner not permitted by the laws or Constitution of the United States."]
  -- CA:982.1@RTC982.1.1951122
  | .missingHeirCA982_1 =>
    ["If real property of a deceased person is distributed to the State because there are no known heirs or because the estate or any portion thereof is to be distributed to heirs, devisees, or legatees whose whereabouts are unknown, such real property shall be assessed to the estate of the decedent and to the State of California. Such assessment shall involve no liability on the part of the State to pay taxes except as provided by Sections 4986.5 and 4986.6."]
  -- CA:983@RTC983.1939154
  | .litigatedCA983 =>
    ["Property in litigation in possession of a county treasurer, court, county clerk, or receiver shall be assessed to the officer in possession, and the taxes shall be paid under the direction of the court."]
  -- CA:984@RTC984.1939154
  | .tollRoadCA984 =>
    ["Water ditches constructed for mining, manufacturing, or irrigation purposes and toll roads shall be assessed like real estate, at a rate per mile for that portion of the property lying within the county."]
  -- CA:986@RTC986.1974311
  | .artistCA986 =>
    ["The full value of a work of art, still owned by the artist who created it and which has never been sold nor exhibited for profit, is the full value of the materials which constitute the work of art."]
  -- CA:987@RTC987.1977246
  | .localOutsideCA987 =>
    ["The assessment of lands owned by a local government that are located outside its boundaries shall be as specified in Section ll of Article XIII of the Constitution. The State Board of Equalization shall compute for each assessment year, on or before the lien date of that assessment year, the ratio to be applied to land assessed as of the 1966 lien date and the ratio to be applied to land assessed as of the 1967 lien date in the manner specified in subdivision (b) of Section 11 of Article XIII of the Constitution."]
  -- CA:989@RTC989.1968420
  | .noPawnbrokerCA989 =>
    ["Unredeemed pledged goods in the possession of a pawnbroker, but not owned by him to hold and dispose of as his property, shall not be assessed to him."]
  -- CA:990@RTC990.1968542
  | .migratoryCA990 =>
    ["Where migratory livestock are ranged in two or more counties during the year, the assessors of the counties interested may meet and prorate the number of stock to be assessed in each county, taking into consideration the time such stock ranged in each county."]
  -- CA:401.12@RTC401.12.1996764
  | .preserveSettlementCA401_12 =>
    ["Sections 401.10 and 401.11 do not abrogate, rescind, preclude, or otherwise affect any separate settlement agreement entered into prior to the effective date of those sections between a county and an intercounty pipeline right-of-way taxpayer concerning the subject matter of Sections 401.10 and 401.11. In the event of a conflict between any settlement agreement and the provisions of Sections 401.10 and 401.11, the settlement agreement shall control."]
  -- CA:401.5@RTC401.5.1996108718
  | .boardDataCA401_5 =>
    ["The board shall issue to assessors data relating to costs of property, or, with respect to commercial and industrial property, shall, after a public hearing, review and approve commercially available data, and shall issue to assessors other information as in the judgment of the board will promote uniformity in appraisal practices and in assessed values throughout the state. An assessor shall adapt data received pursuant to this section to local conditions and may consider that data together with other factors as required by law in the assessment of property for tax purposes."]
  -- CA:402@RTC402.1939154
  | .cultivationCA402 =>
    ["Cultivated and uncultivated land of the same quality and similarly situated shall be assessed at the same value."]
  -- CA:402.2@RTC402.2.20163001
  | .mustRecordCA402_2 =>
    ["Contracts with government agencies restricting the use of property for owner-occupied housing available at affordable cost shall be recorded. Nothing in this section shall be construed to prevent the assessor from considering a contract that restricts the use of the property to owner-occupied housing available at affordable housing cost, including under any locally adopted inclusionary housing program, for purposes of applying Section 402.1 or subdivision (a) of Section 110."]
  -- CA:402.3@RTC402.3.2022258122
  | .healthLimitsCA402_3 =>
    ["An assessor shall consider any restrictive covenant, easement, restriction, or servitude adopted pursuant to Section 25202.5, 25222.1, or 79055 of the Health and Safety Code or any restriction, easement, covenant, or servitude imposed pursuant to Section 25230 of the Health and Safety Code as an enforceable restriction, easement, covenant, or servitude subject to Section 402.1 and shall appropriately reassess any land, the use of which has been so restricted, at the lien date following the adoption or imposition of the covenant, easement, servitude, or restriction."]
  -- CA:403@RTC403.1939154
  | .landPatentCA403 =>
    ["Land sold by the State for which no patent has been issued shall be assessed like other land, but the owner is entitled to a deduction from the assessed valuation of the amount due the State as principal on the purchase price."]
  -- CA:404@RTC404.1939154
  | .locationCA404 =>
    ["All taxable property, except State assessed property, shall be assessed by the assessing agency of the taxing agency where the property is situated."]
  -- CA:405.5@RTC405.5.198010815
  | .periodicCA405_5 =>
    ["The assessor shall periodically appraise all property not subject to the provisions of Article XIIIA of the Constitution to substantiate the judgment of its full cash value or, when provided for by law, its restricted value for uniform assessment purposes."]
  -- CA:407@RTC407.198660811
  | .statisticsCA407 =>
    ["Annually, on the second Monday in July, the assessor shall transmit a statistical statement to the board, supplying any statistical information which the board may require, and shall supply from time to time any other information required by the board."]
  -- CA:601@RTC601.1939154
  | .coverageCA601 =>
    ["The assessor shall prepare an assessment roll, as directed by the board, in which shall be listed all property within the county which it is the assessor’s duty to assess."]
  -- CA:607@RTC607.1939154
  | .splitCA607 =>
    ["Land and improvements thereon shall be separately assessed."]
  -- CA:607.5@RTC607.5.19551081
  | .entryCA607_5 =>
    ["In the event that a separate assessment of rights and privileges appertaining to mines or minerals and land is made, the descriptive words “mining rights” or “mineral rights” on the assessment roll shall include the right to enter in or upon the land for the exploration, development and production of minerals, including oil, gas, and other hydrocarbons."]
  -- CA:608@RTC608.1947782
  | .sameAssesseeCA608 =>
    ["Improvements shall be assessed by the assessor by showing their value opposite the description of the parcel of land on which they are located, if they are assessed to the same assessee."]
  -- CA:609@RTC609.1939154
  | .improvementLiabilityCA609 =>
    ["Taxable improvements on land exempt from taxation shall be shown like other real estate on the roll. Value shall not be assessed against the exempt land and the land does not become responsible for the assessment made against the taxable improvements."]
  -- CA:611@RTC611.1941169
  | .absentOwnerCA611 =>
    ["If the name of an absent owner is known to the assessor, or in the case of real property, if it appears of record in the office of the county recorder, the property shall be assessed to such owner; otherwise, the property shall be assessed to unknown owners."]
  -- CA:612@RTC612.1979730
  | .representativeCA612 =>
    ["When a person is assessed as agent, trustee, bailee, guardian, conservator, executor, or administrator, his representative designation shall be added to his name, and the assessment entered separately from his individual assessment."]
  -- CA:614@RTC614.198531610
  | .entryDefaultCA614 =>
    ["After each assessment of tax-defaulted property the assessor shall enter on the roll the fact that it is tax defaulted and the date of the declaration of default."]
  -- CA:615@RTC615.1967609
  | .indexToCollectorCA615 =>
    ["The assessor shall prepare an index to the local roll, in the form prescribed by the board, showing the name of the assessee, each place therein where his assessment appears, and any other information required by the board. This index shall be delivered to the tax collector on or before the delivery of the extended roll."]
  -- CA:617@RTC617.1966147
  | .giveAuditorCA617 =>
    ["As soon as the assessor completes the local roll, he shall deliver it to the auditor."]
  -- CA:618@RTC618.19611926
  | .alternativeLayoutCA618 =>
    ["Notwithstanding any other provisions of state law, when the assessment roll is a machine-prepared roll the contents of the roll and the arrangement of property on the roll may be prescribed by the board."]
  -- CA:623@RTC623.19955276
  | .leaseCA623 =>
    ["The assessor may place a single assessment on the roll for all leased personal property in the county that is assessed with respect to the same taxpayer. Any property assessed pursuant to this section shall, in the absence of evidence establishing otherwise, be deemed to be located at the taxpayer’s primary place of business within the county."]
  -- CA:646@RTC646.1939154
  | .officialInspectionCA646 =>
    ["The records of the assessor are at all times, during office hours, open to the inspection of any person charged with the duty of assessing property in the county for any taxing agency."]
  -- CA:648@RTC648.1996882
  | .unsecuredDescriptionCA648 =>
    ["If any city or lighting, water, or irrigation district makes a written request for a description of all property within its limits that is on the unsecured roll, its assessed value, the location of property as reported on a property statement filed pursuant to Section 441, and the name and address, by street and number, of each owner, the assessor shall comply with the request on the first Monday in each month. For purposes of this section, any property assessed pursuant to Section 623 is deemed to be located at the taxpayer’s primary place of business within the county."]
  -- CA:649@RTC649.19391008
  | .copiesCA649 =>
    ["The assessor may charge other taxing agencies the actual cost for each copy of the secured roll or description from the unsecured roll furnished them."]
  -- CA:673@RTC673.199794012
  | .limitedAppraiserCA673 =>
    ["The State Board of Equalization may issue a temporary certificate to a person who is newly employed by the state, any county, city and county, or appraisal commission in order to afford the person the opportunity to apply for and take an examination the successful passage of which would qualify the person for an appraiser’s certificate. A temporary certificate shall not be issued to exceed one year’s duration and shall be issued only to a person who has demonstrated eligibility to take a civil service examination pursuant to subdivision (c) of Section 670, or who is found by the board to possess qualifications by reason of education and experience so that he or she may be reasonably expected to be competent to perform the work of an appraiser, or who has been duly elected or appointed to the office of assessor. A temporary certificate shall not be renewed."]
  -- CA:677@RTC677.20154463
  | .limitedAnalystCA677 =>
    ["The board may issue a temporary certificate to an assessor who is newly elected or appointed or to any person newly employed by the office of the county assessor in order to afford the person the opportunity to apply for and take an examination, the successful passage of which would qualify the person for a certificate pursuant to this article. The board shall not issue a temporary certificate for a duration that exceeds one year, unless the person has been duly elected or appointed to the office of assessor. The board shall not renew a temporary certificate."]
  -- CA:678@RTC678.20154463
  | .interimAnalystCA678 =>
    ["The board may issue an interim certificate to a current assessor or to any person who is currently employed by the office of the county assessor, and who is making change in ownership or exemption decisions in order to afford that person the opportunity to apply for and take an examination, the successful passage of which would qualify the person for a certificate pursuant to this article. The board shall not issue an interim certificate for a duration that exceeds four years, unless the person has been duly elected or appointed to the office of assessor. The board shall not renew an interim certificate."]
  -- CA:679@RTC679.20154463
  | .canPrepareCA679 =>
    ["This article shall not be construed to impede an assessor from managing his or her staff resources efficiently, and in a manner that allows noncertificated staff to prepare and work with exemption applications and change in ownership documents, provided that the noncertificated staff are not responsible for making exemption or change in ownership decisions."]
  -- CA:680@RTC680.20154463
  | .optInCA680 =>
    ["This article shall only apply in counties or cities and counties that have passed a resolution upon the recommendation of the assessor to require certification as provided by this article."]
  -- CA:422.5@RTC422.5.19959313
  | .agEasementCA422_5 =>
    ["For the purposes of this article, open-space land is “enforceably restricted” within the meaning of Section 8 of Article XIII of the California Constitution if it is subject to an agricultural conservation easement."]
  -- CA:423.9@RTC423.9.1982148935
  | .mustUse435CA423_9 =>
    ["Land which is zoned as timberland production pursuant to Chapter 6.7 (commencing with Section 51100) of Part 1 of Division 1 of Title 5 of the Government Code and which is not under an open-space contract pursuant to Section 51240 of the Government Code shall be valued pursuant to Section 435."]
  -- CA:424@RTC424.19671711
  | .mayModifyCA424 =>
    ["Parties to existing agreements and scenic easement deeds may modify such agreements and deeds to the requirements of Section 422."]
  -- CA:427@RTC427.1969862
  | .mayIncludeMineralsCA427 =>
    ["Nothing in this article shall prevent the board or the assessor, in valuing open-space land for assessment purposes from taking into consideration the existence of any mines, minerals and quarries in or upon the land being valued, including, but not limited to oil, gas, and other hydrocarbon substances."]
  -- CA:428@RTC428.198518611.2
  | .noResidenceCA428 =>
    ["The provisions of this article shall not apply to any residence, including any agricultural laborer housing facility as provided for in Sections 51220, 51231, 51238, and 51282.3 of the Government Code, on the land being valued or to an area of reasonable size used as a site for such a residence."]
  -- CA:429@RTC429.1974311
  | .bearingCropsCA429 =>
    ["Notwithstanding the provisions of Section 105(b) of this code, in valuing land enforceably restricted pursuant to this article, fruit-bearing or nut-bearing trees and vines on the land and not exempt from taxation shall be valued as land. Any income shall include that which can be expected to be derived from such trees and vines and no other value shall be given such trees and vines for the purpose of assessment."]
  -- CA:430@RTC430.1976176
  | .bestAgUseCA430 =>
    ["There shall be a rebuttable presumption that the present use of open-space land which is enforceably restricted and devoted to agricultural use is its highest and best agricultural use."]
  -- CA:430.5@RTC430.5.199794111
  | .priorSubmissionCA430_5 =>
    ["No land shall be valued pursuant to this article unless an enforceable restriction meeting the requirements of Section 422 is signed, accepted, and recorded on or before the lien date for the fiscal year to which the valuation would apply. To provide counties and cities with time to meet the requirement of this section, the land that is to be subject to a contract shall have been included in a proposal to establish an agricultural preserve submitted to the planning commission or planning department, or the matter of accepting an open-space easement or scenic restriction shall have been referred to that commission or department on or before October 15 preceding the lien date to which the contract, easement or restriction is to apply."]
  -- CA:433@RTC433.1982148936
  | .designationCA433 =>
    ["When land is zoned as timberland production a notation of such zoning shall be made on the assessment rolls by the words “Timberland Production Zone” or the initials “T.P.Z.”"]
  -- CA:434@RTC434.199897227
  | .provisionalGradingCA434 =>
    ["On or before September 1, 1976, the board, after consultation with the Timber Advisory Committee, shall prepare instructions setting forth temporary criteria and procedures for grading timberland on the basis of its site quality and operability. Five general site quality classes shall be established. These classes shall be the same as those adopted by the State Board of Forestry and Fire Protection pursuant to subdivision (d) of Section 4528 of, and Section 4551 of, the Public Resources Code. Within each of the five site quality classes, appropriate classes of operability shall be established, based on factors, such as accessibility, topography, and legislative or administrative restraints. On or before December 31, 1979, these classes shall be designated as operative or inoperative. Commencing with January 1, 1980, the board shall determine appropriate designations of operability. On or before March 1, 1977, each assessor shall grade all timberland within the county on the basis of these instructions. The assessor’s grading is subject to the appeals procedure established by law for other assessments, as provided in Chapter 4 (commencing with Section 721) of Part 2 and Chapter 1 (commencing with Section 1601) of Part 3."]
  -- CA:434.2@RTC434.2.1976176
  | .advisoryCA434_2 =>
    ["Within 30 days of the effective date of this section, the board shall appoint the timber advisory committee as defined in subdivision (c) of Section 431."]
  -- CA:436@RTC436.1982148938
  | .exemptTreesCA436 =>
    ["On the lien date for the 1977–78 fiscal year and thereafter, all timber on both privately and publicly owned lands shall be exempt from property taxation, including possessory interest taxation, and shall not be assessed for taxation purposes. Nothing herein shall preclude the assessment of trees standing on land not zoned as timberland production under this article for purposes of property taxation based on their aesthetic or amenity value."]
  -- CA:439.1@RTC439.1.19938312
  | .qualifiesCA439_1 =>
    ["For purposes of this article “restricted historical property” means qualified historical property, as defined in Section 50280.1 of the Government Code, that is subject to a historical property contract executed pursuant to Article 12 (commencing with Section 50280) of Chapter 1 of Part 1 of Division 1 of Title 5 of the Government Code. For purposes of this section, “qualified historical property” includes qualified historical improvements and any land on which the qualified historical improvements are situated, as specified in the historical property contract. If the historical property contract does not specify the land that is to be included, “qualified historical property” includes only that area of reasonable size that is used as a site for the historical improvements."]
  -- CA:439@RTC439.19771040
  | .restrictionCA439 =>
    ["For the purposes of this article and within the meaning of Section 8 of Article XIII of the Constitution, property is “enforceably restricted” if it is subject to an historical property contract executed pursuant to Article 12 (commencing with Section 50280) of Chapter 1 of Part 1 of Division 1 of Title 5 of the Government Code."]
  -- CA:439.4@RTC439.4.19771040
  | .historicRecordCA439_4 =>
    ["No property shall be valued pursuant to this article unless an enforceable restriction meeting the requirements of Section 439 is signed, accepted and recorded on or before the lien date for the fiscal year in which the valuation would apply."]
  -- CA:5304@RTC5304.19611703
  | .exteriorCA5304 =>
    ["“In this State” means within the exterior limits of the State of California, and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:5363@RTC5363.19611703
  | .guideValueCA5363 =>
    ["In assessing aircraft, the county assessor shall determine the market value of the aircraft in accordance with standards and guides to the market value of aircraft prescribed by the board. In determining the market value of aircraft the assessor shall not take into account the existence of any custom or common method, if any, in arriving at the market value of any class or classes of aircraft."]
  -- CA:5364@RTC5364.1996108724
  | .reviewCommercialCA5364 =>
    ["The board shall establish standards and fix guides or, after a public hearing, shall review and approve commercially available guides, to be used by the county assessor in the assessment of aircraft at market value."]
  -- CA:5365@RTC5365.20042008
  | .ownerStatementCA5365 =>
    ["Upon request of the assessor of the county in which an aircraft is habitually based, the owner shall file with the assessor a statement setting forth information about the aircraft that is necessary to ascertain the full value of the aircraft, including, but not limited to, the serial number, the make, model, year of manufacture of the aircraft, and engine and maintenance information, including the total hours logged on the aircraft following the last major overhaul of the engine of the aircraft."]
  -- CA:5366@RTC5366.202242722
  | .airportOwnerCA5366 =>
    ["Owners, as well as operators, of private and public airports shall, within 15 days following the lien date of each year, provide the assessor of the county in which the airport is situated with a statement containing a list of names and addresses of the owners, and the make, model, and aircraft registration number, of all aircraft which were using the airport as a base. The assessors of each county shall, not later than the deadline to submit the required statistical statement pursuant to Section 407, provide the California Department of Transportation, Division of Aeronautics with a statement containing a list of names, addresses of owners, make, model, aircraft registration number, and assessed value of all aircraft which were using airports in the county as a base."]
  -- CA:5368@RTC5368.20071805
  | .movementsCA5368 =>
    ["Owners, as well as operators, of private and public airports shall provide, upon the request of the assessor of the county in which the airport is situated, a statement containing the make, model, aircraft registration number, and arrival and departure information of all aircraft utilizing the airport facilities."]
  -- CA:5454@RTC5454.19611703
  | .equalSchoolCA5454 =>
    ["If the aircraft are habitually based in an elementary school district and a high school district, the proceeds allotted to school districts shall be divided equally between the elementary school district and the high school district."]
  -- CA:5455@RTC5455.19611703
  | .educationCA5455 =>
    ["It is the purpose of this chapter to divide the proceeds allotted to school districts equally between districts supporting elementary schools and districts supporting high schools, excluding all other educational districts."]
  -- CA:5701@RTC5701.198512503
  | .uniformHorseCA5701 =>
    ["The Legislature finds that subjecting racehorses to the general property tax has resulted in a serious lack of uniformity as between one county and another respecting the method used in arriving at an assessed value; that this has resulted in serious inequities between the owners of racehorses depending in part on the county wherein they are assessed; that a continuation of current assessment practices will result in a substantial decrease in the breeding, boarding, and training of racehorses for racing competition in California and that current assessment practices have caused racehorse owners to remove their horses from California to other major breeding states with the result that over a period of time if these assessment practices are continued, both the breeding and racing of racehorses in California will suffer in that the quality and quantity of racehorses will be reduced and impaired; that a severe loss of employment and taxes to breeding and racing will result, attendance at race meetings will decrease, and betting will be reduced with consequent substantial loss of revenue to California. It is the intent of the Legislature, in enacting this part, to establish a more equitable method of taxing racehorses and thereby provide incentives to owners of these horses to maintain their horses within the state by providing for a uniform system of in-lieu taxation for the racehorses subject to the provisions of this part. The Legislature further finds that, because Arabian horses begin racing and breeding at least one year later than other breeds, Arabian horses should be treated equitably by allowing that breed four years before they are required to begin racing or be engaged in breeding activities."]
  -- CA:5704@RTC5704.19711759
  | .personCA5704 =>
    ["“Owner” means the owner of a racehorse or his agent. Any other person claiming, possessing or controlling a racehorse shall provide the name and address of the owner thereof or his agent upon the request of the assessor."]
  -- CA:5706@RTC5706.1972665
  | .yearDaysCA5706 =>
    ["“Current calendar year” means the yearly period from the first day of January to the last day of December, inclusive for which the tax is imposed."]
  -- CA:5707@RTC5707.1972665
  | .priorYearCA5707 =>
    ["“Previous calendar year” means the calendar year immediately preceding the calendar year for which the annual tax is imposed."]
  -- CA:5710@RTC5710.1972665
  | .maleCA5710 =>
    ["“Stallion” means any racehorse which, during the two previous calendar years, has serviced three or more different broodmares for the purpose of producing a racehorse."]
  -- CA:5711@RTC5711.1972665
  | .broodCA5711 =>
    ["“Producing broodmare” means a racehorse mare which, during the previous calendar year, has produced a live foal."]
  -- CA:5712@RTC5712.1972665
  | .noFoalCA5712 =>
    ["“Nonproducing broodmare” means a racehorse mare which has not produced a live foal during the previous calendar year."]
  -- CA:5713@RTC5713.1972665
  | .stakesWinnerCA5713 =>
    ["“Stakes-winning broodmare” means a broodmare which has won at any time during her life a race with a purse to which owners of participating horses have contributed nomination, entry, or starting fees or a recognized stakes race in which all entrants raced by invitation."]
  -- CA:5714@RTC5714.1972665
  | .stakesProducerCA5714 =>
    ["“Stakes-producing broodmare” means a broodmare which has produced at any time during her life a racehorse which has won a race with a purse to which owners of participating horses have contributed nomination, entry, or starting fees or a recognized stakes race in which all entrants raced by invitation."]
  -- CA:5715@RTC5715.1972665
  | .stakesYoungCA5715 =>
    ["“Stakes yearling”, “stakes two-year-old”, or “stakes three-year-old” means a racehorse of the designated age which was foaled by a stakes-winning or stakes-producing broodmare."]
  -- CA:5716@RTC5716.1972665
  | .youngYearCA5716 =>
    ["“Yearling” means a racehorse which was foaled during the previous calendar year."]
  -- CA:5716.5@RTC5716.5.1972665
  | .currentFoalCA5716_5 =>
    ["“Foal” means a racehorse which is foaled during the current calendar year."]
  -- CA:5719@RTC5719.19711759
  | .threeDaysCA5719 =>
    ["“Live foal” means a foal which has lived for a period of three days or more."]
  -- CA:5764@RTC5764.1972665
  | .immediateCA5764 =>
    ["If, in the opinion of the tax collector, the amount of tax required to be paid to the county pursuant to this part, or any portion thereof, will be jeopardized by delay, the tax collector shall thereupon make a determination of the tax or the amount of tax to be collected. The amount so determined shall be immediately due and payable. Such jeopardy determinations and the amount of tax found to be due thereunder may be collected by the tax collector by any legal means, including, but not limited to, the procedures established pursuant to Chapter 3.3 (commencing with Section 2851), Chapter 4 (commencing with Section 2901), Chapter 5 (commencing with Section 3002), and Chapter 6 (commencing with Section 3101) of Part 5 of this division."]
  -- CA:5766@RTC5766.1972665
  | .periodCA5766 =>
    ["The tax described in this part may be imposed at any time within five years after the tax would have otherwise become due and the penalties shall date from the time described in Section 5763."]
  -- CA:5767@RTC5767.1972665
  | .filingPenaltyCA5767 =>
    ["If any person required by Section 5782 to file a report fails to file it by the time specified, the tax collector shall impose on the lawful amount of taxes due under this part, a penalty equal to 10 percent of the tax, and the penalties provided by Section 5763. If any person required to file the report required by Section 5782 files any false or fraudulent report with an intent to defeat or evade any tax due under this part, the tax collector shall impose on the lawful amount of tax due under this part, a penalty equal to 25 percent of the tax, and the penalties provided by Section 5763."]
  -- CA:5768@RTC5768.1972665
  | .businessBooksCA5768 =>
    ["Upon request of the assessor, an owner of racehorses of a type subject to the tax imposed by this part shall make available at his principal place of business, principal location or principal address in California or at any place mutually agreeable to the assessor and the owner, a true copy of business records relevant to the number and type of racehorses located in any county of the state during any taxable period and the number of days spent in each county during that period. Records referred to in this section shall be retained by the owner for a period of five years from the date any tax to which they relate becomes due."]
  -- CA:5783@RTC5783.1983128135
  | .transferTaxCA5783 =>
    ["The auditor of the county in which a report is filed shall transfer any taxes paid pursuant to this part belonging to another county as shown on the report, together with a copy of the report, in order that the auditor of any county receiving transferred funds can allocate them in the manner provided for in Section 5790."]
  -- CA:5804@RTC5804.19917966
  | .homeBasisCA5804 =>
    ["As used in this part, “taxable value of a manufactured home” means the base year value, or the base year value as adjusted pursuant to Section 5813, plus the value of any new construction as determined pursuant to Section 5825."]
  -- CA:5810@RTC5810.19917968
  | .generalRulesCA5810 =>
    ["Except as otherwise provided in this part, manufactured homes shall be subject to property taxation in the same manner and to the same extent, and shall be subject to the other provisions of this division in the same manner and to the same extent as any other personal property on the roll as defined in Section 109."]
  -- CA:5815@RTC5815.199179613
  | .resaleCA5815 =>
    ["Notwithstanding any other provision of law, a manufactured home otherwise subject to taxation pursuant to this part, which has been removed from its situs and returned to a dealer’s established place of business for purposes of resale, shall not be subject to property taxation during the period it is held in the dealer’s inventory, provided it remains personal property."]
  -- CA:5841@RTC5841.199179618
  | .newTitlesCA5841 =>
    ["The Department of Housing and Community Development shall furnish to the county assessor of the county in which a manufactured home is sited, on or before the last day of each calendar month, a listing of all new registrations and titles to manufactured homes sited, or to be sited, in that county."]
  -- CA:5842@RTC5842.199179619
  | .exchangeCA5842 =>
    ["The board, the Department of Motor Vehicles, the Department of Housing and Community Development and any county assessor shall exchange or otherwise provide to one another any information relevant to the regulations, titling and taxation of manufactured homes. Such information shall be held confidential by the party receiving the information, except to the extent the information is open to public inspection pursuant to Sections 408, 408.1, and 833 of the Revenue and Taxation Code, and Section 1808 of the Vehicle Code."]
  -- CA:5907@RTC5907.199338710
  | .appraiserCA5907 =>
    ["No state or local officer or employees responsible for the appraisal or assessment of property shall be evaluated based solely upon the dollar value of assessments enrolled or property taxes collected. However, nothing in this section shall be construed to prevent an official or employee from being evaluated based upon the propriety and application of the methodology used in arriving at a value determination."]
  -- CA:5910@RTC5910.199338710
  | .historicReportCA5910 =>
    ["The advocate shall, on or before January 1, 1994, make specific recommendations to the board with respect to standardizing interest rates applicable to escape assessments and refunds of property taxes, and statutes of limitations, so as to place property taxpayers on an equal basis with taxing authorities."]
  -- CA:101@RTC101.1939154
  | .contextCA101 =>
    ["Unless the context otherwise requires, the general provisions hereinafter set forth govern the construction of this division."]
  -- CA:109.5@RTC109.5.19711238
  | .machineCA109_5 =>
    ["“Machine-prepared roll” means an assessment roll prepared by electronic data-processing equipment, bookkeeping machine, typewriter, or other mechanical device, and such a roll may be displayed in printed form, on microfilm, or by any other means that would make it readily available to the public in a legible form. When so prepared by the assessor, the roll need not contain provision for tax extensions, but the contents thereof may be reproduced by the auditor with provision for tax extensions. Upon such reproduction of the assessment data, the document with provision for tax extensions shall constitute the roll without prejudice to the roll status of the document without such provision."]
  -- CA:116@RTC116.1939154
  | .platCA116 =>
    ["“Map” includes plat."]
  -- CA:119@RTC119.1939154
  | .sittingCA119 =>
    ["“County board” means the county board of supervisors when sitting as the county board of equalization."]
  -- CA:122@RTC122.1939154
  | .revenueDistrictCA122 =>
    ["“Revenue district” includes every city and district for which the county officers assess property and collect taxes or assessments."]
  -- CA:125@RTC125.1939154
  | .currentRollCA125 =>
    ["“Current roll” means the roll containing the property on which current taxes are a lien."]
  -- CA:136@RTC136.19804114
  | .rollEntriesCA136 =>
    ["Whenever any taxes or assessments are entered on the roll under any provision of law, such taxes or assessments shall, notwithstanding any other provision of law to the contrary, be subject to all provions of this division."]
  -- CA:158@RTC158.1939154
  | .regulationSalesCA158 =>
    ["The Controller has general supervision over the general procedure for tax sales, tax deeds, and redemptions and, to this end, may make any rules and regulations he deems advisable. All county officials are bound by these rules and regulations of the Controller."]
  -- CA:175@RTC175.19888305
  | .toAgencyCA175 =>
    ["All deeds heretofore and hereafter issued to any taxing agency, including taxing agencies which have their own system for the levying and collection of taxes, by reason of the delinquency of property taxes or assessments levied by any taxing agency or revenue district, shall be conclusively presumed to be valid unless held to be invalid in an appropriate proceeding in a court of competent jurisdiction to determine the validity of the deed commenced within one year after the execution of the deed, or within one year after the effective date of this section, whichever is later. These proceedings may be prosecuted within the time limits specified above in the manner and subject to the provisions of Sections 3618 to 3636, inclusive."]
  -- CA:90@RTC90.1979242
  | .reportChangeCA90 =>
    ["Assessees shall report change in ownership information to the assessor as provided in Article 2.5 (commencing with Section 480) of Chapter 3 of Part 2."]
end TaxLaw.SingleDecisionsLaw
