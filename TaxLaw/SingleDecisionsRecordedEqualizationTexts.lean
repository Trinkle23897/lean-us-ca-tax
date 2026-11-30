import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedEqualizationLaw
open Lean

inductive Code where
  | inspectionCA1602
  | privateSegmentCA1605_4
  | notifyApplicantCA1605_6
  | beforeReductionCA1607
  | examWaiverCA1608
  | evidenceCA1609
  | protectedMaterialCA1609_6
  | presenceCA1610_2
  | knownFalseCA1610_4
  | noUniformChangeCA1610_6
  | recordingCA1611
  | feeWithoutLimit800CA1611_6
  | paidConflictCA1612_5
  | governmentReviewCA1615
  | countyCreatesCA1620
  | boardsCA1621
  | originalDrawCA1622
  | appointCA1623_1
  | recuseCA1624_2
  | removalCA1625
  | increaseBoardsCA1626_1
  | endBoardsCA1626
  | clerkCA1628
  | localOfficerCA1636
  | legalCounselCA1638
  | recommendCA1639
  | informBindingCA1640
  | extendedCA1641_2
  | transmitPanelCA1644
  | oneUnitCA1645_5
  | applyChangesCA1646_1
  | verifiedCA1647
  | showBoardCA1648
  | sendCA1649
  | auditorPenaltyCA1650
  | unsecuredRollCA1651
  | technicalCA1717
  | authorityCA1718
  | countyChargeCA1719
  | noDelegationCA1720
  | soleRoutesCA1721
  | uniformRulesCA1752_2
  | defaultArticlesCA1752_3
  | supervisorExclusionCA1753_2
  | superiorWhereCA1753_3
  | accessionCA1755
  | mirrorMethodsCA1816
  | correctNowCA1841
  | fullRollCA2051
  | publicPropertyCA2056
  | excludeWaterRightsCA2125
  | rollOrderCA2152_5
  | parcelSecurityCA2187
  | otherOwnerCA2188_1
  | sameLandCA2188
  | condoCA2188_3
  | stateBilledCA2189_1
  | clearanceCA2189_8
  | veteransBoardCA2190_1
  | interestItselfCA2190_2
  | noRecordCA2191_10
  | statePriorityCA2192_1
  | officerProceedsCA2192_2
  | definitionsCA2201
  | adValoremCA2202
  | classifiedCA2204
  | judicialCA2205
  | federalCostsCA2206
  | ballotCostsCA2206_5
  | legislatedCA2210
  | livingCA2212
  | rateDefinitionCA2213
  | salesDefinitionCA2214
  | specialCA2215
  | deemedSpecialCA2216
  | reviewBudgetCA2230_5
  | reduceNextCA2237_4
  | articleAppliesCA2240
  | financeHearingCA2242
  | estimatedYearsCA2243
  | floorCA2244
  | detentionCA2246_2
  | outsideLimitCA2260
  | adjust135CA2260_5
  | countyBaseCA2261
  | auditTransferCA2261_2
  | successorCA2262_2
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .inspectionCA1602 => "1602"
  | .privateSegmentCA1605_4 => "1605.4"
  | .notifyApplicantCA1605_6 => "1605.6"
  | .beforeReductionCA1607 => "1607"
  | .examWaiverCA1608 => "1608"
  | .evidenceCA1609 => "1609"
  | .protectedMaterialCA1609_6 => "1609.6"
  | .presenceCA1610_2 => "1610.2"
  | .knownFalseCA1610_4 => "1610.4"
  | .noUniformChangeCA1610_6 => "1610.6"
  | .recordingCA1611 => "1611"
  | .feeWithoutLimit800CA1611_6 => "1611.6"
  | .paidConflictCA1612_5 => "1612.5"
  | .governmentReviewCA1615 => "1615"
  | .countyCreatesCA1620 => "1620"
  | .boardsCA1621 => "1621"
  | .originalDrawCA1622 => "1622"
  | .appointCA1623_1 => "1623.1"
  | .recuseCA1624_2 => "1624.2"
  | .removalCA1625 => "1625"
  | .increaseBoardsCA1626_1 => "1626.1"
  | .endBoardsCA1626 => "1626"
  | .clerkCA1628 => "1628"
  | .localOfficerCA1636 => "1636"
  | .legalCounselCA1638 => "1638"
  | .recommendCA1639 => "1639"
  | .informBindingCA1640 => "1640"
  | .extendedCA1641_2 => "1641.2"
  | .transmitPanelCA1644 => "1644"
  | .oneUnitCA1645_5 => "1645.5"
  | .applyChangesCA1646_1 => "1646.1"
  | .verifiedCA1647 => "1647"
  | .showBoardCA1648 => "1648"
  | .sendCA1649 => "1649"
  | .auditorPenaltyCA1650 => "1650"
  | .unsecuredRollCA1651 => "1651"
  | .technicalCA1717 => "1717"
  | .authorityCA1718 => "1718"
  | .countyChargeCA1719 => "1719"
  | .noDelegationCA1720 => "1720"
  | .soleRoutesCA1721 => "1721"
  | .uniformRulesCA1752_2 => "1752.2"
  | .defaultArticlesCA1752_3 => "1752.3"
  | .supervisorExclusionCA1753_2 => "1753.2"
  | .superiorWhereCA1753_3 => "1753.3"
  | .accessionCA1755 => "1755"
  | .mirrorMethodsCA1816 => "1816"
  | .correctNowCA1841 => "1841"
  | .fullRollCA2051 => "2051"
  | .publicPropertyCA2056 => "2056"
  | .excludeWaterRightsCA2125 => "2125"
  | .rollOrderCA2152_5 => "2152.5"
  | .parcelSecurityCA2187 => "2187"
  | .otherOwnerCA2188_1 => "2188.1"
  | .sameLandCA2188 => "2188"
  | .condoCA2188_3 => "2188.3"
  | .stateBilledCA2189_1 => "2189.1"
  | .clearanceCA2189_8 => "2189.8"
  | .veteransBoardCA2190_1 => "2190.1"
  | .interestItselfCA2190_2 => "2190.2"
  | .noRecordCA2191_10 => "2191.10"
  | .statePriorityCA2192_1 => "2192.1"
  | .officerProceedsCA2192_2 => "2192.2"
  | .definitionsCA2201 => "2201"
  | .adValoremCA2202 => "2202"
  | .classifiedCA2204 => "2204"
  | .judicialCA2205 => "2205"
  | .federalCostsCA2206 => "2206"
  | .ballotCostsCA2206_5 => "2206.5"
  | .legislatedCA2210 => "2210"
  | .livingCA2212 => "2212"
  | .rateDefinitionCA2213 => "2213"
  | .salesDefinitionCA2214 => "2214"
  | .specialCA2215 => "2215"
  | .deemedSpecialCA2216 => "2216"
  | .reviewBudgetCA2230_5 => "2230.5"
  | .reduceNextCA2237_4 => "2237.4"
  | .articleAppliesCA2240 => "2240"
  | .financeHearingCA2242 => "2242"
  | .estimatedYearsCA2243 => "2243"
  | .floorCA2244 => "2244"
  | .detentionCA2246_2 => "2246.2"
  | .outsideLimitCA2260 => "2260"
  | .adjust135CA2260_5 => "2260.5"
  | .countyBaseCA2261 => "2261"
  | .auditTransferCA2261_2 => "2261.2"
  | .successorCA2262_2 => "2262.2"

def Code.words : Code → List String
  -- CA:1602@RTC1602.1966147
  | .inspectionCA1602 =>
    ["The roll or a copy thereof shall be made available for inspection by all interested parties during regular office hours of the officer having custody thereof."]
  -- CA:1605.4@RTC1605.4.1974180
  | .privateSegmentCA1605_4 =>
    ["Equalization hearings shall be open and public except that, upon conclusion of the taking of evidence, the county board may deliberate in private in reaching a decision. An applicant may request the board to close to the public a portion of the hearing by filing a declaration under penalty of perjury that evidence is to be presented which relates to trade secrets the disclosure of which will be detrimental to the business interests of the owner of the trade secrets. If the board grants the request, only evidence relating to the trade secrets may be presented during the time the hearing is closed."]
  -- CA:1605.6@RTC1605.6.19986955
  | .notifyApplicantCA1605_6 =>
    ["After the filing of an application for reduction of an assessment, the clerk of the county board of equalization shall set the matter for hearing and notify the applicant, or his or her designated representative, of the time and date of the hearing. Notice of the time, date, and place of the hearing shall be given not less than 45 days prior to the hearing, unless the assessor and the applicant, or the applicant’s designated representative, stipulate orally or in writing to a shorter notice period. If the hearing on a particular application is vacated for any reason, the clerk of the county board of equalization shall notify the applicant, or the applicant’s designated representative, of the new time, date, and place of the hearing not less than 10 days prior to the new hearing date, unless the assessor and the applicant, or the applicant’s designated representative, stipulate orally or in writing to a shorter notice period, or the application has been heard by a hearing officer in accordance with Article 1.7 (commencing with Section 1636). At the option of the clerk of the county board of equalization, the notice required by this section may be electronically transmitted, if requested in writing by the taxpayer, to an electronic address designated by the taxpayer. The clerk may also opt to electronically transmit the notice required by this section to the assessor, if requested by the assessor, to an electronic address designated by the assessor."]
  -- CA:1607@RTC1607.1974180
  | .beforeReductionCA1607 =>
    ["Before the county board makes any reduction, it shall examine, on oath, the person affected or the agent making the application touching the value of the property. A reduction shall not be made unless the person or agent attends and answers all questions pertinent to the inquiry; provided, however, in the event there is filed with the county board a written stipulation, signed by the assessor and county legal officer on behalf of the county and the person affected or the agent making the application, as to the full cash value and assessed value of the property which stipulation sets forth the facts upon which the reduction in value is premised, the county board may, at a hearing, (a) accept the stipulation, waive the appearance of the person affected or the agent and change the assessed value in accordance with Section 1610.8, or (b) reject the stipulation and set or reset the application for reduction for hearing."]
  -- CA:1608@RTC1608.19909924
  | .examWaiverCA1608 =>
    ["Notwithstanding the provisions of Section 1607, the county board may, in its discretion, waive the examination of the person or agent making the application, if the board and the assessor are satisfied that the issues raised by the application have been considered by the board in previous years or are fully presented in the application, and if the person or agent making the application requests such waiver in his or her application. The board (whether meeting as a board of equalization or as a board of supervisors) shall promptly act upon such request for waiver and shall give the applicant written notice of its decision thereon. If the board waives the examination of the person or agent making the application, it shall give such person or agent written notice of its decision on the merits of the application promptly after making such decision."]
  -- CA:1609@RTC1609.1976995
  | .evidenceCA1609 =>
    ["The hearing need not be conducted according to technical rules relating to evidence and witnesses. Any relevant evidence may be admitted if it is the sort of evidence on which responsible persons are accustomed to rely in the conduct of serious affairs, regardless of the existence of any common law or statutory rule which might make improper the admission of such evidence over objection in civil actions. The applicant shall have the right to introduce evidence concerning the terms of sales of comparable property that has been sold."]
  -- CA:1609.6@RTC1609.6.1974180
  | .protectedMaterialCA1609_6 =>
    ["Nothing in Section 1610.8 shall be construed as permitting any violation of Section 408 or 451."]
  -- CA:1610.2@RTC1610.2.1974180
  | .presenceCA1610_2 =>
    ["The assessor in person or through a deputy shall attend all hearings of the county board and may make any statement or produce evidence on matters before the county board."]
  -- CA:1610.4@RTC1610.4.1974180
  | .knownFalseCA1610_4 =>
    ["Every person who wilfully states anything which he knows to be false in any oral or written statement, not under oath, required or authorized to be made as the basis of an application to reduce any tax or assessment, is guilty of a misdemeanor."]
  -- CA:1610.6@RTC1610.6.1974180
  | .noUniformChangeCA1610_6 =>
    ["The county board shall neither raise nor lower the entire local roll."]
  -- CA:1611@RTC1611.20098876
  | .recordingCA1611 =>
    ["The county board shall make a record of the hearing and, upon request, shall furnish the party with an audio recording or a transcript thereof at his or her expense. Request for an audio recording or a transcript may be made at any time, but not later than 60 days following the final determination by the county board."]
  -- CA:1611.6@RTC1611.6.199549812
  | .feeWithoutLimit800CA1611_6 =>
    ["If the county board fails to make findings upon request, or if findings made are found by a reviewing court to be so deficient that a remand to the county board is ordered to secure reasonable compliance with the elements of findings required by Section 1611.5, the action of the county board shall be deemed to be arbitrary and capricious within the meaning of Section 800 of the Government Code, so as to support an allowance of reasonable attorney’s fees against the county for the services necessary to obtain proper findings. The dollar limitation set forth in Section 800 of the Government Code shall not apply to an allowance of attorney’s fees pursuant to this section."]
  -- CA:1612.5@RTC1612.5.20094772
  | .paidConflictCA1612_5 =>
    ["The following persons may not represent an applicant for compensation on any application for equalization filed pursuant to Section 1603:(a) A current member of an assessment appeals board, or any alternate member, in the county in which the board member or alternate member serves. (b) A current assessment hearing officer in the county in which the hearing officer serves. (c) A current employee of the office of the clerk of the county board of equalization or assessment appeals board in the county in which the person is employed. (d) A current employee of the county counsel who advises the assessment appeals board or represents the assessor before the assessment appeals board in the county in which the person is employed. (e) A current employee of the assessor’s office in the county in which the person is employed in accordance with Section 1365."]
  -- CA:1615@RTC1615.19894813
  | .governmentReviewCA1615 =>
    ["No action or proceeding shall be brought in any court on behalf of any governmental officer, agency or entity to review a decision of the county board of equalization or an assessment appeals board unless such action or proceeding is commenced within six months from the date the board makes its final determination."]
  -- CA:1620@RTC1620.1974311
  | .countyCreatesCA1620 =>
    ["The board of supervisors of any county may by ordinance create assessment appeals boards for the county to equalize the valuation of taxable property within the county for the purpose of taxation."]
  -- CA:1621@RTC1621.2020571
  | .boardsCA1621 =>
    ["The board of supervisors may create as many assessment appeals boards for the county as it deems necessary for the orderly and timely processing, hearing, and disposition of assessment appeals. An assessment appeals board shall be designated by number in the ordinance providing for its creation."]
  -- CA:1622@RTC1622.1974180
  | .originalDrawCA1622 =>
    ["An assessment appeals board shall consist of three members selected by lot by the presiding judge of the superior court of the county from among those persons nominated for that purpose by the members of the county board of supervisors. Within 60 days after the adoption of the ordinance providing for the creation of assessment appeals boards, each member of the board of supervisors shall nominate not less than three nor more than five persons for appointment to the assessment appeals boards."]
  -- CA:1623.1@RTC1623.1.20044071
  | .appointCA1623_1 =>
    ["As an alternative to the nomination and selection procedure provided in Section 1623, the board of supervisors may, by ordinance, provide that it shall appoint the members and alternates of the assessment appeals board, upon the expiration of any term of office or the occurrence of a vacancy on such board. Any person so appointed shall meet the eligibility requirements of Section 1624 or 1624.05, whichever is applicable."]
  -- CA:1624.2@RTC1624.2.1967352
  | .recuseCA1624_2 =>
    ["No member of an assessment appeals board shall knowingly participate in any assessment appeal proceeding wherein the member has an interest in either the subject matter of or a party to the proceeding of such nature that it could reasonably be expected to influence the impartiality of his judgment in the proceeding. Violation of this section shall be cause for removal under Section 1625 of this code."]
  -- CA:1625@RTC1625.1974180
  | .removalCA1625 =>
    ["Any member of an assessment appeals board may be removed for cause by the board of supervisors."]
  -- CA:1626.1@RTC1626.1.1975733
  | .increaseBoardsCA1626_1 =>
    ["Notwithstanding Section 1623, the board of supervisors of any county which has one or more assessment appeals boards in existence pursuant to this article may by ordinance increase the number of such boards effective from and after the first Monday in October and such boards shall remain in existence until discontinued under the provisions of Section 1626, but in no event shall the term of office of any member of the board exceed three years. Each term of office shall expire in a different calendar year."]
  -- CA:1626@RTC1626.1978636
  | .endBoardsCA1626 =>
    ["The board of supervisors of any county which has created one or more assessment appeals boards may discontinue all of said boards effective on the first Monday in September, subject to any such board continuing to function until matters pending before it have been disposed of. If all of such boards have been discontinued, no new board or boards may be created to function prior to the next succeeding first Monday in September. Notwithstanding the foregoing, the board of supervisors of any such county may increase, or may decrease to not less than one, the number of such boards, effective from and after the next succeeding first Monday in September, provided that any board so discontinued shall continue to function until matters pending before it have been disposed of."]
  -- CA:1628@RTC1628.1966147
  | .clerkCA1628 =>
    ["The clerk of the board of supervisors shall be clerk of the assessment appeals boards and keep a record of their proceedings. He shall perform the same duties in connection with their proceedings as he is required by law to perform in connection with the proceedings of the county board of equalization."]
  -- CA:1636@RTC1636.199593886
  | .localOfficerCA1636 =>
    ["The county board of supervisors may appoint one or more assessment hearing officers or contract with the Office of Administrative Hearings for the services of an administrative law judge pursuant to Chapter 14 (commencing with Section 27720) of Part 3 of Division 2 of Title 3 of the Government Code to conduct hearings on any assessment protests filed under Article 1 (commencing with Section 1601) of this chapter and to make recommendations to the county board of equalization or assessment appeals board concerning the protests. Only persons meeting the qualifications prescribed by Section 1624 may be appointed as an assessment hearing officer."]
  -- CA:1638@RTC1638.198467834
  | .legalCounselCA1638 =>
    ["The applicant may be represented in the hearing of the application and shall have the right to offer evidence. The assessor may be represented in the hearing by an attorney if the applicant is represented by an attorney and one or more members of his staff, and the assessor and members of his staff shall have the right to offer evidence. The hearing shall be conducted in accordance with Section 1609. The hearing and disposition of applications shall be conducted in an informal manner."]
  -- CA:1639@RTC1639.1970797
  | .recommendCA1639 =>
    ["The hearing officer shall conduct the hearing and shall prepare a summary report of the proceedings together with his recommendation on the assessment protest. The hearing officer shall transmit his report and recommendation to the clerk of the board of supervisors. The report and recommendation shall not constitute precedent for future proceedings initiated by the applicant or other applicants."]
  -- CA:1640@RTC1640.199470514
  | .informBindingCA1640 =>
    ["The clerk shall transmit in writing at the conclusion of the hearing or by mail to the protesting party or his or her agent and shall transmit to the county board of equalization or assessment appeals board the hearing officer’s report and recommendation on the assessment protest. The protesting party shall be informed that the county board of equalization is bound by the recommendation of the assessment hearing officer."]
  -- CA:1641.2@RTC1641.2.19959581
  | .extendedCA1641_2 =>
    ["Notwithstanding the provisions of Section 1604, if within 90 days of the expiration of the two-year period specified in Section 1604 within which a county board is required to hear evidence and make a final determination on an application for reduction in assessment, a taxpayer or his or her agent objects to an assessment appeals board member pursuant to Section 1624.4 or makes application for a hearing officer’s recommendation to be heard before the county board pursuant to Section 1641.1, the two-year period shall be extended by 90 days."]
  -- CA:1644@RTC1644.198814801
  | .transmitPanelCA1644 =>
    ["The report and recommendation of the panel of hearing officers shall be transmitted to the county clerk of each of the counties concerned. Each county clerk shall transmit a copy of the report and recommendation to the protesting party, the assessor, and to the board of equalization or the assessment appeals board of the county concerned within 14 days of the receipt thereof."]
  -- CA:1645.5@RTC1645.5.198814801
  | .oneUnitCA1645_5 =>
    ["For purposes of this article, the term “unitary property” shall mean one or more parcels of real property that are contiguous and are operated as an economic unit."]
  -- CA:1646.1@RTC1646.1.1966147
  | .applyChangesCA1646_1 =>
    ["Upon receiving a statement from the clerk prepared under Section 1614, the auditor shall forthwith correct the roll to reflect the changes made by the county board."]
  -- CA:1647@RTC1647.1973710
  | .verifiedCA1647 =>
    ["Annually, on or before August 15th, the auditor shall prepare duplicate valuation statements, verified by his attached affidavit, from the local roll as corrected for changes made during July. Within 60 days after the close of the assessment year, he shall prepare new statements to reflect all corrections of the roll."]
  -- CA:1648@RTC1648.19391008
  | .showBoardCA1648 =>
    ["The valuation statements shall show such information as the board may require."]
  -- CA:1649@RTC1649.1939154
  | .sendCA1649 =>
    ["As soon as the valuation statements are prepared, the auditor shall transmit one to the controller and one to the board."]
  -- CA:1650@RTC1650.1939154
  | .auditorPenaltyCA1650 =>
    ["Every auditor who fails to transmit the valuation statements as required forfeits one thousand dollars to the State, to be recovered in an action brought by the Attorney General in the name of the board."]
  -- CA:1651@RTC1651.19781126
  | .unsecuredRollCA1651 =>
    ["Immediately upon completion of his duties under Section 1646, the auditor shall transmit the unsecured roll to the tax collector."]
  -- CA:1717@RTC1717.1966147
  | .technicalCA1717 =>
    ["The appraisal commission may employ any technical assistants it deems necessary to carry out the required appraisal. A person so employed is not an additional deputy or assistant of the assessor."]
  -- CA:1718@RTC1718.1939154
  | .authorityCA1718 =>
    ["All work done under this article is in furtherance of the power of the county board to equalize assessments."]
  -- CA:1719@RTC1719.1939154
  | .countyChargeCA1719 =>
    ["The expenses of this appraisal are a county charge, and the board of supervisors may make the necessary appropriations to meet these expenses."]
  -- CA:1720@RTC1720.1939154
  | .noDelegationCA1720 =>
    ["A contract shall not be made with any person by which the duty of conducting such an appraisal is delegated to any private interests."]
  -- CA:1721@RTC1721.1939154
  | .soleRoutesCA1721 =>
    ["Save assessments by the assessor or valuations of individual parcels by the county board during its authorized sessions, taxable property shall not be appraised for taxation under authority of any county except under this article."]
  -- CA:1752.2@RTC1752.2.20214336
  | .uniformRulesCA1752_2 =>
    ["The participating counties may adopt a set of rules of notice and procedures for the multijurisdictional assessment appeals board, as may be required to facilitate their work and to ensure uniformity in the processing and decision of equalization petitions."]
  -- CA:1752.3@RTC1752.3.20171321
  | .defaultArticlesCA1752_3 =>
    ["Unless otherwise specified in this chapter, the multijurisdictional assessment appeals board shall operate in accordance with Article 1 (commencing with Section 1601), Article 1.5 (commencing with Section 1620), Article 1.7 (commencing with Section 1636), and Article 1.9 (commencing with Section 1642) of Chapter 1, as those provisions relate to the functions of assessment appeals boards."]
  -- CA:1753.2@RTC1753.2.20171321
  | .supervisorExclusionCA1753_2 =>
    ["Members of the board of supervisors are ineligible to serve as members or alternates to the multijurisdictional assessment appeals board."]
  -- CA:1753.3@RTC1753.3.20171321
  | .superiorWhereCA1753_3 =>
    ["Any legal action filed by the county assessor or an assessee challenging the board’s determination shall be filed in the superior court with jurisdiction where the property that is the subject of the appeal is located."]
  -- CA:1755@RTC1755.20171321
  | .accessionCA1755 =>
    ["A county may be added as a participating county by enactment of a resolution by a majority of the current participating counties and subsequent enactment of an ordinance by the new participating county."]
  -- CA:1816@RTC1816.1982327146
  | .mirrorMethodsCA1816 =>
    ["When valuing property other than “state-assessed property” as defined in Section 108, the board shall be subject to the same valuation considerations and methods applicable to assessors as provided by this code."]
  -- CA:1841@RTC1841.200347118
  | .correctNowCA1841 =>
    ["When the review, equalization, and adjustment are completed, the executive director of the board shall transmit to the auditor and the governing body of the taxing agency whose assessment is questioned, and to the applicant a notice of the action of the board with respect to the assessment. The notice is prima facie evidence of the regularity of all proceedings of the board resulting in the action that is the subject matter of the notice. Upon receipt of the notice the auditor shall enter upon the local roll any change in the assessment resulting from the action of the board."]
  -- CA:2051@RTC2051.1965219
  | .fullRollCA2051 =>
    ["The last equalized roll means the entire assessment roll as defined in Section 109."]
  -- CA:2056@RTC2056.1965219
  | .publicPropertyCA2056 =>
    ["Whenever it becomes necessary for any purpose otherwise required by law to determine the assessed value of public property or other property exempt from taxation, as such assessed value is shown on the last equalized roll, and no value is shown on the roll for such property, and there is no other applicable provision for determining such assessed value, the assessor shall, upon request, provide in writing an estimate of the value according to his current assessment practices, and such estimate shall be deemed to be the assessed value for such purpose."]
  -- CA:2125@RTC2125.19591530
  | .excludeWaterRightsCA2125 =>
    ["In any county in which tax receipts derived from the assessment of water rights have been impounded by reason of court litigation, whenever any state department, board or agency allocates funds to the county or any district lying wholly or partly within the county upon the basis of the assessed valuation of property, the value of all land, improvements and tangible personal property entered upon the local roll of the county after equalization, shall be adjusted for purposes of such allocation to eliminate the assessed valuation as to which the taxes were impounded."]
  -- CA:2152.5@RTC2152.5.19611926
  | .rollOrderCA2152_5 =>
    ["Notwithstanding the provisions of any other law of this State, if so ordered by resolution of the board of supervisors of any county, adopted prior to the time the county auditor is required to compute and enter on the secured roll the respective amounts due in installments as taxes for the assessment year in which such resolution shall become effective, the county auditor shall reject any cent not evenly divisible by two in the computation of taxes on any assessment and in the extension of taxes, special assessments or charges on the county assessment roll for any other public agency. The provisions of this section shall continue in effect in such county until otherwise ordered by resolution of the board of supervisors."]
  -- CA:2187@RTC2187.20022061
  | .parcelSecurityCA2187 =>
    ["Every tax, penalty, or interest, including redemption penalty or interest, on real property is a lien against the property assessed."]
  -- CA:2188.1@RTC2188.1.19611412
  | .otherOwnerCA2188_1 =>
    ["Every tax on improvements assessed to a person other than the assessee of the land on which they are located may become a lien on the real property of the owner of such improvements or be assessed on the unsecured roll. In order for such tax on improvements to be a lien on any parcel of real property of the owner of such improvements, the fact of such lien must be indicated on the secured roll where any such parcel of real property is listed."]
  -- CA:2188@RTC2188.1947782
  | .sameLandCA2188 =>
    ["Every tax on improvements is a lien on the taxable land on which they are located, if they are assessed to the same person to whom the land is assessed."]
  -- CA:2188.3@RTC2188.3.1963860
  | .condoCA2188_3 =>
    ["Whenever real property has been divided into condominiums, as defined in Section 783 of the Civil Code, (a) each condominium owned in fee shall be separately assessed to the owner thereof, and the tax on each such condominium shall constitute a lien solely thereon; (b) each condominium not owned in fee shall be separately assessed, as if it were owned in fee, to the owner of the condominium or the owner of the fee or both (and the tax on each such condominium shall be a lien solely on the interest of the owner of the fee in the real property included in such condominium and on such condominium), if so agreed by the assessor in a writing of record; such an agreement shall be binding upon such assessor and his successors in office with respect to such project so long as it continues to be divided into condominiums in the same manner as that in effect when the agreement was made."]
  -- CA:2189.1@RTC2189.1.198614209
  | .stateBilledCA2189_1 =>
    ["Separately billed taxes on state-assessed personal property when delinquent may be collected through use of unsecured tax collection procedures. Any of those taxes, including penalties and cost charge, which remain unpaid after June 30, shall be transferred to the unsecured roll or abstract and shall become subject to additional penalties as provided in Section 2922."]
  -- CA:2189.8@RTC2189.8.1986142011
  | .clearanceCA2189_8 =>
    ["Upon application, the county tax collector may issue tax clearance certificates. Those certificates shall be used to permit registration of used floating homes, as defined in Section 18075.6 of the Health and Safety Code, and for any other purposes as may be prescribed by the Controller. The certificates may indicate that the county tax collector finds that no local property tax is due or is likely to become due, or that any applicable local property taxes have been paid or are to be paid in a manner not requiring the withholding of registration or the transfer of registration. The certificates shall be in any form which the Controller may prescribe, and shall be executed, issued, and accepted for clearance of registration or permit issuance on any conditions which the Controller may prescribe."]
  -- CA:2190.1@RTC2190.1.1945324
  | .veteransBoardCA2190_1 =>
    ["If the tax on an assessment of a possessory interest in real estate of the Veterans Welfare Board is not paid before delinquency, the amount of the tax, penalties and costs shall be paid by said board and added to the amount due under the contract for the property."]
  -- CA:2190.2@RTC2190.2.19671128
  | .interestItselfCA2190_2 =>
    ["Every tax on an assessment of a possessory interest or a tax on an assessment of improvements made pursuant to the provisions of Section 2188.2 shall become a lien on such possessory interest or such improvements, provided that in those instances where the real property that is the subject of such possessory interest or upon which such improvements are located is not tax-exempt land, the fact of such lien shall be indicated on the secured roll where the real property that is the subject of such possessory interest or upon which such improvements are located is listed."]
  -- CA:2191.10@RTC2191.10.20171641
  | .noRecordCA2191_10 =>
    ["Notwithstanding any other law, the board of supervisors of a county may adopt an ordinance or resolution to provide that a tax on real or personal property is not a lien against the property assessed or the assessee and shall not be recorded by the tax collector if the amount of the tax assessed against the property or the assessee is less than an amount set by that ordinance or resolution, up to two hundred dollars ($200), excluding any interest, penalties, or other fees. This section does not authorize a county to exempt any property from taxation, and does not relieve the taxpayer from the obligation to pay any tax."]
  -- CA:2192.1@RTC2192.1.19938531
  | .statePriorityCA2192_1 =>
    ["Every tax declared in this chapter to be a lien on real property, and every public improvement assessment declared by law to be a lien on real property, have priority over all other liens on the property, regardless of the time of their creation. Any tax or assessment described in the preceding sentence shall be given priority over matters including, but not limited to, any recognizance, deed, judgment, debt, obligation, or responsibility with respect to which the subject real property may become charged or liable."]
  -- CA:2192.2@RTC2192.2.1996872139
  | .officerProceedsCA2192_2 =>
    ["Upon the sale, other than a tax sale under this division or a sale pursuant to Article 1 (commencing with Section 2920) of Chapter 2 of Title 14 of Part 4 of Division 3 of the Civil Code, conducted under judicial process or otherwise by any sheriff, trustee, receiver, or other ministerial officer, of any real property upon which ad valorem property taxes or assessments are due and unpaid at the time of sale, the proceeds from that sale shall, after the payment of necessary and incidental sale expenses, be first applied to the amount of those ad valorem property taxes and assessments and be transmitted by the conducting officer to the officer responsible for the collection of those taxes and assessments."]
  -- CA:2201@RTC2201.1973358
  | .definitionsCA2201 =>
    ["Unless the context otherwise requires, the definitions contained in this article govern the construction of this chapter. The definition of a word applies to any variants thereof; the singular tense of a word includes the plural."]
  -- CA:2202@RTC2202.1973358
  | .adValoremCA2202 =>
    ["“Ad valorem property taxation” means any source of revenue derived from applying a property tax rate to the assessed value of property."]
  -- CA:2204@RTC2204.1973358
  | .classifiedCA2204 =>
    ["“Classification of property” means any enumeration or grouping of property by a statute which results in it being treated differently from other property for purposes of taxation."]
  -- CA:2205@RTC2205.198012562
  | .judicialCA2205 =>
    ["“Costs mandated by the courts” means any increased costs incurred by a local agency or school district in order to comply with a final court order issued after January 1, 1973, or with a final court order issued prior to July 1, 1972, if the costs incurred by a local agency or school district as a result thereof are not incurred until after June 30, 1973. “Costs mandated by the courts” do not include (i) costs incurred as a result of a judgment in an eminent domain or condemnation proceeding, (ii) costs incurred in order to comply with a final court order mandating the specific performance, or awarding damages as a result of nonperformance, of any contract or agreement entered into after January 1, 1973, and (iii) costs incurred as a result of a final court order which requires a local agency or school district to comply with a state-mandated program or service enacted after January 1, 1973, which the court has determined that the local agency or school district has failed to comply with prior to such order."]
  -- CA:2206@RTC2206.198012563
  | .federalCostsCA2206 =>
    ["“Costs mandated by the federal government” means any increased costs mandated specifically by the federal government upon a local agency or school district after January 1, 1973, in order to comply with requirements of federal statute or regulation. “Costs mandated by the federal government” includes costs resulting from enactment of a state law or regulation where failure to enact such law or regulation to meet specific federal program or service requirements would result in substantial monetary penalties or loss of funds to public or private persons in the state. “Costs mandated by the federal government” does not include costs which are specifically reimbursed or funded by the federal or state government or programs or services which may be implemented at the option of the state, local agency, or school district."]
  -- CA:2206.5@RTC2206.5.1978794
  | .ballotCostsCA2206_5 =>
    ["“Costs mandated by the voters” means any increased costs expressly mandated upon a local agency or school district after September 2, 1975, by any statute or any amendment to the State Constitution adopted or enacted pursuant to the approval of a statewide ballot measure by the voters. “Costs mandated by the voters” does not include costs which are specifically reimbursed or funded by the terms of such ballot measure."]
  -- CA:2210@RTC2210.1975486
  | .legislatedCA2210 =>
    ["“Law enacted after January 1, 1973,” means any statute enacted by the Legislature after January 1, 1973."]
  -- CA:2212@RTC2212.1973358
  | .livingCA2212 =>
    ["“Percentage change in the cost of living” means the percentage change from April 1 of the prior year to April 1 of the current year in the California Consumer Price Index for all items, as determined by the California Department of Industrial Relations."]
  -- CA:2213@RTC2213.1973358
  | .rateDefinitionCA2213 =>
    ["“Property tax rate” means any rate of tax or assessment which is levied per unit of assessed value of property. “Property tax rate” includes any rate or assessment which is levied on the value of land only, as well as any rate or assessment which is levied on the value of land and improvements."]
  -- CA:2214@RTC2214.1973358
  | .salesDefinitionCA2214 =>
    ["“Sales tax exemption” means any provision which causes a reduction in revenue to a city or county under Part 1.5 (commencing with Section 7200) of Division 2."]
  -- CA:2215@RTC2215.200664332
  | .specialCA2215 =>
    ["“Special district” means any agency of the state for the local performance of governmental or proprietary functions within limited boundaries. “Special district” includes a county service area, a maintenance district or area, an improvement district or improvement zone, or any other zone or area, formed for the purpose of designating an area within which a property tax rate will be levied to pay for a service or improvement benefiting that area. “Special district” does not include a city, a county, a school district or a community college district. “Special district” does not include any agency which is not authorized by statute to levy a property tax rate or receive an allocation of property tax revenues. However, for the purpose of the allocation of property taxes pursuant to Chapter 6 (commencing with Section 95) of Part 0.5, and notwithstanding Section 2237, any special district authorized to levy a property tax or receive an allocation of property tax by the statute under which the district was formed shall be considered a special district."]
  -- CA:2216@RTC2216.1973358
  | .deemedSpecialCA2216 =>
    ["County free libraries established pursuant to Chapter 2 (commencing with Section 27151) of Division 20 of the Education Code; areas receiving county fire protection services pursuant to Section 25643 of the Government Code; and county road districts established pursuant to Chapter 7 (commencing with Section 1550) of Division 2 of the Streets and Highways Code, shall be considered “special districts” for all purposes of this chapter."]
  -- CA:2230.5@RTC2230.5.19771135
  | .reviewBudgetCA2230_5 =>
    ["Notwithstanding the provisions of Sections 2229 and 2230, prior to the end of each calendar year, commencing with the 1978 calendar year, the Department of Finance shall review all statutes enacted and executive orders issued during such calendar year which contain provisions relating to Sections 2229 and 2230. The department shall cause to be included in each Budget Bill the amount necessary to provide for reimbursement to local agencies and school districts for the net property tax revenue losses and for reimbursement to cities and counties for the net revenue losses caused by any sales or use tax exemption."]
  -- CA:2237.4@RTC2237.4.1982454
  | .reduceNextCA2237_4 =>
    ["If a local agency fails to file by October 1 each year a report required by Section 2237.2, the Controller and the county auditor in the succeeding fiscal year shall reduce the payment they are required to make to such jurisdiction based on claims filed pursuant to Section 16113 of the Government Code. The reduction shall be 10 percent of the prior year’s payment or five thousand dollars ($5,000), whichever is less."]
  -- CA:2240@RTC2240.198687929
  | .articleAppliesCA2240 =>
    ["Revenues to reimburse local agencies and school districts pursuant to the provisions of Section 2229 or 2230 shall be determined and appropriated as provided in this article."]
  -- CA:2242@RTC2242.198687931
  | .financeHearingCA2242 =>
    ["Whenever the Legislative Counsel determines that a bill will require state reimbursement to a local agency or a school district as provided in Section 2229 or 2230, the Department of Finance shall prepare estimates of the amount of reimbursement which will be required. The estimates shall be prepared for the respective committees of each house of the Legislature which consider taxation measures and appropriation measures and shall be prepared prior to any hearing on such a bill by any such committee."]
  -- CA:2243@RTC2243.198687932
  | .estimatedYearsCA2243 =>
    ["The estimate required by Section 2242 shall be the amount estimated to be required during the first fiscal year of a bill’s operation in order to reimburse local agencies and school districts, pursuant to Section 2229 or 2230, for lost revenue mandated by the bill. In the event that the operative date of such a bill does not begin on July 1, the estimate shall also include the amount estimated to be required for reimbursement for the next following full fiscal year."]
  -- CA:2244@RTC2244.198687933
  | .floorCA2244 =>
    ["In the event that a bill is amended on the floor of either house, whether by adoption of the report of a conference committee or otherwise, in such a manner as to require reimbursement pursuant to Section 2229 or 2230, the Legislative Counsel shall immediately inform, respectively, the Speaker of the Assembly and the President of the Senate of this fact. The notification from the Legislative Counsel shall be published in the journal of the respective houses of the Legislature."]
  -- CA:2246.2@RTC2246.2.198216386
  | .detentionCA2246_2 =>
    ["The Director of Finance shall include in the Governor’s Budget an appropriation for statutes identified pursuant to Section 2246 which increase the penalty for a crime or infraction if the director determines that the statutes would increase the total detention and probation costs to local agencies by more than 1 percent of the actual statewide detention and probation costs incurred in the preceding fiscal year, as compiled by the Controller pursuant to Section 12463 of the Government Code. The director shall rely on written requests from affected local agencies, supported by fiscal data. Any funds so appropriated shall be used to reimburse only one-half of the costs incurred by local agencies in excess of the amounts determined to be 1 percent of the actual detention and probation costs to local agencies in the preceding fiscal year. Funds shall be appropriated to the Controller for allocation and disbursement to local agencies."]
  -- CA:2260@RTC2260.1975486
  | .outsideLimitCA2260 =>
    ["The maximum property tax rates for local agencies shall be those established pursuant to the provisions of this article or of Article 6, 7 or 8 of this chapter (commencing with Section 2201) and shall exclude the following from the determination thereof: (1) any property tax rate levied to pay the cost of interest and redemption charges on bonded or other indebtedness which was authorized prior to the effective date of this section, together with any reserve or sinking funds required in connection therewith; (2) any property tax rate levied to pay the cost of interest and redemption charges on bonded or other indebtedness which was authorized after the effective date of this section by the voters of such agency, together with any reserve or sinking funds required in connection therewith; (3) any property tax rate levied to pay the cost of interest charges on notes of a local agency issued in anticipation of bonds, if such bonds were authorized prior to the effective date of this section or were authorized by the voters of such agency after the effective date of this section, and if the principal amount of any such notes is payable only from proceeds of the sale of such bonds; (4) any property tax rate levied to pay the cost of interest and redemption charges on refunding bonds or on bonds issued pursuant to Section 53541 of the Government Code or Section 71960 of the Water Code, together with any reserve or sinking funds required in connection therewith; (5) any property tax rate levied to pay the cost of retirement and pension benefits or plans which are being provided pursuant to provisions of a city or county charter or which have been specifically approved by the voters of a local agency; (6) any property tax rate levied to pay the cost of payments or contributions which are required to be made to a special fund by specific provision of a city or county charter; (7) any property tax rate levied pursuant to a city charter procedure ordinance for the purpose of paying principal and interest on assessment bonds or for the purpose of paying annual costs of maintenance and operation of improvements financed pursuant to city charter procedure, when the levy is made in relation to benefits derived and not in accordance with the last equalized city or county assessment roll; and (8) any property tax rate levied on behalf of a county superintendent of schools."]
  -- CA:2260.5@RTC2260.5.19781207
  | .adjust135CA2260_5 =>
    ["For the purpose of establishing maximum property tax rates, whenever there is a comparison of rates between two or more years that have different assessment ratios or methods of expressing the tax rate, the rates and ratios shall be adjusted as provided in Section 135."]
  -- CA:2261@RTC2261.1973358
  | .countyBaseCA2261 =>
    ["The maximum property tax rate which may be levied by any county for general purposes shall be the combination of all countywide property tax rates which were levied for general county purposes in either the 1971–1972 or the 1972–1973 fiscal year, at the option of the board of supervisors."]
  -- CA:2261.2@RTC2261.2.1977533
  | .auditTransferCA2261_2 =>
    ["Whenever a county board of supervisors adopts the provisions of Sections 42649 and 85265.5 of the Education Code and thereby transfers certain duties of the county auditor to the county superintendent of schools as provided therein, the maximum tax rate of the county shall, commencing with the fiscal year following the effective date of such transfer, be decreased by an amount which, if levied in such fiscal year, would produce annual revenues equivalent to the expenditures from the county general fund used to provide such services of the county auditor in the fiscal year immediately prior to the date of the transfer of functions to the county superintendent of schools."]
  -- CA:2262.2@RTC2262.2.1978291
  | .successorCA2262_2 =>
    ["A local agency or district formed by a city after the effective date of this chapter to take over and perform services theretofore provided by a county service area for the same territory, may adjust, or cause to be adjusted, upwards, its maximum property tax rate in that territory by an amount equal to the tax rate previously levied, or which could have been levied, by the county service area (including any additional levies permitted by Section 2280), had it continued to provide those services for the territory provided that the county service area is no longer empowered to tax or does not tax the territory covered by the city’s local agency or district."]
end TaxLaw.SingleDecisionsRecordedEqualizationLaw
