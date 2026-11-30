import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedPropertyReliefLaw
open Lean

inductive Code where
  | otherOathCA253
  | translationCA255_8
  | waivedCA260
  | overseasCA273
  | sendReminderCA278
  | presumptionCA201
  | parksCA201_7
  | pupilsCA202_6
  | ucPersonalCA202_7
  | attributionCA203_1
  | cemeteryScopeCA204
  | churchScopeCA206
  | worshipLeaseTwelfthsCA206_2
  | vesselCA209
  | duringConstructionCA209_5
  | veteransCA215
  | protectedBingoCA215_2
  | programmingCA215_5
  | blindStandCA216
  | serviceOnlyCA220
  | zooCA222
  | groundsCA222_5
  | seedCA234
  | contextCA20801
  | propertyTaxesCA20807
  | resolutionCA20810
  | feeCA20820
  | fundCA20822
  | lateChargesCA20824
  | returnExcessCA20825
  | sitesCA214_1
  | hospitalNeedsCA214_11
  | redevelopFourthsCA214_13
  | belowCollegeCA214_4
  | physiciansCA214_7
  | fallbackCA1252
  | generalFundCA1253
  | privateLandCA1255
  | officerBondCA1361
  | taxpayerAffidavitCA1362
  | forfeitCA1366
  | byfederalCA322
  | bygrantCA323
  | bycityCA324
  | byofficialCA325
  | byunofficialCA326
  | digitalCA327_1
  | subdivideCA327_5
  | byotherCA328
  | localAgencyCA412
  | duplicateCA443_1
  | costCA445
  | protectedInfoCA451
  | countyOathCA453
  | cannotCombineCA455
  | mustCiteCA457
  | parcelLimitCA458
  | surveyLienCA459
  | estimateAbsentCA460
  | falseStatementCA461
  | courtOrderAvailableCA468
  | wrongfullyLowCA502
  | lowAssessmentCA531_9
  | cannotEnjoinCA4807
  | disabledVeteranCA4831_1
  | ownerClericalCA4831_5
  | smallClericalCA4832_1
  | controllerDeadlineCA4832
  | clericalDelinquentCA4834_5
  | consentNecessaryCA4835
  | dateAndChangeCA4837
  | erroneousAgainCA4839_1
  | stateClericalCA4876
  | stateAuditCA4876_5
  | hearIncreaseCA4877
  | boardRecordCA4878
  | notifyAuditorCA4879
  | preserveCA4880
  | demandHearing0CA4914
  | demandHearing1CA4923
  | unenforceableCA4946
  | cityTaxCA4986_2
  | publicForeclosureCA4986_3
  | recommendCA4986_4
  | needsComplianceCA4987
  | againCA4990
  | quietLienCA4990_3
  | enterBoardCA5012
  | sendNoticeCA5013
  | countyRecordsCA5014
  | stateLandCA5026
  | deedUnaffectedCA5027
  | includedAtAuctionCA5028
  | continuesCA5064
  | lieuCA5071
  | commissionProofCA5072
  | toPriceCA5083
  | noFiscalTaxCA5085
  | collectFromTransferorCA5087
  | minorCA5089
  | annualCA721
  | stateValueCA722
  | unitElectionCA723
  | businessDayCA724
  | phoneCA725
  | requiredPetitionCA741
  | leadCA742
  | deliberationsCA743
  | allocationHearingCA748
  | decisionCA749
  | correctAfterRollCA758
  | specificAnswerCA827
  | makeAvailableCA828
  | demandFromAssessorCA831
  | assistanceCA832
  | retentionCA834
  | escapedLienCA861
  | misallocationCA865
  | consentCA868
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .otherOathCA253 => "253"
  | .translationCA255_8 => "255.8"
  | .waivedCA260 => "260"
  | .overseasCA273 => "273"
  | .sendReminderCA278 => "278"
  | .presumptionCA201 => "201"
  | .parksCA201_7 => "201.7"
  | .pupilsCA202_6 => "202.6"
  | .ucPersonalCA202_7 => "202.7"
  | .attributionCA203_1 => "203.1"
  | .cemeteryScopeCA204 => "204"
  | .churchScopeCA206 => "206"
  | .worshipLeaseTwelfthsCA206_2 => "206.2"
  | .vesselCA209 => "209"
  | .duringConstructionCA209_5 => "209.5"
  | .veteransCA215 => "215"
  | .protectedBingoCA215_2 => "215.2"
  | .programmingCA215_5 => "215.5"
  | .blindStandCA216 => "216"
  | .serviceOnlyCA220 => "220"
  | .zooCA222 => "222"
  | .groundsCA222_5 => "222.5"
  | .seedCA234 => "234"
  | .contextCA20801 => "20801"
  | .propertyTaxesCA20807 => "20807"
  | .resolutionCA20810 => "20810"
  | .feeCA20820 => "20820"
  | .fundCA20822 => "20822"
  | .lateChargesCA20824 => "20824"
  | .returnExcessCA20825 => "20825"
  | .sitesCA214_1 => "214.1"
  | .hospitalNeedsCA214_11 => "214.11"
  | .redevelopFourthsCA214_13 => "214.13"
  | .belowCollegeCA214_4 => "214.4"
  | .physiciansCA214_7 => "214.7"
  | .fallbackCA1252 => "1252"
  | .generalFundCA1253 => "1253"
  | .privateLandCA1255 => "1255"
  | .officerBondCA1361 => "1361"
  | .taxpayerAffidavitCA1362 => "1362"
  | .forfeitCA1366 => "1366"
  | .byfederalCA322 => "322"
  | .bygrantCA323 => "323"
  | .bycityCA324 => "324"
  | .byofficialCA325 => "325"
  | .byunofficialCA326 => "326"
  | .digitalCA327_1 => "327.1"
  | .subdivideCA327_5 => "327.5"
  | .byotherCA328 => "328"
  | .localAgencyCA412 => "412"
  | .duplicateCA443_1 => "443.1"
  | .costCA445 => "445"
  | .protectedInfoCA451 => "451"
  | .countyOathCA453 => "453"
  | .cannotCombineCA455 => "455"
  | .mustCiteCA457 => "457"
  | .parcelLimitCA458 => "458"
  | .surveyLienCA459 => "459"
  | .estimateAbsentCA460 => "460"
  | .falseStatementCA461 => "461"
  | .courtOrderAvailableCA468 => "468"
  | .wrongfullyLowCA502 => "502"
  | .lowAssessmentCA531_9 => "531.9"
  | .cannotEnjoinCA4807 => "4807"
  | .disabledVeteranCA4831_1 => "4831.1"
  | .ownerClericalCA4831_5 => "4831.5"
  | .smallClericalCA4832_1 => "4832.1"
  | .controllerDeadlineCA4832 => "4832"
  | .clericalDelinquentCA4834_5 => "4834.5"
  | .consentNecessaryCA4835 => "4835"
  | .dateAndChangeCA4837 => "4837"
  | .erroneousAgainCA4839_1 => "4839.1"
  | .stateClericalCA4876 => "4876"
  | .stateAuditCA4876_5 => "4876.5"
  | .hearIncreaseCA4877 => "4877"
  | .boardRecordCA4878 => "4878"
  | .notifyAuditorCA4879 => "4879"
  | .preserveCA4880 => "4880"
  | .demandHearing0CA4914 => "4914"
  | .demandHearing1CA4923 => "4923"
  | .unenforceableCA4946 => "4946"
  | .cityTaxCA4986_2 => "4986.2"
  | .publicForeclosureCA4986_3 => "4986.3"
  | .recommendCA4986_4 => "4986.4"
  | .needsComplianceCA4987 => "4987"
  | .againCA4990 => "4990"
  | .quietLienCA4990_3 => "4990.3"
  | .enterBoardCA5012 => "5012"
  | .sendNoticeCA5013 => "5013"
  | .countyRecordsCA5014 => "5014"
  | .stateLandCA5026 => "5026"
  | .deedUnaffectedCA5027 => "5027"
  | .includedAtAuctionCA5028 => "5028"
  | .continuesCA5064 => "5064"
  | .lieuCA5071 => "5071"
  | .commissionProofCA5072 => "5072"
  | .toPriceCA5083 => "5083"
  | .noFiscalTaxCA5085 => "5085"
  | .collectFromTransferorCA5087 => "5087"
  | .minorCA5089 => "5089"
  | .annualCA721 => "721"
  | .stateValueCA722 => "722"
  | .unitElectionCA723 => "723"
  | .businessDayCA724 => "724"
  | .phoneCA725 => "725"
  | .requiredPetitionCA741 => "741"
  | .leadCA742 => "742"
  | .deliberationsCA743 => "743"
  | .allocationHearingCA748 => "748"
  | .decisionCA749 => "749"
  | .correctAfterRollCA758 => "758"
  | .specificAnswerCA827 => "827"
  | .makeAvailableCA828 => "828"
  | .demandFromAssessorCA831 => "831"
  | .assistanceCA832 => "832"
  | .retentionCA834 => "834"
  | .escapedLienCA861 => "861"
  | .misallocationCA865 => "865"
  | .consentCA868 => "868"

def Code.words : Code → List String
  -- CA:253@RTC253.2019919
  | .otherOathCA253 =>
    ["If, because of active military service of the United States in time of war, sickness, or other cause found to be unavoidable in the judgment of the assessor, an applicant for the veterans’ exemption is unable to attend in person before the assessor, and a deputy is not available to go to the place where the applicant is located, then the applicant may make and subscribe the affidavit before any person authorized to administer an oath. If, during time of war, the applicant is in active military service of the United States or of any nation with which the United States is allied, or is outside of the continental limits of the United States, or if the person entitled to the exemption has a mental health disorder or lacks mental capacity, a member of the applicant’s immediate family or the applicant’s guardian or legal representative, having personal knowledge of the facts required to be set forth, may appear before the assessor and may make and subscribe the affidavit on the applicant’s behalf."]
  -- CA:255.8@RTC255.8.1983128112
  | .translationCA255_8 =>
    ["In counties having 10 percent or more persons who are of Spanish origin according to the most recent federal decennial census, claim forms and accompanying instructions required to be sent to homeowners by Section 255.3 shall be in English and Spanish. Claim forms and instructions in Spanish may also be sent or made available in any other county, at the discretion of the county assessor."]
  -- CA:260@RTC260.19418
  | .waivedCA260 =>
    ["If any person, claiming any exemption named in this article, fails to follow the required procedure, the exemption is waived by the person."]
  -- CA:273@RTC273.19979415
  | .overseasCA273 =>
    ["If a claimant for the veterans’ exemption fails to file the affidavit required by Section 255 because he or she was in the military service of the United States and serving outside of the United States between the lien date and 5 o’clock p.m. on February 15 of any year, the veterans’ exemption may be claimed pursuant to Section 252 or 253 without regard to the time limit specified in Section 255. If the veterans’ exemption is claimed pursuant to the preceding sentence, any tax, or penalty or interest thereon for any fiscal year commencing during the calendar year in which the exemption is claimed, on property to the amount of one thousand dollars ($1,000) owned by the person to whom the veterans’ exemption was available for that fiscal year, shall be canceled or refunded."]
  -- CA:278@RTC278.201135110
  | .sendReminderCA278 =>
    ["Prior to the lien date, the assessor shall annually mail a notice to all claimants who received the disabled veterans’ exemption in the immediately preceding year, except where such person has transferred title in the property since the immediately preceding lien date. The notice shall inform the taxpayer of the requirements that must be met in order to be eligible for the exemption, of the penalties if the taxpayer allows the exemption to continue when he or she is not eligible for the exemption, and of his or her duty to inform the assessor when he or she is no longer eligible for the exemption."]
  -- CA:201@RTC201.1939154
  | .presumptionCA201 =>
    ["All property in this State, not exempt under the laws of the United States or of this State, is subject to taxation under this code."]
  -- CA:201.7@RTC201.7.20141343
  | .parksCA201_7 =>
    ["A qualified nonprofit organization that has entered into an agreement with the Department of Parks and Recreation pursuant to subdivision (a) of Section 5080.42 of the Public Resources Code for the development, improvement, restoration, care, maintenance, administration, or operation of a unit or units, or portion of a unit, of the state park system shall be deemed to be an agent of the state for purposes of this division and for no other purpose, and any state-owned property, including possessory interests in that property, used or possessed by the qualified nonprofit organization for the development, improvement, restoration, care, maintenance, administration, or operation of a unit or units, or portion of a unit, of the state park system shall be exempt from taxation under subdivision (a) of Section 3 of Article XIII of the California Constitution."]
  -- CA:202.6@RTC202.6.198126111.3
  | .pupilsCA202_6 =>
    ["Personal property used exclusively in the performance of activities authorized by Article 2 (commencing with Section 48930) of Chapter 6 of Part 27 of Division 4 of, or Article 4 (commencing with Section 76060) of Chapter 1 of Part 47 of Division 7 of the Education Code by a student body organization acting pursuant to those provisions, is deemed property used exclusively for public schools and shall be exempt from taxation."]
  -- CA:202.7@RTC202.7.1974759
  | .ucPersonalCA202_7 =>
    ["Personal property owned or used by student governments of the University of California or by nonprofit corporations operating student book stores of colleges affiliated with the University of California is, for purposes of this section, deemed property belonging to this state and shall be exempt from taxation."]
  -- CA:203.1@RTC203.1.1979588
  | .attributionCA203_1 =>
    ["Personal property owned or used by a nonprofit corporation operating a student bookstore affiliated with an educational institution, as defined in Section 203, is, for purposes of this section, deemed property belonging to such educational institution and shall be exempt from taxation."]
  -- CA:204@RTC204.1974311
  | .cemeteryScopeCA204 =>
    ["The cemetery exemption is as specified in subdivision (g) of Section 3 of Article XIII of the Constitution."]
  -- CA:206@RTC206.1974311
  | .churchScopeCA206 =>
    ["The church exemption is as specified in subdivision (f) of Section 3 and Section 5 of Article XIII of the Constitution."]
  -- CA:206.2@RTC206.2.1977522
  | .worshipLeaseTwelfthsCA206_2 =>
    ["Any reduction in property taxes on leased property used exclusively for religious worship and granted the church exemption shall inure to the benefit of the organization entitled to the exemption. If the lease or rental agreement does not specifically provide that the church exemption is taken into account in fixing the terms of the agreement, the tenant shall receive a reduction in rental payments, or a refund of such payments, if paid, for each month of occupancy, or portion thereof, during the fiscal year equal to one-twelfth of the property taxes not paid during such fiscal year by reason of the church exemption."]
  -- CA:209@RTC209.1974311
  | .vesselCA209 =>
    ["The exemption of certain vessels from taxation except for state purposes is as specified in subdivision (l) of Section 3 of Article XIII of the Constitution."]
  -- CA:209.5@RTC209.5.1959283
  | .duringConstructionCA209_5 =>
    ["All right, title or interest in or to any vessel of more than 50 tons burden or 100 tons displacement, and the materials and parts held by the builder of the vessel at the site of construction for the specific purpose of incorporation therein, shall be exempt from taxation except for state purposes, while the vessel is under construction within this State."]
  -- CA:215@RTC215.1970554
  | .veteransCA215 =>
    ["All personal property owned by a veteran organization which has been chartered by the Congress of the United States, when the same are used solely and exclusively for the purposes of such organization, if not conducted for profit and no part of the net earnings of which inures to the benefit of any private individual or member thereof, shall be exempt from taxation."]
  -- CA:215.2@RTC215.2.1977271
  | .protectedBingoCA215_2 =>
    ["Property owned by an organization that satisfies the requirements of Section 214, 215, or 215.1 and which is used primarily for exempt purposes shall not be denied the welfare or veterans organization exemption because such property is also used for conducting bingo games pursuant to Section 326.5 of the Penal Code, provided that the proceeds from such games are used exclusively for the charitable purposes of such organization."]
  -- CA:215.5@RTC215.5.19781394
  | .programmingCA215_5 =>
    ["All personal property owned or leased by a nonprofit corporation, which does not accept advertising for a consideration and is engaged exclusively in the production of programs for educational television, and all personal property owned or leased by a nonprofit educational organization, which is engaged exclusively in the production of programs as a noncommercial educational FM or AM broadcast station, shall be exempt from taxation, if such personal property is used solely and exclusively for the purposes of such organization or corporation and no part of the corporation’s or organization’s net earnings inure to the benefit of any private shareholder or individual."]
  -- CA:216@RTC216.19631638
  | .blindStandCA216 =>
    ["The stock in trade up to one thousand five hundred dollars ($1,500) of a vending stand operated by a blind person licensed by the Bureau of Vocational Rehabilitation pursuant to federal or state law is exempt from taxation."]
  -- CA:220@RTC220.1966147
  | .serviceOnlyCA220 =>
    ["Any aircraft which is in California on the lien date solely for the purpose of being repaired, overhauled, modified, or serviced is exempt from personal property taxation. This exemption does not apply to aircraft normally based in California, or operated intrastate or interstate in and into California."]
  -- CA:222@RTC222.19734
  | .zooCA222 =>
    ["Personal property used exclusively in the operation of a zoo or for purposes of horticultural display on publicly owned land which is owned by a nonprofit zoological society meeting all the requirements of Section 214 shall be exempt from taxation."]
  -- CA:222.5@RTC222.5.197372
  | .groundsCA222_5 =>
    ["As used in Section 214, “property used exclusively for religious, hospital, scientific or charitable purposes” shall include possessory interests in publicly owned land, used exclusively for the operation of a zoo or for purposes of horticultural display by a zoological society meeting all the requirements of Section 214."]
  -- CA:234@RTC234.1981714398
  | .seedCA234 =>
    ["Seed potatoes of a grower, which are personal property, held on the lien date for subsequent planting in field form and planted during the assessment year by the grower shall be exempt from taxation. This section does not apply to plant nurseries."]
  -- CA:20801@RTC20801.20113693
  | .contextCA20801 =>
    ["Unless the context requires otherwise, the definitions set forth in this chapter shall govern the construction of this part."]
  -- CA:20807@RTC20807.20113693
  | .propertyTaxesCA20807 =>
    ["“Property taxes” means ad valorem property taxes or special assessments imposed upon a residential dwelling within the year in which deferment is sought."]
  -- CA:20810@RTC20810.20113693
  | .resolutionCA20810 =>
    ["A county may elect to participate in the County Deferred Property Tax Program for Senior Citizens and Disabled Citizens by adopting a resolution indicating the county’s intention to participate in and to administer the program. All requirements of a county or county officials set forth in this chapter are conditioned upon the county’s adoption of this resolution. Under this program, a participating county may defer a claimant’s property taxes retroactively, for property taxes due on or before February 20, 2011, and prospectively, as provided in this part."]
  -- CA:20820@RTC20820.20113693
  | .feeCA20820 =>
    ["A participating county may charge an application fee from a claimant upon that claimant’s submission of an application form to participate in the program, consistent with Section 54985 of the Government Code. The application fees derived from all claimants in a participating county shall be used to offset that county’s costs incurred in administering the program. The proceeds of the fee shall be deposited in an account within the Property Tax Deferral Fund, established by Section 20822, to be used exclusively to pay those administrative costs."]
  -- CA:20822@RTC20822.20113693
  | .fundCA20822 =>
    ["Each participating county shall establish a Property Tax Deferral Fund within its treasury. Expenditures from this fund shall be for the sole purposes of making property tax deferment subvention payments pursuant to subdivision (c) of Section 20811 and offsetting the county’s administrative costs, as described in Section 20820."]
  -- CA:20824@RTC20824.20113693
  | .lateChargesCA20824 =>
    ["If the deferment claim is filed timely, then any delinquent penalties and interest for that fiscal year shall be canceled unless the failure to perfect the claim was due to willful neglect on the part of the claimant or his or her representative. In the event of such willful neglect, any property tax deferment subvention payment may be used only if it is accompanied by sufficient amounts to pay the delinquent interest and penalties."]
  -- CA:20825@RTC20825.20113693
  | .returnExcessCA20825 =>
    ["If a property tax deferment repayment is made to satisfy an obligation secured by a lien for property tax deferment, and the repayment exceeds the amount owed to the participating county under the lien, the county shall refund the overpayment to the party entitled thereto."]
  -- CA:214.1@RTC214.1.1953950
  | .sitesCA214_1 =>
    ["As used in Section 214, “property used exclusively for religious, hospital or charitable purposes” shall include facilities in the course of construction on or after the first Monday of March, 1954, together with the land on which the facilities are located as may be required for their convenient use and occupation, to be used exclusively for religious, hospital or charitable purposes."]
  -- CA:214.11@RTC214.11.19839601
  | .hospitalNeedsCA214_11 =>
    ["For purposes of Section 214, property owned and operated by a nonprofit organization, otherwise qualifying for exemption under Section 214, shall be deemed to be exclusively used for hospital purposes so long as the property is exclusively used to meet the needs of hospitals which qualify for exemption from property taxation under Section 214 or any other law of the United States or this state. As used in this section, “needs of hospitals” includes any use incidental to, and reasonably necessary for, the functioning of a full hospital operation."]
  -- CA:214.13@RTC214.13.198412611
  | .redevelopFourthsCA214_13 =>
    ["Where property under development pursuant to the Community Redevelopment Law (Pt. 1 (commencing with Sec. 33000), Div. 24, H.&S.C.) is dedicated to religious, charitable, scientific, or hospital purposes in the redevelopment plan and is required by the plan to be conveyed to the state, a county, a city, or a nonprofit entity entitled to a welfare exemption, that property shall be deemed to be within the exemption provided for in Section 5 of Article XIII of the Constitution of the State of California and this section, and shall be exempt from property tax during construction, provided the title to the property is to be conveyed to the state, a county, a city, or nonprofit agency within three years of the completion of the construction. If that title is not passed to the state, a county, a city, or nonprofit organization entitled to a welfare exemption within three years of the completion of construction, the owner of the property shall be liable for the taxes that would have been imposed, plus a penalty of 25 percent of the amount due."]
  -- CA:214.4@RTC214.4.19815423
  | .belowCollegeCA214_4 =>
    ["For the purposes of Sections 207 and 214 a school of “less than collegiate grade” is (a) any institution of learning attendance at which exempts a student from attendance at a public full-time elementary or secondary day school under Section 48222 of the Education Code or (b) any institution of learning a majority of whose students are persons that have been excused from attendance at a full-time elementary or secondary day school under Section 48221 or 48226 of the Education Code."]
  -- CA:214.7@RTC214.7.1955532
  | .physiciansCA214_7 =>
    ["In the case of a hospital, neither the use of hospital property nor the receipt of fees or other lawful compensation by a licensed physician for the practice of his profession therein, shall be grounds for denial of the exemption provided by Sections 214 and 254.5. This section does not apply to such portions of a hospital as may be leased or rented to a physician for his office for the general practice of medicine."]
  -- CA:1252@RTC1252.1939154
  | .fallbackCA1252 =>
    ["If the board of supervisors fails to furnish the assessor with the necessary office equipment, then, on the assessor’s application, the State Board of Equalization shall furnish it."]
  -- CA:1253@RTC1253.1939154
  | .generalFundCA1253 =>
    ["In any event, the cost of furnishing the assessor’s necessary office equipment is a county charge, payable like other county charges from the county general fund."]
  -- CA:1255@RTC1255.1939154
  | .privateLandCA1255 =>
    ["The maps shall show the private lands owned or claimed in the county so as to provide a legal description of the lands."]
  -- CA:1361@RTC1361.1939154
  | .officerBondCA1361 =>
    ["The assessor and his sureties are liable on his official bond for all taxes on property which is unassessed through his wilful failure or neglect."]
  -- CA:1362@RTC1362.1939154
  | .taxpayerAffidavitCA1362 =>
    ["Any taxpayer having the necessary knowledge may file with the board of supervisors an affidavit, alleging that certain property has escaped taxation through the wilful failure or neglect of the assessor, and giving the best description of the property that he can."]
  -- CA:1366@RTC1366.1939154
  | .forfeitCA1366 =>
    ["Every assessor who fails to complete the local roll, or to transmit the statistical statement to the State Board of Equalization, forfeits one thousand dollars to the county, to be recovered on his official bond in an action brought in the name of the people by the Attorney General, when directed to do so by the board."]
  -- CA:322@RTC322.1974311
  | .byfederalCA322 =>
    ["If surveyed under the authority of the United States, land may be described by township, range, section, and fractional section, with its acreage."]
  -- CA:323@RTC323.19411240
  | .bygrantCA323 =>
    ["If held under Spanish grant, land may be described by the exterior boundaries of the grants, or by the name of the grants, and the divisions, subdivisions, and acreage claimed."]
  -- CA:324@RTC324.1939154
  | .bycityCA324 =>
    ["City lots may be described by naming the city and giving the number of the lot and block, according to the system of numbering in the city."]
  -- CA:325@RTC325.19781112
  | .byofficialCA325 =>
    ["When a map has been adopted as an official map under Division 3 (commencing with Section 66499.50) of Title 7 of the Government Code, land may be described by numbers or letters as shown on the official map."]
  -- CA:326@RTC326.1939154
  | .byunofficialCA326 =>
    ["Whenever a map, other than an official map, has been furnished by the owner, claimant, or user of land, and it contains sufficient information clearly to identify the land, and it is properly identified by and filed with the assessor or the board, the land may be described by reference to this map."]
  -- CA:327.1@RTC327.1.20041943
  | .digitalCA327_1 =>
    ["The board of supervisors of any county may enact, by a majority vote of its membership, an ordinance, resolution, or board order that requires any party that records a digital subdivision map with the county recorder to also file a duplicate digital copy of that map with the county assessor."]
  -- CA:327.5@RTC327.5.20052811
  | .subdivideCA327_5 =>
    ["Notwithstanding any other provision of law, the assessor shall not assign any parcel numbers or prepare a separate assessment or separate valuation to divide any existing residential structure into a subdivision, as defined in Section 66424 of the Government Code, until a subdivision final map or parcel map, as described in Sections 66434 and 66445, respectively, of the Government Code has been recorded as required by law. If the requirement for a parcel map is waived pursuant to subdivision (b) of Section 66428 of the Government Code, then the assessor shall not assign any parcel numbers or prepare a separate assessment or separate valuation, unless the applicant provides a copy of the finding made by the legislative body or advisory agency, as required by that subdivision."]
  -- CA:328@RTC328.1974311
  | .byotherCA328 =>
    ["Land may be described by metes and bounds, or other description sufficient to identify it, giving the locality and an estimate of the number of acres."]
  -- CA:412@RTC412.1970973
  | .localAgencyCA412 =>
    ["The assessor of the county in which the implement of husbandry is located shall assess the implement as provided in this article."]
  -- CA:443.1@RTC443.1.1974311
  | .duplicateCA443_1 =>
    ["If the property statement is timely filed in duplicate with a request that the assessor mark on the duplicate statement opposite each category of property reported on the statement, the full value of such category of property as determined by the assessor, the assessor shall perform such service and shall return the duplicate to the person filing it no later than July 15 of the year in which it was filed."]
  -- CA:445@RTC445.1970531
  | .costCA445 =>
    ["The property statement shall show a description of property, in the detail required. Such required detail may include the cost of the property if the information is within the knowledge of the assessee or is available to him from his own or other records."]
  -- CA:451@RTC451.19711633
  | .protectedInfoCA451 =>
    ["All information requested by the assessor or furnished in the property statement shall be held secret by the assessor. The statement is not a public document and is not open to inspection, except as provided in Section 408."]
  -- CA:453@RTC453.19711633
  | .countyOathCA453 =>
    ["The assessor may request any person found within his county to make and subscribe an affidavit, showing his name, place of residence or place of business, and whether he is the owner of any taxable property."]
  -- CA:455@RTC455.19853163
  | .cannotCombineCA455 =>
    ["The assessor shall not combine parcels into a single assessment when any of those parcels have been declared to be tax defaulted for delinquent taxes. This section does not apply to subdivided land reverted to acreage in accordance with provisions of the Subdivision Map Act and local ordinances."]
  -- CA:457@RTC457.19711633
  | .mustCiteCA457 =>
    ["If the owner, agent, or person in possession neglects to furnish the assessor with the description within 10 days after the request, the assessor shall cite him to appear before the superior court of the county where the land is situated within five days after service of the citation. On the day named in the citation, to the exclusion of all other business, the court shall proceed to hear his return and answer to the citation."]
  -- CA:458@RTC458.1939154
  | .parcelLimitCA458 =>
    ["If the court finds the land has not been surveyed or divided so that it can be legally described, the court shall, by order duly entered in open court, direct the county surveyor to make a survey, and define the boundaries and location of the land by parcels not exceeding six hundred and forty acres each, and deliver it to the assessor."]
  -- CA:459@RTC459.19411240
  | .surveyLienCA459 =>
    ["The expense of making the survey and description by the county surveyor is a lien on the land, and, when approved by the superior court, shall be certified by it to the board of supervisors who shall, by resolution, direct the auditor to add the expense to the taxes on the land, to be collected like other taxes."]
  -- CA:460@RTC460.1939154
  | .estimateAbsentCA460 =>
    ["If the owner or claimant of any property, not listed by another person, is absent or unknown, the assessor shall estimate its value."]
  -- CA:461@RTC461.19831092365
  | .falseStatementCA461 =>
    ["Every person who willfully states anything which he knows to be false in any oral or written statement, not under oath, required or authorized to be made as the basis of imposing any tax or assessment, is guilty of a misdemeanor and upon conviction thereof may be punished by imprisonment in the county jail for a period not exceeding six months or by a fine not exceeding one thousand dollars ($1,000), or by both."]
  -- CA:468@RTC468.19711633
  | .courtOrderAvailableCA468 =>
    ["In addition to any other remedies described in this article, if any person fails to furnish any information or records required by this article upon request by the assessor, the assessor may apply to the superior court of the county for an order requiring the person who failed to furnish such information or records to appear and answer concerning his property before such court at a time and place specified in the order. The court may so order in any county where the person may be found, but shall not require the person to appear before the court in any other county than that in which the subpoena is served."]
  -- CA:502@RTC502.19671418
  | .wrongfullyLowCA502 =>
    ["If any person willfully conceals, fails to disclose, removes, transfers or misrepresents tangible personal property to evade taxation which results in an assessment lower than that which would otherwise be required by law, the assessor on discovery shall assess the property in the lawful amount and impose the penalty provided for in Section 504."]
  -- CA:531.9@RTC531.9.200277530
  | .lowAssessmentCA531_9 =>
    ["A county board of supervisors may, by ordinance, prohibit an assessor from making an escape assessment of an appraisal unit where that assessment would result in an amount of taxes due which is less than the cost of assessing and collecting them. In no event may the ordinance apply to any escape assessment of an appraisal unit if the amount of taxes resulting from the escape assessment would exceed fifty dollars ($50)."]
  -- CA:4807@RTC4807.199849725
  | .cannotEnjoinCA4807 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against any county, municipality, or district, or any officer thereof, to prevent or enjoin the collection of property taxes sought to be collected. In the case of a collection of taxes pursuant to a bankruptcy proceeding, the county may request a reasonable amount of attorney’s fees."]
  -- CA:4831.1@RTC4831.1.20168712
  | .disabledVeteranCA4831_1 =>
    ["Notwithstanding any other law, corrections to the roll that relate to the disabled veterans’ exemption described in Section 205.5 may be corrected within eight years after the making of the assessment being corrected."]
  -- CA:4831.5@RTC4831.5.1983122431.5
  | .ownerClericalCA4831_5 =>
    ["When it can be ascertained by the assessor from an audit of an assessee’s books of account or other papers that there has been a defect of description or clerical error of the assessee in his property statement or in other information or records furnished to the assessor which caused the assessor to assess taxable tangible property which should not have been assessed or to assess it at a substantially higher valuation than he would have entered on the roll if the information had been correctly furnished to the assessor, the error on the roll may be corrected under this article at any time after the roll is delivered to the auditor by the clerk of the county board and within the time allowed for assessing property which has escaped assessment as provided in Sections 532 and 532. 1. The extent and character of the change to be made on the roll shall be certified to the auditor by the assessor."]
  -- CA:4832.1@RTC4832.1.199153236
  | .smallClericalCA4832_1 =>
    ["If the amount of any tax or special assessment is understated on the roll by five dollars ($5) or less due to clerical error of the auditor, the amount by which such tax or special assessment is understated may be canceled by the auditor. After cancellation by the auditor, the amount appearing on the roll shall in each instance be deemed the correct amount of that tax or special assessment for all purposes and upon payment of that amount the tax collector shall show the tax or special assessment as paid in full. The auditor need not note the cancellation on the roll. Whenever a portion of the rate of any tax or special assessment is canceled in the manner provided by this section, written consent of any city attorney shall not be required."]
  -- CA:4832@RTC4832.198531682
  | .controllerDeadlineCA4832 =>
    ["Clerical errors of the auditor on the roll may be corrected under this article at any time before the report is sent to the Controller pursuant to Section 3440, or the summary statement is sent to the Controller pursuant to Section 3446, showing in detail the tax-defaulted property."]
  -- CA:4834.5@RTC4834.5.199153238
  | .clericalDelinquentCA4834_5 =>
    ["Clerical errors on the delinquent roll may be corrected by the tax collector at any time before the county has disposed of the property. This section shall be construed as an additional procedure to that set forth in Sections 4946 to 4948, inclusive."]
  -- CA:4835@RTC4835.198041145
  | .consentNecessaryCA4835 =>
    ["If the correction will decrease the amount of unpaid taxes, the consent of the board of supervisors is necessary to the correction."]
  -- CA:4837@RTC4837.19731190
  | .dateAndChangeCA4837 =>
    ["The date and nature of the correction shall be entered on the roll on which the error was made or on the delinquent abstract prepared therefrom opposite the description of property; provided, however, that where the correction is to a prior year’s roll and results in an increase in taxes, if the delinquent tax abstract prepared from such roll does not list that parcel or account, the correctional entry to the delinquent abstract may be made by insertion therein of a new sheet containing the information required to be set forth by Section 4372 and the date and nature of the correction. The written authority for the correction shall be filed and preserved by the auditor as a public record. The auditor shall make any necessary changes in accounts with the tax collector."]
  -- CA:4839.1@RTC4839.1.198531687
  | .erroneousAgainCA4839_1 =>
    ["If tax-defaulted property has been erroneously redeclared tax defaulted, or if property subject to a power of sale pursuant to Section 3691 has been erroneously redeclared tax defaulted or subject to a power of sale, the erroneous declarations may be canceled on the order of the board of supervisors."]
  -- CA:4876@RTC4876.1983128131
  | .stateClericalCA4876 =>
    ["When it can be ascertained from any roll or from any papers of the board what was intended or what should have been assessed, defects in description or form or clerical errors of the board in assessing state-assessed property or other errors of the board not involving the exercise of judgment as to value which result in the entry on the roll of assessed values other than those intended by the board may be corrected by the board under this article at any time within four years after the assessment was made or within the period for which a waiver is given pursuant to Section 868."]
  -- CA:4876.5@RTC4876.5.1983128132
  | .stateAuditCA4876_5 =>
    ["When it can be ascertained by the board from an audit of an assessee’s books of account or other papers that the property of the assessee was incorrectly valued or misclassified for any cause, then to the extent that this error caused the board to assess taxable tangible property which should not have been assessed or to assess it at a higher valuation than the board would have entered on the roll if the error had not occurred, the roll may be corrected under this article at any time within four years after the assessment was made or within the period for which a waiver is given pursuant to Section 868."]
  -- CA:4877@RTC4877.1939154
  | .hearIncreaseCA4877 =>
    ["If the correction will increase the amount of taxes due, the board shall give the assessee opportunity for a hearing after at least five days notice at which he may present his objections to the change. The board’s decision is final."]
  -- CA:4878@RTC4878.1939154
  | .boardRecordCA4878 =>
    ["The date and nature of the correction shall be entered in the records of the board."]
  -- CA:4879@RTC4879.1939154
  | .notifyAuditorCA4879 =>
    ["The board shall transmit a statement of the correction of the assessment to the auditor of the county or city in which the property is located."]
  -- CA:4880@RTC4880.1943409
  | .preserveCA4880 =>
    ["The auditor shall enter the correction on the roll of the county or city opposite the description of property, and shall file and preserve the statement of the correction as a public record. The auditor shall make any necessary changes in his account with the tax collector."]
  -- CA:4914@RTC4914.1939154
  | .demandHearing0CA4914 =>
    ["The notice shall state that the owner of the unintended property may within ten days after the mailing demand a hearing by the board of supervisors. If made, the demand shall be in duplicate and one copy shall be filed with the tax collector. The board of supervisors shall set a time for the hearing and its decision on the transfer is final."]
  -- CA:4923@RTC4923.19741101
  | .demandHearing1CA4923 =>
    ["The notice shall state that the last assessee of the property in connection with which payment may be transferred pursuant to this article, may within 10 days after the mailing demand a hearing by the board of supervisors. If made, the demand shall be in duplicate and one copy shall be filed with the tax collector. The board of supervisors shall set a time for the hearing and its decision on the matter is final."]
  -- CA:4946@RTC4946.1993118727
  | .unenforceableCA4946 =>
    ["All or any portion of any uncollected tax, penalty, or costs, heretofore or hereafter levied, may on satisfactory proof submitted by the tax collector be canceled by the auditor on order of the board of supervisors upon a showing that the collection of the delinquent tax can not be enforced because of any errors in description, assessment, equalization, levy, or any other proceeding. If all or any portion of the property was taxable for the year or years for which the cancellation is made, the clerk shall send a notice to the last assessee of the property respecting the cancellation. A similar notice shall be sent to the last assessee, except that the grounds of cancellation need not be stated, in the event that any tax, penalty, or costs, or any portion thereof, is ordered canceled or held void or ordered refunded by a final judgment of a court of competent jurisdiction."]
  -- CA:4986.2@RTC4986.2.197931
  | .cityTaxCA4986_2 =>
    ["All or any portion of uncollected city taxes, penalties or costs shall be canceled on any of the grounds specified in Section 4986. If the city taxes are collected by the county, the procedure outlined in Section 4986 for the cancellation of taxes, penalties or costs shall be followed, except that the consent of the city attorney, in lieu of the consent of the county legal adviser, is necessary before cancellation. If the taxes are collected by the city, the taxes, penalties, or costs shall be canceled by the officer having custody of the records thereof on order of the governing body of the city, with the written consent of the city attorney."]
  -- CA:4986.3@RTC4986.3.199955030
  | .publicForeclosureCA4986_3 =>
    ["All or any portion of any uncollected tax, penalty, or costs, heretofore or hereafter levied, and not heretofore validly canceled, may, on satisfactory proof, be canceled by the auditor on order of the board of supervisors with the written consent of the district attorney if it was levied or charged on property subject to assessment or special taxes for the payment of bonds issued under the Improvement Bond Act of 1915 (Division 10 (commencing with Section 8500) of the Streets and Highways Code) or the Mello-Roos Community Facilities Act of 1982 (Chapter 2.5 (commencing with Section 53311) of Division 2 of Part 1 of Title 5 of the Government Code) where that property was acquired after the lien date by a city on foreclosure proceedings under the Improvement Bond Act of 1915 or the Mello-Roos Community Facilities Act of 1982. If a city is entitled to bring foreclosure proceedings under the Improvement Bond Act of 1915 or the Mello-Roos Community Facilities Act of 1982 against any property and the city acquires the property in any other manner than by foreclosure and the governing body of the city by resolution, covering any number of parcels acquired, declares that the acquisition was in lieu of acquisition under foreclosure proceedings, that acquisition is, for the purposes of this section, an acquisition by foreclosure proceedings under the Improvement Bond Act of 1915 or the Mello-Roos Community Facilities Act of 1982. This section applies regardless of whether the property acquired by the city is impressed with a public trust or is acquired for the purpose of resale. As used in this section, “city” means any city, county, city and county, special district, school district, joint powers authority, or any other municipal corporation, district, or political subdivision of the state."]
  -- CA:4986.4@RTC4986.4.1945323
  | .recommendCA4986_4 =>
    ["Whenever any property has been deeded to the Veterans’ Welfare Board pursuant to Division 4 of the Military and Veterans Code and a petition has been filed with any county or city for the cancellation of taxes pursuant to this article, the district attorney or city attorney, as the case may be, shall investigate the facts stated in the petition, and if he finds them to be true, shall approve the petition and recommend to the legislative body that the taxes described in the petition be canceled."]
  -- CA:4987@RTC4987.1939154
  | .needsComplianceCA4987 =>
    ["No cancellation shall be made of charges on tax exempt property if there has not been compliance with the statutory procedure for claiming the exemption."]
  -- CA:4990@RTC4990.1970129
  | .againCA4990 =>
    ["On discovery that any property is assessed by the same taxing agency more than once for the same year, after payment of all charges justly due on the property the county assessor or the person having custody of the roll shall certify the facts to the board of supervisors. The board of supervisors shall then order the auditor to cancel the other charges and assessments by an entry on the margin of the roll and, if carried there, the delinquent and current roll."]
  -- CA:4990.3@RTC4990.3.1939530
  | .quietLienCA4990_3 =>
    ["An action may be brought at any time against this State or any county or city to quiet title against the lien of any taxes which have been canceled in accordance with this division."]
  -- CA:5012@RTC5012.19511329
  | .enterBoardCA5012 =>
    ["The date and nature of the cancellation shall be entered in the records of the board."]
  -- CA:5013@RTC5013.19511329
  | .sendNoticeCA5013 =>
    ["The board shall transmit a statement of the cancellation to the auditor of the county or city in which the property is located."]
  -- CA:5014@RTC5014.19511329
  | .countyRecordsCA5014 =>
    ["The auditor shall enter the cancellation on the roll of the county or city and shall file and preserve the statement of the cancellation as a public record. The auditor shall make any necessary changes in his account with the tax collector."]
  -- CA:5026@RTC5026.1939154
  | .stateLandCA5026 =>
    ["On application by the State Lands Commission, accompanied by its certificate that no valid patent has ever been issued for the land described in the application and that the land is public land of the State, the board of supervisors shall order the auditor to cancel all assessments for taxes levied on the land. On the making of the order all the assessments and the taxes levied on the assessments are null."]
  -- CA:5027@RTC5027.1939154
  | .deedUnaffectedCA5027 =>
    ["If the land has been deeded to the State for taxes, the cancellation of assessment does not affect the validity of the deed to the State."]
  -- CA:5028@RTC5028.1939154
  | .includedAtAuctionCA5028 =>
    ["This article applies to all public lands sold by the State at public auction which, at the time of the sale, were subject to a lien for taxes."]
  -- CA:5064@RTC5064.1939154
  | .continuesCA5064 =>
    ["A cancellation of assessment under this article does not relieve any person or his successor in interest from paying taxes on the property for the full time he had the possession of the property, no matter in whose name the property was assessed, nor does it give the assessee any rights he would not have had if the assessment had not been canceled."]
  -- CA:5071@RTC5071.195569
  | .lieuCA5071 =>
    ["On petition of the State Lands Commission, the board of supervisors, at its first meeting after receipt of the petition, shall order the cancellation of all liens for taxes on any sixteenth or thirty-sixth section, or legal subdivision thereof, which, subsequent to March 24, 1909, is used as the base for lieu selections."]
  -- CA:5072@RTC5072.195569
  | .commissionProofCA5072 =>
    ["A certificate from the State Lands Commission certifying that any sixteenth or thirty-sixth section is to be used as the base for lieu selections is authority for the action of the board of supervisors in ordering the cancellation of liens for taxes on such lands."]
  -- CA:5083@RTC5083.197931
  | .toPriceCA5083 =>
    ["If exempt property is acquired either by negotiated purchase or eminent domain any lien on the property for ad valorem taxes is extinguished as a matter of law upon the acquisition of the property, and the lien immediately transfers and attaches to the proceeds constituting the purchase price or award."]
  -- CA:5085@RTC5085.197931
  | .noFiscalTaxCA5085 =>
    ["If exempt property is acquired by negotiated purchase, gift, devise, or eminent domain after the lien date but prior to the commencement of the fiscal year for which taxes are a lien on the property, the amount of the taxes for that fiscal year shall be canceled and are not collectible from either the person from whom the property was acquired or the public entity that acquired the property."]
  -- CA:5087@RTC5087.197931
  | .collectFromTransferorCA5087 =>
    ["The board of supervisors of a county may provide that all unpaid taxes, penalties, and costs and the allocable portion of current taxes, penalties, and costs computed in accordance with this article shall not be paid through escrow at the close of escrow or from the award in eminent domain, but shall be transferred to the unsecured roll pursuant to Section 5090 and are collectible from the person from whom the property was acquired."]
  -- CA:5089@RTC5089.199153246
  | .minorCA5089 =>
    ["The board of supervisors of a county may prescribe that, where the amount of unpaid taxes, penalties, and costs to be transferred to the unsecured roll pursuant to this article is less than twenty dollars ($20) with respect to a given fiscal year, the unpaid taxes, penalties, and costs shall be canceled rather than transferred to the unsecured roll."]
  -- CA:721@RTC721.1976877
  | .annualCA721 =>
    ["The board shall annually value and assess all of the taxable property within the state that is to be assessed by it pursuant to Section 19 of Article XIII of the Constitution and any legislative authorization thereunder."]
  -- CA:722@RTC722.1986145710
  | .stateValueCA722 =>
    ["State-assessed property shall be assessed at its fair market value or full value as of 12:01 a.m. on the first day of January. The board shall annually prepare an assessment roll of the assessments made by it for transmittal to county auditors and city auditors as hereinafter provided in this chapter."]
  -- CA:723@RTC723.19836941
  | .unitElectionCA723 =>
    ["The board may use the principle of unit valuation in valuing properties of an assessee that are operated as a unit in a primary function of the assessee. When so valued, those properties are known as “unitary property.” Property of an assessee not valued through the use of the principle of unit valuation are known as “nonunitary property.” When valuing nonunitary property, the board shall consider current market value information of comparable properties provided by the assessor just prior to the reappraisal by the board of that property."]
  -- CA:724@RTC724.1976877
  | .businessDayCA724 =>
    ["Whenever any act is required or allowed to be done on or before a date specified in this chapter and that day is a Saturday, Sunday or holiday, the act may be performed timely during the next following business day."]
  -- CA:725@RTC725.1976877
  | .phoneCA725 =>
    ["The failure to receive any notice required to be given by the board or the failure of the board to complete any action by a date specified under this chapter, shall not affect the validity of an assessment or the validity of any taxes levied pursuant thereto. When any notice given by the board pursuant to this chapter provides for a time period of less than 10 days, the notice shall also be communicated by telephone on the day the notice is dated."]
  -- CA:741@RTC741.1976877
  | .requiredPetitionCA741 =>
    ["A petition for reassessment of unitary or nonunitary property shall be in writing and shall state the specific grounds upon which it is claimed a correction or adjustment of the assessment is founded. The petition shall be delivered to the board at its headquarters office in Sacramento."]
  -- CA:742@RTC742.19888211
  | .leadCA742 =>
    ["Upon receipt of a timely petition for reassessment, the board shall set a time and place within the state for hearing on the petition. Notice thereof shall be mailed to the assessee at its address as shown in the records of the board, not less than 10 working days in advance of the date of the hearing."]
  -- CA:743@RTC743.198126120.5
  | .deliberationsCA743 =>
    ["The hearing may be continued by the board for good cause. The hearing shall be open to the public, except that upon conclusion of the taking of evidence the board may deliberate in private with the aid of its staff in reaching a conclusion. Upon written request, the board shall make a full record of the hearing and furnish the petitioner with a transcript thereof at the petitioner’s expense."]
  -- CA:748@RTC748.200064710
  | .allocationHearingCA748 =>
    ["Upon receipt of a timely petition for correction of an allocated assessment, the board shall set a time and place within the state for hearing on the petition. Notice thereof shall be mailed to the assessee at its address as shown on the records of the board not less than 10 working days in advance of the date of the hearing."]
  -- CA:749@RTC749.20017444
  | .decisionCA749 =>
    ["Section 743 shall be applicable to hearings on petitions for correction of an allocated assessment and the board shall notify the petitioner of its decision by mail. The decision shall include written findings and conclusions of the board if requested at or prior to the commencement of the hearing. Decisions of the board on petitions for correction of an allocated assessment shall be completed on or before December 31."]
  -- CA:758@RTC758.200064712
  | .correctAfterRollCA758 =>
    ["If the board roll has been transmitted to the local auditors, the board may make an assessment of escaped property or a roll correction. At least 30 days prior to transmitting a statement of assessment of escaped property or making a roll correction, the board shall notify the assessee whose property’s full value has increased as a result of an escape assessment or roll correction of the assessed value of that property as it shall appear on the corrected roll. The notice shall be mailed to the assessee at its address shown in the records of the board. The notice shall advise the assessee of the date by which and the place where a petition for reassessment may be filed. The date for filing the petition shall not be less than 50 days from the date of the mailing of the notice of value. The provisions of Sections 741 to 744, inclusive, shall be applicable to petitions and hearings pursuant to this section except for the dates prescribed for decisions of the board."]
  -- CA:827@RTC827.1939154
  | .specificAnswerCA827 =>
    ["The statement shall show specifically any information required by the board in order to assess State assessed property."]
  -- CA:828@RTC828.1979516
  | .makeAvailableCA828 =>
    ["Any person with knowledge or records pertinent to the appraisal of state-assessed property shall make them available to the board on request. The person shall make available at his principal place of business, principal location, or principal address in California, or at a place mutually agreeable to the board and the person, a true copy of business records relevant to the amount, cost, and value of all property that he owns, claims, possesses, or controls within the state."]
  -- CA:831@RTC831.1939154
  | .demandFromAssessorCA831 =>
    ["On forms and at times prescribed by the board, it may require the assessor of any county or city to report any information in his possession concerning the value of State assessed property."]
  -- CA:832@RTC832.1939154
  | .assistanceCA832 =>
    ["The board may call on any State department, board, bureau, or commission for any assistance it can render."]
  -- CA:834@RTC834.19985833
  | .retentionCA834 =>
    ["The board may destroy any documents containing information obtained from taxpayers when six years have elapsed since the lien date for the taxes for which that information was obtained. Those documents may be destroyed when three years have elapsed since the lien date if the documents have been microfilmed, microfiched, imaged, or otherwise preserved on a medium that provides access to the documents."]
  -- CA:861@RTC861.1977147
  | .escapedLienCA861 =>
    ["If any property subject to assessment by the board pursuant to Section 19 of Article XIII of the Constitution escapes assessment, the board shall assess it in accordance with Section 864 at its value on the lien date of the year in which it escaped assessment."]
  -- CA:865@RTC865.1977147
  | .misallocationCA865 =>
    ["When the value of a state assessee’s unitary property that lies in more than one tax-rate area has been underallocated to one or more tax-rate areas and overallocated by a like amount to one or more other tax-rate areas for any reason, the misallocation shall be corrected by the board either by orders directing local auditors to amend the rolls for the fiscal year in which the misallocation is discovered or by changes on the board rolls for the fiscal year succeeding discovery."]
  -- CA:868@RTC868.1983128118
  | .consentCA868 =>
    ["If, before the expiration of the time prescribed in Section 866 for making an escape assessment, the taxpayer has consented in writing to allow an assessment after that time, the assessment may be made by the board at any time prior to the expiration of the period agreed upon. The period may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
end TaxLaw.SingleDecisionsRecordedPropertyReliefLaw
