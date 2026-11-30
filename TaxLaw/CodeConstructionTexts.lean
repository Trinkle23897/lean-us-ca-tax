import TaxLaw.SixMonthsToReport
namespace TaxLaw.CodeConstructionLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | actTitle
  | existingProvision
  | officeAtCommencement
  | pendingProceeding
  | generalProvisions
  | codeHeadings
  | deputyMayAct
  | incorporatedLaw
  | informality
  | ordinaryMail
  | unseveredRemainder
  | codeCommencement
  | chooseCounty
  | sisterState
  | sueAcrossStates
  | certifiedMail
  | writtenRecord
  | sectionReference
  | tenseScope
  | genderScope
  | stateSpouse
  | numberScope
  | cityScope
  | countyScope
  | modalVerb
  | affirmedOath
  | signedMark
  | civilPerson
  | stateController
  | localAuditor
  | propertyAssessee
  | partnershipScope
  | resolvingConflict
  | underOldTitle
  | federalDepositary
  | landRedemption
  | medicalMaterial
  | mistakenPayment
  | specialPopulation
  | internetAndNewspaper
  | readjustedCharge
  | agencyRole
  | transferredJob
  | boardPrecedent
  | newExpenditure
  | consolidateAdministration
  | originalFilm840
  | originalFilm841
  | filmAndDiversity
  | historicCredits
  | replacementReturns
  | oldElection
  | deceasedAmendment
  | stateElectionBars
  | refundCodeDate
  | assessmentCodeDate
  | actualJointDate
  | largerJointBill
  | formerSeparate
  | federalFamily
  | stateFamily
  | commonYearEnd
  | commonLiability
  | innocentFederal
  | innocentState
  | partnerGroup
  | directorGroup
  | serviceGroup
  | stateIdNumber
  | reportIncome
  | omitComputedTax
  | reportSelfEmployment
  | executorReports
  | annualGifts
  | stateIncomeReport
  | reportForPrincipal
  | reportDecedent
  | reportIncapacity
  | exemptTrustReturn
  | severalFiduciaries
  | responsibilitiesOfFiduciary
  | charitiesOnSchedule
  | lowCostCoverage
  | annualOrganQuestion
  | registryDisclosure
  | withholdingReturns
  | documentTimes
  | incomeTimes
  | transferCutoff
  | extensionGranted
  | payAtFiling
  | firstBusinessDay
  | californiaYearEnd
  | californiaExtension
  | combatPeriod
  | stateAdoptsCombat
  | stateAbroad
  | federalDisaster
  | stateDisaster
  | federalMedium
  | stateMedium
  | businessMedium
  | signingOptions
  | corporateSigner
  | partnershipSigner
  | nameOnDocument
  | verification6065
  | verifiedState
  | electronicState
  | compulsoryDisclosure
  | electronicUnderChapter9
  | requiredRecords
  | officerPrepares
  | requestedPeriod
  | registrationOfPreparers
  | preparerRetains
  | stateRetains
  | federalFractions
  | stateFractions
  | recordedAssessment
  | changesToReport
  | timelyFederalChange
  | lateFederalChange
  | refundAfterChange
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:1@RTC1.1939154
  | .actTitle =>
    ["This act shall be known as the Revenue and Taxation Code."]
  -- CA:2@RTC2.1939154
  | .existingProvision =>
    ["The provisions of this code in so far as they are substantially the same as existing statutory provisions relating to the same subject matter shall be construed as restatements and continuations, and not as new enactments."]
  -- CA:3@RTC3.1939154
  | .officeAtCommencement =>
    ["All persons who, at the time this code goes into effect, hold office under any of the acts repealed by this code, which offices are continued by this code, continue to hold them according to their former tenure."]
  -- CA:4@RTC4.1939154
  | .pendingProceeding =>
    ["Any action or proceeding commenced before this code takes effect, or any right accrued, is not affected by this code, but all procedure taken shall conform to the provisions of this code as far as possible."]
  -- CA:5@RTC5.1939154
  | .generalProvisions =>
    ["Unless the context otherwise requires, the general provisions hereinafter set forth govern the construction of this code."]
  -- CA:6@RTC6.1939154
  | .codeHeadings =>
    ["Division, part, chapter, article, and section headings do not in any manner affect the scope, meaning, or intent of the provisions of this code."]
  -- CA:7@RTC7.1943874
  | .deputyMayAct =>
    ["Whenever a power is granted to, or a duty imposed on, any person or board by any provision of this code, it may be exercised or performed by any deputy or person authorized by the person or board to whom the power is granted or on whom the duty is imposed, unless it is expressly provided that the power or duty shall be exercised or performed only by the person or board to whom the power is granted or on whom the duty is imposed."]
  -- CA:9@RTC9.1939154
  | .incorporatedLaw =>
    ["Whenever any reference is made to any portion of this code or of any other law, the reference applies to all amendments and additions thereto now or hereafter made."]
  -- CA:24@RTC24.1939154
  | .informality =>
    ["No act in all the proceedings for raising revenue by taxation is illegal on account of informality or because not completed within the required time."]
  -- CA:25@RTC25.1939154
  | .ordinaryMail =>
    ["Unless expressly otherwise provided, any notice required to be given to any person by any provision of this code may be given in the manner prescribed in the Code of Civil Procedure for service by mail."]
  -- CA:26@RTC26.1939154
  | .unseveredRemainder =>
    ["If any provision of this code, or its application to any person or circumstance, is held invalid, the remainder of the code, or the application of the provision to other persons or circumstances, is not affected."]
  -- CA:27@RTC27.1939154
  | .codeCommencement =>
    ["This code, and any amendment hereto made by any statute enacted at the fifty-third session of the Legislature, takes effect on February 1, 1941."]
  -- CA:29@RTC29.1951655
  | .chooseCounty =>
    ["Whenever any official is authorized to commence an action for the violation of any law relating to revenue or to compel the specific performance of such a law, he may designate the county in which the action shall be commenced and prosecuted, unless otherwise provided by law."]
  -- CA:30@RTC30.19511381
  | .sisterState =>
    ["The courts of this State shall recognize and enforce liabilities for taxes lawfully imposed by any other state, or the political subdivisions thereof, which extends a like comity to this State."]
  -- CA:31@RTC31.1953569
  | .sueAcrossStates =>
    ["The Attorney General or an appropriate official of any political subdivision of this State may bring suits in the courts of other states to collect taxes legally due this State or any political subdivision thereof. The officials of other states which extend a like comity to this State are empowered to sue for the collection of such taxes in the courts of this State. A certificate by the Secretary of State under the Great Seal of the State that such officers have authority to collect the tax is conclusive evidence of such authority. This section does not apply to Parts 8 and 9 of Division 2."]
  -- CA:36@RTC36.1970287
  | .certifiedMail =>
    ["Whenever any notice or other communication is required by this code to be mailed by registered mail, the mailing of such notice or other communication by certified mail shall be deemed to be sufficient compliance with the requirements of law."]
  -- CA:8@RTC8.1939154
  | .writtenRecord =>
    ["Writing includes any form of recorded message capable of comprehension by ordinary visual means. Whenever any notice, report, petition, permit, statement, or record is required by this code, it shall be made in writing in the English language."]
  -- CA:10@RTC10.1939154
  | .sectionReference =>
    ["“Section” means a section of this code unless some other statute is specifically mentioned and “subdivision” means a subdivision of the section in which that term occurs unless some other section is expressly mentioned."]
  -- CA:11@RTC11.1939154
  | .tenseScope =>
    ["The present tense includes the past and future tenses; and the future, the present."]
  -- CA:12@RTC12.1939154
  | .genderScope =>
    ["The masculine gender includes the feminine and neuter."]
  -- CA:12.2@RTC12.2.20165094
  | .stateSpouse =>
    ["“Spouse” includes “registered domestic partner,” as required by Section 297.5 of the Family Code."]
  -- CA:13@RTC13.1939154
  | .numberScope =>
    ["The singular number includes the plural, and the plural the singular."]
  -- CA:14@RTC14.1939154
  | .cityScope =>
    ["“City” includes incorporated city, city and county, municipal corporation, municipality, town, and incorporated town."]
  -- CA:15@RTC15.1939154
  | .countyScope =>
    ["“County” includes city and county."]
  -- CA:16@RTC16.1939154
  | .modalVerb =>
    ["“Shall” is mandatory and “may” is permissive."]
  -- CA:17@RTC17.1957323
  | .affirmedOath =>
    ["“Oath” includes affirmation and written declarations signed under the penalties of perjury."]
  -- CA:18@RTC18.1939154
  | .signedMark =>
    ["“Signature” or “subscription” includes mark. Such mark shall be made as required in the Civil Code."]
  -- CA:19@RTC19.199567910
  | .civilPerson =>
    ["“Person” includes any person, firm, partnership, general partner of a partnership, limited liability company, registered limited liability partnership, foreign limited liability partnership, association, corporation, company, syndicate, estate, trust, business trust, or organization of any kind. As used in Division 2 (commencing with Section 6001), “person” shall include, in addition to the items of definition contained in the first sentence, trustee, trustee in bankruptcy, receiver, executor, administrator, or assignee."]
  -- CA:21@RTC21.1939154
  | .stateController =>
    ["“Controller” means the State Controller."]
  -- CA:22@RTC22.1939154
  | .localAuditor =>
    ["“Auditor” of a city or county means the chief accounting officer, by whatever title he may be known."]
  -- CA:23@RTC23.1939154
  | .propertyAssessee =>
    ["“Assessee” means the person to whom property or a tax is assessed."]
  -- CA:28.5@RTC28.5.199567911
  | .partnershipScope =>
    ["As used in Division 1 of this code, “partnership” shall include limited liability company, registered limited liability partnership, and foreign limited liability partnership, except where the context or the specific provisions of this division otherwise require."]
  -- US:7852
  | .resolvingConflict =>
    ["If any provision of this title, or the application thereof to any person or circumstances, is held invalid, the remainder of the title, and the application of such provision to other persons or circumstances, shall not be affected thereby.",
     "Any reference in any other law of the United States or in any Executive order to any provision of the Internal Revenue Code of 1939 shall, where not otherwise distinctly expressed or manifestly incompatible with the intent thereof, be deemed also to refer to the corresponding provision of this title.",
     "Except as otherwise distinctly expressed or manifestly intended, the same item (whether of income, deduction, credit, or otherwise) shall not be taken into account both in computing a tax under subtitle A of this title and a tax under chapter 1 or 2 of the Internal Revenue Code of 1939.",
     "For purposes of determining the relationship between a provision of a treaty and any law of the United States affecting revenue, neither the treaty nor the law shall have preferential status by reason of its being a treaty or law.",
     "No provision of this title (as in effect without regard to any amendment thereto enacted after August 16, 1954 ) shall apply in any case where its application would be contrary to any treaty obligation of the United States in effect on August 16, 1954 .",
     "The provisions of subsections (d)(2), (3), and (4), and (g) of section 552a of title 5 , United States Code, shall not be applied, directly or indirectly, to the determination of the existence or possible existence of liability (or the amount thereof) of any person for any tax, penalty, interest, fine, forfeiture, or other imposition or offense to which the provisions of this title apply."]
  -- US:7807
  | .underOldTitle =>
    ["Until regulations are promulgated under any provision of this title which depends for its application upon the promulgation of regulations (or which is to be applied in such manner as may be prescribed by regulations) all instructions, rules or regulations which are in effect immediately prior to the enactment of this title shall, to the extent such instructions, rules, or regulations could be prescribed as regulations under authority of such provision, be applied as if promulgated as regulations under such provision.",
     "Any provision of this title which refers to the application of any portion of this title to a prior period (or which depends upon the application to a prior period of any portion of this title) shall, when appropriate and consistent with the purpose of such provision, be deemed to refer to (or depend upon the application of) the corresponding provision of the Internal Revenue Code of 1939 or of such other internal revenue laws as were applicable to the prior period.",
     "If an election or other act under the provisions of the Internal Revenue Code of 1939 would, if this title had not been enacted, be given effect for a period subsequent to the date of enactment of this title, and if corresponding provisions are contained in this title, such election or other act shall be given effect under the corresponding provisions of this title."]
  -- US:7808
  | .federalDepositary =>
    ["The Secretary is authorized to designate one or more depositaries in each State for the deposit and safe-keeping of the money collected by virtue of the internal revenue laws; and the receipt of the proper officer of such depositary to the proper officer or employee of the Treasury Department for the money deposited by him shall be a sufficient voucher for such Treasury officer or employee in the settlement of his accounts."]
  -- US:7810
  | .landRedemption =>
    ["There is established a revolving fund, under the control of the Secretary, which shall be available without fiscal year limitation for all expenses necessary for the redemption (by the Secretary) of real property as provided in section 7425(d) and section 2410 of title 28 of the United States Code. There are authorized to be appropriated from time to time such sums (not to exceed $10,000,000 in the aggregate) as may be necessary to carry out the purposes of this section.",
     "The fund shall be reimbursed from the proceeds of a subsequent sale of real property redeemed by the United States in an amount equal to the amount expended out of such fund for such redemption.",
     "The Secretary shall maintain an adequate system of accounts for such fund and prepare annual reports on the basis of such accounts."]
  -- CA:33@RTC33.1965930
  | .medicalMaterial =>
    ["Human whole blood, plasma, blood products, and blood derivatives, or any human body parts held in a bank for medical purposes, shall be exempt from taxation for any purpose."]
  -- CA:34@RTC34.19692
  | .mistakenPayment =>
    ["Whenever an amount of money paid by a person to the state or any of its agencies includes a sum which can be identified as in fact intended as payment of a locally administered tax which should have been paid directly to a city, city and county, county or district within the state, the state or its agency may pay the amount to the local government entitled thereto and notify the payor of its action. This procedure, however, shall not be followed by the state or any of its agencies unless the governing body of the local government concerned has, by resolution, agreed with respect to such payments that a timely payment received by the state or its agency will be regarded as a timely payment to the local government concerned, and that it will process all claims with respect to such payment in the same manner as though the payment had been made to it in the first instance."]
  -- CA:35@RTC35.19874401
  | .specialPopulation =>
    ["Commencing with its January 1, 1985, population base and continuing until the date of certification of the 1990 Federal Census, the population to be used by the Controller and by all other state and county agencies for all purposes of allocation and distribution of grant funds and subventions, including, without limitation, the annual allocation from the Public Library Fund and from the Motor Vehicle License Fee Account in the Transportation Tax Fund, for any general law city located in a county of the 11th class, which city’s population as of January 1, 1985, was 38,925 based upon an estimate validated by the Department of Finance, shall be 38,925, adjusted annually, commencing January 1, 1986, by the percentage of population growth of the State of California as a whole."]
  -- CA:36.5@RTC36.5.20173361
  | .internetAndNewspaper =>
    ["(a) Whenever this code requires the tax collector to publish a notice in a newspaper, the tax collector shall also provide notice on the tax collector’s regularly maintained Internet Web site.",
     "(b) Any notice provided on the tax collector’s Internet Web site pursuant to this section shall be available for at least the same amount of time as the notice is required to be published in a newspaper.",
     "(c) The notice required pursuant to subdivision (a) shall be provided using either of the following methods:",
     "(1) By posting a copy of the newspaper containing the notice in a format that is downloaded in PDF format.",
     "(2) By providing a link to the Internet Web site of the newspaper containing the notice.",
     "(d) For purposes of this section, “newspaper” means a newspaper of general circulation."]
  -- CA:37@RTC37.19812423
  | .readjustedCharge =>
    ["Notwithstanding any other provision of law, all interest and penalties owing due to late payment of supplemental unsecured property tax levies shall be canceled, if such payment is made by December 31, 1981.",
     "Notwithstanding any other provision of law, all interest and penalties owing on the readjusted amount of any other tax resulting from supplemental unsecured property tax levies shall be canceled, if the payment of such readjusted tax is made by December 31, 1981.",
     "As used in this section, “supplemental unsecured property tax levies” shall mean that amount of property tax levied by any city, county, city and county, and special district which is attributable to that portion of the property tax rate levied on the unsecured roll for the 1978–79 tax year, less the rate for voter-approved indebtedness, which is in excess of four dollars ($4) per one hundred dollars ($100) of assessed value.",
     "As used in this section, “the readjusted amount of any other tax resulting from supplemental unsecured property tax levies” shall mean the difference in any other tax levy between the amount that would have been levied had Article XIIIA applied to the 1978–79 unsecured property tax roll and the amount levied using the 1977–78 secured roll property tax rate."]
  -- CA:20@RTC20.20171615
  | .agencyRole =>
    ["(a) Except as otherwise provided in subdivisions (b) and (c), and notwithstanding any other law, “board” means the California Department of Tax and Fee Administration.",
     "(b) Unless the context requires otherwise, as used in this code or any other code, “board,” with respect to an appeal, means the Office of Tax Appeals if the authority to handle appeals has been transferred from the State Board of Equalization to the Office of Tax Appeals pursuant to Part 9.5 (commencing with Section 15670) of Division 3 of Title 2 of the Government Code.",
     "(c) Unless the context requires otherwise, as used in this code or any other code, “board” means the State Board of Equalization where the State Board of Equalization has retained authority pursuant to subdivision (b) or (c) of Section 15600.",
     "(d) This section shall become operative on July 1, 2017."]
  -- CA:20.5@RTC20.5.201725216
  | .transferredJob =>
    ["(a) Unless the context requires otherwise, as used in this code or any other code, “board, itself” or “State Board of Equalization meeting as a public body” means the California Department of Tax and Fee Administration for those duties, powers, and responsibilities transferred to the California Department of Tax and Fee Administration pursuant to Section 15570.22 of the Government Code.",
     "(b) Unless the context requires otherwise, as used in this code or any other code, “executive director” or “executive officer of the board” means the director of the California Department of Tax and Fee Administration for those duties, powers, and responsibilities transferred to the California Department of Tax and Fee Administration pursuant to Section 15570.22 of the Government Code."]
  -- CA:40@RTC40.20127881
  | .boardPrecedent =>
    ["(a) (1) The board shall publish on its Internet Web site a written formal opinion, a written memorandum opinion, or a written summary decision for each decision of the board in which the amount in controversy is five hundred thousand dollars ($500,000) or more, within 120 days of the date upon which the board rendered its decision.",
     "(2) A decision of the board shall not include consent calendar actions taken by the board.",
     "(b) Each formal opinion, memorandum opinion, and summary decision as described in subdivision (a) shall include all of the following:",
     "(1) Findings of fact.",
     "(2) The legal issue or issues presented.",
     "(3) Applicable law.",
     "(4) Analysis.",
     "(5) Disposition.",
     "(6) Names of adopting board members.",
     "(c) (1) A board member may submit a dissenting opinion setting forth his or her rationale for disagreeing with the memorandum opinion or formal opinion.",
     "(2) A board member may submit a concurring opinion setting forth the board member’s rationale for agreeing with the result reached in the memorandum opinion or formal opinion, if different than the rationale set forth in the memorandum opinion or formal opinion.",
     "(3) A dissenting opinion and a concurring opinion shall be published in the same manner as prescribed in subdivision (a) for a formal opinion or memorandum opinion.",
     "(d) A formal opinion or memorandum opinion adopted by the board may be cited as precedent in any matter or proceeding before the board, unless the opinion has been depublished, overruled, or superseded. A summary decision may not be cited as precedent in any matter or proceeding before the board."]
  -- CA:41@RTC41.20241241
  | .newExpenditure =>
    ["(a) (1) Notwithstanding any other law, and except as provided in paragraph (2), any bill, introduced on or after January 1, 2020, that would authorize a new tax expenditure under Part 10 (commencing with Section 17001) of Division 2, Part 11 (commencing with Section 23001) of Division 2, or both, or that would authorize an exemption from the taxes imposed by Part 1 (commencing with Section 6001) of Division 2, shall contain all of the following:",
     "(A) Specific goals, purposes, and objectives that the tax expenditure will achieve.",
     "(B) Detailed performance indicators for the Legislature to use when measuring whether the tax expenditure meets the goals, purposes, and objectives stated in the bill.",
     "(C) Data collection requirements to enable the Legislature to determine whether the tax expenditure is meeting, failing to meet, or exceeding those specific goals, purposes, and objectives. The requirements shall include the specific data and baseline measurements to be collected and remitted in each year the tax expenditure is in effect, in order for the Legislature to measure the change in performance indicators, and the specific taxpayers, state agencies, or other entities required to collect and remit data.",
     "(2) A bill that would authorize a new tax expenditure that is a gross income exclusion shall be exempt from including the information in subparagraphs (B) and (C) of paragraph (1), if the Legislature determines there is no available data to collect and report.",
     "(b) For purposes of this section, “tax expenditure” means a credit, deduction, exclusion, exemption, or any other tax benefit as provided for by the state.",
     "(c) Taxpayer information collected pursuant to this section is subject to Sections 7056.5 and 19542."]
  -- CA:38@RTC38.20035691
  | .consolidateAdministration =>
    ["(a) The Legislative Analyst shall submit a report to the Legislature regarding the possible consolidation of the remittance processing and cashiering functions and the mail processing operations, of the Franchise Tax Board, the State Board of Equalization, and the Employment Development Department.",
     "(b) The Franchise Tax Board, the State Board of Equalization, and the Employment Development Department shall provide the Legislative Analyst all data and information that the Legislative Analyst identifies as necessary for completing the report and shall assist the Legislative Analyst in the preparation of the report. The information provided to the Legislative Analyst shall include, but not be limited to, an evaluation of the short- and long-term fiscal and budgetary advantages and disadvantages that would result from the proposed consolidation of the remittance processing and cashiering functions and the mail processing functions of, the Franchise Tax Board, the State Board of Equalization, and the Employment Development Department. Any data and information requested by the Legislative Analyst shall be submitted on or before July 1, 2004.",
     "(c) The purpose of the report required by this section is to determine, to the extent possible and based on available information and reasonable assumptions, if there are any benefits to the consolidation of the management and control of these operations based on all of the following criteria:",
     "(1) The elimination of duplicative functions and fragmented responsibilities.",
     "(2) Increased operational efficiencies due to the use of improved technologies and economies of scale.",
     "(3) Additional interest earnings for the state.",
     "(d) For purposes of this section, “remittance processing and cashiering” means receiving, batching, balancing, and depositing remittances.",
     "(e) The Legislative Analyst shall provide to the Legislature its report and any recommendations and considerations with regard to the possible consolidation of these functions by November 1, 2004."]
  -- CA:38.7@RTC38.7.20128401
  | .originalFilm840 =>
    ["(a) On or before January 1, 2016, the Legislative Analyst’s Office shall provide to the Assembly Committee on Revenue and Taxation, the Senate Committee on Governance and Finance, and the public a report evaluating the economic effects and administration of the tax credits allowed pursuant to Sections 6902.5, 17053.85, and 23685. In researching the reports, the Legislative Analyst’s Office may do all of the following:",
     "(1) Request and receive all information provided to the California Film Commission pursuant to subdivision (g) of Sections 17053.85 and 23685.",
     "(2) Request and receive all information provided to the Franchise Tax Board relating to the sale or assignment of credits pursuant to subdivision (c) of Sections 17053.85 and 23685.",
     "(3) Request and receive all information provided to the board pursuant to subdivisions (c) and (g) of Section 6902.5.",
     "(b) The California Film Commission, the board, the Franchise Tax Board, the Employment Development Department, and all other relevant state agencies shall provide additional information, as specified by the Legislative Analyst’s Office, as needed to research the reports required by this section.",
     "(c) (1) The information received by the Legislative Analyst’s Office pursuant to this section shall be considered confidential taxpayer information subject to Sections 7056, 7056.5, and 19542 of this code and Section 1094 of the Unemployment Insurance Code, and shall be subject to the appropriate confidentiality requirements of the participating state agency.",
     "(2) The Legislative Analyst’s Office may publish statistics in conjunction with the reports required by this section that are derived from information provided to the Legislative Analyst’s Office pursuant to this section if the published statistics are classified to prevent the identification of particular taxpayers, reports, and tax returns and the publication of the percentage of dividends paid by a corporation that is deductible by the recipient under Part 11 (commencing with Section 23001) of Division 2."]
  -- CA:38.7@RTC38.7.20128411
  | .originalFilm841 =>
    ["(a) On or before January 1, 2016, the Legislative Analyst’s Office shall provide to the Assembly Committee on Revenue and Taxation, the Senate Committee on Governance and Finance, and the public a report evaluating the economic effects and administration of the tax credits allowed pursuant to Sections 6902.5, 17053.85, and 23685. In researching the reports, the Legislative Analyst’s Office may do all of the following:",
     "(1) Request and receive all information provided to the California Film Commission pursuant to subdivision (g) of Sections 17053.85 and 23685.",
     "(2) Request and receive all information provided to the Franchise Tax Board relating to the sale or assignment of credits pursuant to subdivision (c) of Sections 17053.85 and 23685.",
     "(3) Request and receive all information provided to the board pursuant to subdivisions (c) and (g) of Section 6902.5.",
     "(b) The California Film Commission, the board, the Franchise Tax Board, the Employment Development Department, and all other relevant state agencies shall provide additional information, as specified by the Legislative Analyst’s Office, as needed to research the reports required by this section.",
     "(c) (1) The information received by the Legislative Analyst’s Office pursuant to this section shall be considered confidential taxpayer information subject to Sections 7056, 7056.5, and 19542 of this code and Section 1094 of the Unemployment Insurance Code, and shall be subject to the appropriate confidentiality requirements of the participating state agency.",
     "(2) The Legislative Analyst’s Office may publish statistics in conjunction with the reports required by this section that are derived from information provided to the Legislative Analyst’s Office pursuant to this section if the published statistics are classified to prevent the identification of particular taxpayers, reports, and tax returns and the publication of the percentage of dividends paid by a corporation that is deductible by the recipient under Part 11 (commencing with Section 23001) of Division 2."]
  -- CA:38.9@RTC38.9.20211141
  | .filmAndDiversity =>
    ["(a) On or before May 1, 2023, the Legislative Analyst’s Office shall provide to the Assembly Committee on Revenue and Taxation, the Senate Committee on Governance and Finance, and the public a report evaluating the economic effects and administration of the tax credits allowed pursuant to Sections 6902.5, as amended by Chapter 8 of the Statutes of 2020, 17053.95, 17053.98, 23695, and 23698. In researching the reports, the Legislative Analyst’s Office may do all of the following:",
     "(1) Request and receive all information provided to the California Film Commission pursuant to subdivision (g) of Sections 17053.95, 17053.98, 23695, and 23698.",
     "(2) Request and receive all information provided to the Franchise Tax Board relating to the sale or assignment of credits pursuant to subdivision (c) of Sections 17053.95, 17053.98, 23695, and 23698.",
     "(3) Request and receive all information provided to the California Department of Tax and Fee Administration pursuant to subdivisions (c) and (g) of Section 6902.5, as amended by Chapter 8 of the Statutes of 2020.",
     "(b) On or before May 1, 2025, the Legislative Analyst’s Office shall provide to the Assembly Committee on Revenue and Taxation, the Senate Committee on Governance and Finance, and the public a report that summarizes the workforce diversity information collected by the California Film Commission pursuant to Sections 17053.95, 17053.98, 23695, and 23698 and that evaluates the effectiveness of the tax credits allowed pursuant to Sections 17053.98 and 23698, calculated using any applicable additional credit percentages, for increasing the diversity of the film production workforce. In researching the report, the Legislative Analyst’s Office may request and receive all information provided to the California Film Commission pursuant to subdivision (g) of Sections 17053.95, 17053.98, 23695, and 23698.",
     "(c) Notwithstanding Section 19542, the California Film Commission, the California Department of Tax and Fee Administration, the Franchise Tax Board, the Employment Development Department, and all other relevant state agencies shall provide additional information, as specified by the Legislative Analyst’s Office, as needed to research the reports required by this section.",
     "(d) (1) The information received by the Legislative Analyst’s Office pursuant to this section shall be considered confidential taxpayer information subject to Sections 7056, 7056.5, and 19542 of this code and Section 1094 of the Unemployment Insurance Code, and shall be subject to the appropriate confidentiality requirements of the participating state agency.",
     "(2) The Legislative Analyst’s Office may publish statistics in conjunction with the reports required by this section that are derived from information provided to the Legislative Analyst’s Office pursuant to this section, if the published statistics are classified to prevent the identification of particular taxpayers, reports, and tax returns and the publication of the percentage of dividends paid by a corporation that is deductible by the recipient under Part 11 (commencing with Section 23001) of Division 2."]
  -- CA:38.10@RTC38.10.2021821
  | .historicCredits =>
    ["(a) The Legislative Analyst shall, on an annual basis beginning January 1, 2021, collaborate with the California Tax Credit Allocation Committee and the Office of Historic Preservation to review the effectiveness of the tax credits allowed by Sections 17053.91 and 23691. The review shall include, but is not limited to, an analysis of the demand for the tax credit, the types and uses of projects receiving the tax credit, the jobs created by the use of the tax credits, and the economic impact of the tax credits.",
     "(b) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:18522@RTC18522.201650103
  | .replacementReturns =>
    ["If an individual has filed a separate return for a taxable year for which a joint return could have been made by him or her and his or her spouse under Section 18521, and the time prescribed for filing the return for that taxable year has expired, that individual and his or her spouse may nevertheless make a joint return for that taxable year, provided a joint federal income tax return is made under the provisions of Section 6013(b) of the Internal Revenue Code. A joint return filed by the spouses in that case shall constitute the return of the spouses for that taxable year, and all payments, credits, refunds, or other repayments made or allowed with respect to the separate return of either spouse for that taxable year shall be taken into account in determining the extent to which the tax based upon the joint return has been paid."]
  -- CA:18523@RTC18523.19933126
  | .oldElection =>
    ["If a joint return is made under Section 18522, any election (other than the election to file a separate return) made by either spouse in his or her separate return for the taxable year with respect to the treatment of any income, deduction, or credit of the spouse shall not be changed in the making of the joint return where the election would have been irrevocable if the joint return had not been made."]
  -- CA:18524@RTC18524.19933126
  | .deceasedAmendment =>
    ["If a joint return is made under Section 18522 after the death of either spouse, the return with respect to the decedent may be made only by his or her executor or administrator."]
  -- CA:18526@RTC18526.19933126
  | .stateElectionBars =>
    ["A joint return may not be made under Section 18522 in any of the following situations:",
     "(a) After the expiration of four years from the last date prescribed by law for filing the return for the taxable year (determined without regard to any extension of time granted to either spouse).",
     "(b) After there has been mailed to either spouse, with respect to the taxable year, a notice of deficiency under Section 19033, if the spouse, as to that notice, files a protest under Section 19041 or appeal under Section 19045.",
     "(c) After either spouse has commenced a suit in any court for the recovery of any part of the tax for that taxable year.",
     "(d) After either spouse has entered into a closing agreement under Section 19441 with respect to the taxable year."]
  -- CA:18527@RTC18527.19933126
  | .refundCodeDate =>
    ["For the purposes of Article 1 (commencing with Section 19301) of Chapter 6 (relating to refunds and credits), a joint return made under Section 18522 shall be deemed to have been filed on the last date prescribed for filing the return for the taxable year (determined without regard to any extension of time granted to either spouse)."]
  -- CA:18528@RTC18528.20008637
  | .assessmentCodeDate =>
    ["(a) For the purposes of Sections 19057 to 19067, inclusive (relating to period of limitations upon assessment and collection), and for the purposes of Section 19131 (relating to delinquent returns), a joint return made under Section 18522 shall be deemed to have been filed as follows:",
     "(1) Where both spouses filed separate returns prior to making the joint return, on the date the last separate return was filed (but not earlier than the last date prescribed by this part for filing the return of either spouse).",
     "(2) Where one spouse filed a separate return prior to the making of the joint return, and the other spouse had eight thousand dollars ($8,000) or less of adjusted gross income from all sources and ten thousand dollars ($10,000) or less of gross income from all sources for the taxable year, on the date of the filing of the separate return (but not earlier than the last date prescribed by this part for the filing of the separate return).",
     "(3) Where only one spouse filed a separate return prior to the making of a joint return and the other spouse had an adjusted gross income from all sources in excess of eight thousand dollars ($8,000) or a gross income from all sources in excess of ten thousand dollars ($10,000) for the taxable year, on the date of the filing of the joint return.",
     "(b) For purposes of Article 1 (commencing with Section 19301) of Chapter 6, a joint return made under Section 18522 shall be deemed to have been filed on the later of the last date prescribed by this part for filing the return for the taxable year (determined without regard to any extension of time granted to either spouse) or the date the later timely filed separate return was filed."]
  -- CA:18529@RTC18529.19933126
  | .actualJointDate =>
    ["If a joint return is made under Section 18522, the period of limitations provided in Sections 19057 to 19067, inclusive, on the making of assessments and collecting taxes shall with respect to that return include one year immediately after the date of the filing of the joint return (computed without regard to Section 18528)."]
  -- CA:18530@RTC18530.201650104
  | .largerJointBill =>
    ["Where the amount shown as the tax by the spouses on a joint return made under Section 18522 exceeds the aggregate of the amounts shown as the tax upon the separate return of each spouse, each of the following shall apply:",
     "(a) If any part of the excess is attributable to negligence or intentional disregard of rules and regulations (but without intent to defraud) at the time of the making of the separate return, then 20 percent of the total amount of the excess shall be assessed, collected, and paid, in lieu of the 20-percent addition to the tax provided in subdivision (a) of Section 19164.",
     "(b) If any part of the excess is attributable to fraud with intent to evade tax at the time of the making of the separate return, then 75 percent of the total amount of the excess shall be assessed, collected, and paid, in lieu of the 75-percent addition to the tax provided in subdivision (b) of Section 19164."]
  -- CA:18531@RTC18531.19933126
  | .formerSeparate =>
    ["For the purposes of Chapter 9 (commencing with Section 19701) which relates to criminal penalties in the case of fraudulent returns, the term “return” includes a separate return filed by a spouse with respect to a taxable year for which a joint return is made under Section 18522 after the filing of the separate return."]
  -- US:6013
  | .federalFamily =>
    ["A husband and wife may make a single return jointly of income taxes under subtitle A, even though one of the spouses has neither gross income nor deductions, except as provided below:",
     "no joint return shall be made if either the husband or wife at any time during the taxable year is a nonresident alien;",
     "no joint return shall be made if the husband and wife have different taxable years; except that if such taxable years begin on the same day and end on different days because of the death of either or both, then the joint return may be made with respect to the taxable year of each. The above exception shall not apply if the surviving spouse remarries before the close of his taxable year, nor if the taxable year of either spouse is a fractional part of a year under section 443(a)(1);",
     "in the case of death of one spouse or both spouses the joint return with respect to the decedent may be made only by his executor or administrator; except that in the case of the death of one spouse the joint return may be made by the surviving spouse with respect to both himself and the decedent if no return for the taxable year has been made by the decedent, no executor or administrator has been appointed, and no executor or administrator is appointed before the last day prescribed by law for filing the return of the surviving spouse. If an executor or administrator of the decedent is appointed after the making of the joint return by the surviving spouse, the executor or administrator may disaffirm such joint return by making, within 1 year after the last day prescribed by law for filing the return of the surviving spouse, a separate return for the taxable year of the decedent with respect to which the joint return was made, in which case the return made by the survivor shall constitute his separate return.",
     "Except as provided in paragraph (2), if an individual has filed a separate return for a taxable year for which a joint return could have been made by him and his spouse under subsection (a) and the time prescribed by law for filing the return for such taxable year has expired, such individual and his spouse may nevertheless make a joint return for such taxable year. A joint return filed by the husband and wife under this subsection shall constitute the return of the husband and wife for such taxable year, and all payments, credits, refunds, or other repayments made or allowed with respect to the separate return of either spouse for such taxable year shall be taken into account in determining the extent to which the tax based upon the joint return has been paid. If a joint return is made under this subsection, any election (other than the election to file a separate return) made by either spouse in his separate return for such taxable year with respect to the treatment of any income, deduction, or credit of such spouse shall not be changed in the making of the joint return where such election would have been irrevocable if the joint return had not been made. If a joint return is made under this subsection after the death of either spouse, such return with respect to the decedent can be made only by his executor or administrator.",
     "The election provided for in paragraph (1) may not be made—",
     "after the expiration of 3 years from the last date prescribed by law for filing the return for such taxable year (determined without regard to any extension of time granted to either spouse); or",
     "after there has been mailed to either spouse, with respect to such taxable year, a notice of deficiency under section 6212, if the spouse, as to such notice, files a petition with the Tax Court within the time prescribed in section 6213; or",
     "after either spouse has commenced a suit in any court for the recovery of any part of the tax for such taxable year; or",
     "after either spouse has entered into a closing agreement under section 7121 with respect to such taxable year, or after any civil or criminal case arising against either spouse with respect to such taxable year has been compromised under section 7122.",
     "For purposes of section 6501 (relating to periods of limitations on assessment and collection), and for purposes of section 6651 (relating to delinquent returns), a joint return made under this subsection shall be deemed to have been filed—",
     "Where both spouses filed separate returns prior to making the joint return—on the date the last separate return was filed (but not earlier than the last date prescribed by law for filing the return of either spouse);",
     "Where only one spouse filed a separate return prior to the making of the joint return, and the other spouse had less than the exemption amount of gross income for such taxable year—on the date of the filing of such separate return (but not earlier than the last date prescribed by law for the filing of such separate return); or",
     "Where only one spouse filed a separate return prior to the making of the joint return, and the other spouse had gross income of the exemption amount or more for such taxable year—on the date of the filing of such joint return.",
     "For purposes of this subparagraph, the term “exemption amount” has the meaning given to such term by section 151(d). For purposes of clauses (ii) and (iii), if the spouse whose gross income is being compared to the exemption amount is 65 or over, such clauses shall be applied by substituting “the sum of the exemption amount and the additional standard deduction under section 63(c)(2) by reason of section 63(f)(1)(A)” for “the exemption amount”.",
     "For purposes of section 6511, a joint return made under this subsection shall be deemed to have been filed on the last date prescribed by law for filing the return for such taxable year (determined without regard to any extension of time granted to either spouse).",
     "If a joint return is made under this subsection, the periods of limitations provided in sections 6501 and 6502 on the making of assessments and the beginning of levy or a proceeding in court for collection shall with respect to such return include one year immediately after the date of the filing of such joint return (computed without regard to the provisions of paragraph (3)).",
     "For purposes of part II of subchapter A of chapter 68, where the sum of the amounts shown as tax on the separate returns of each spouse is less than the amount shown as tax on the joint return made under this subsection—",
     "such sum shall be treated as the amount shown on the joint return,",
     "any negligence (or disregard of rules or regulations) on either separate return shall be treated as negligence (or such disregard) on the joint return, and",
     "any fraud on either separate return shall be treated as fraud on the joint return.",
     "For purposes of section 7206(1) and (2) and section 7207 (relating to criminal penalties in the case of fraudulent returns) the term “return” includes a separate return filed by a spouse with respect to a taxable year for which a joint return is made under this subsection after the filing of such separate return.",
     "For purposes of sections 15, 443, and 7851(a)(1)(A), where the husband and wife have different taxable years because of the death of either spouse, the joint return shall be treated as if the taxable years of both spouses ended on the date of the closing of the surviving spouse’s taxable year.",
     "For purposes of this section—",
     "the status as husband and wife of two individuals having taxable years beginning on the same day shall be determined—",
     "if both have the same taxable year—as of the close of such year; or",
     "if one dies before the close of the taxable year of the other—as of the time of such death;",
     "an individual who is legally separated from his spouse under a decree of divorce or of separate maintenance shall not be considered as married; and",
     "if a joint return is made, the tax shall be computed on the aggregate income and the liability with respect to the tax shall be joint and several.",
     "",
     "For purposes of this section and subtitle A—",
     "If—",
     "an individual is in a missing status (within the meaning of paragraph (3)) as a result of service in a combat zone (as determined for purposes of section 112), and",
     "the spouse of such individual is otherwise entitled to file a joint return for any taxable year which begins on or before the day which is 2 years after the date designated under section 112 as the date of termination of combatant activities in such zone,",
     "then such spouse may elect under subsection (a) to file a joint return for such taxable year. With respect to service in the combat zone designated for purposes of the Vietnam conflict, such election may be made for any taxable year while an individual is in missing status.",
     "If the spouse of an individual described in paragraph (1)(A) elects to file a joint return under subsection (a) for a taxable year, then, until such election is revoked—",
     "such election shall be valid even if such individual died before the beginning of such year, and",
     "except for purposes of section 692 (relating to income taxes of members of the Armed Forces, astronauts, and victims of certain terrorist attacks on death), the income tax liability of such individual, his spouse, and his estate shall be determined as if he were alive throughout the taxable year.",
     "For purposes of this subsection—",
     "A member of a uniformed service (within the meaning of section 101(3) of title 37 of the United States Code) is in a missing status for any period for which he is entitled to pay and allowances under section 552 of such title 37.",
     "An employee (within the meaning of section 5561(2) of title 5 of the United States Code) is in a missing status for any period for which he is entitled to pay and allowances under section 5562 of such title 5.",
     "An election described in this subsection with respect to any taxable year may be made by filing a joint return in accordance with subsection (a) and under such regulations as may be prescribed by the Secretary. Such an election may be revoked by either spouse on or before the due date (including extensions) for such taxable year, and, in the case of an executor or administrator, may be revoked by disaffirming as provided in the last sentence of subsection (a)(3).",
     "A nonresident alien individual with respect to whom this subsection is in effect for the taxable year shall be treated as a resident of the United States—",
     "for purposes of chapter 1 for all of such taxable year, and",
     "for purposes of chapter 24 (relating to wage withholding) for payments of wages made during such taxable year.",
     "This subsection shall be in effect with respect to any individual who, at the close of the taxable year for which an election under this subsection was made, was a nonresident alien individual married to a citizen or resident of the United States, if both of them made such election to have the benefits of this subsection apply to them.",
     "An election under this subsection shall apply to the taxable year for which made and to all subsequent taxable years until terminated under paragraph (4) or (5); except that any such election shall not apply for any taxable year if neither spouse is a citizen or resident of the United States at any time during such year.",
     "An election under this subsection shall terminate at the earliest of the following times:",
     "If either taxpayer revokes the election, as of the first taxable year for which the last day prescribed by law for filing the return of tax under chapter 1 has not yet occurred.",
     "In the case of the death of either spouse, as of the beginning of the first taxable year of the spouse who survives following the taxable year in which such death occurred; except that if the spouse who survives is a citizen or resident of the United States who is a surviving spouse entitled to the benefits of section 2, the time provided by this subparagraph shall be as of the close of the last taxable year for which such individual is entitled to the benefits of section 2.",
     "In the case of the legal separation of the couple under a decree of divorce or of separate maintenance, as of the beginning of the taxable year in which such legal separation occurs.",
     "At the time provided in paragraph (5).",
     "The Secretary may terminate any election under this subsection for any taxable year if he determines that either spouse has failed—",
     "to keep such books and records,",
     "to grant such access to such books and records, or",
     "to supply such other information,",
     "as may be reasonably necessary to ascertain the amount of liability for taxes under chapter 1 of either spouse for such taxable year.",
     "If any election under this subsection for any two individuals is terminated under paragraph (4) or (5) for any taxable year, such two individuals shall be ineligible to make an election under this subsection for any subsequent taxable year.",
     "If—",
     "any individual is a nonresident alien individual at the beginning of any taxable year but is a resident of the United States at the close of such taxable year,",
     "at the close of such taxable year, such individual is married to a citizen or resident of the United States, and",
     "both individuals elect the benefits of this subsection at the time and in the manner prescribed by the Secretary by regulation,",
     "then the individual referred to in subparagraph (A) shall be treated as a resident of the United States for purposes of chapter 1 for all of such taxable year, and for purposes of chapter 24 (relating to wage withholding) for payments of wages made during such taxable year.",
     "If any election under this subsection applies for any 2 individuals for any taxable year, such 2 individuals shall be ineligible to make an election under this subsection for any subsequent taxable year."]
  -- CA:18521@RTC18521.20068024
  | .stateFamily =>
    ["(a) (1) Except as otherwise provided in this section, an individual shall use the same filing status that he or she used on his or her federal income tax return filed for the same taxable year.",
     "(2) If the Franchise Tax Board determines that the filing status used on the taxpayer’s federal income tax return was incorrect, the Franchise Tax Board may, under Section 19033 (relating to deficiency assessments), revise the return to reflect a correct filing status.",
     "(3) If either spouse or domestic partner was a nonresident for any portion of the taxable year, and the couple files a joint federal income tax return, the spouses or domestic partners shall be required to file a joint nonresident return.",
     "(b) In the case of an individual who is not required to file a federal income tax return for the taxable year, that individual may use any filing status on the return required under this part that he or she would be eligible to use on a federal income tax return for the same taxable year if a federal income tax return was required.",
     "(c) Notwithstanding subdivision (a), spouses and registered domestic partners, as described in Section 297 of the Family Code, who are registered as domestic partners as of the close of the taxable year, may file separate returns under this part if either spouse or registered domestic partner was either of the following during the taxable year:",
     "(1) An active member of the Armed Forces or any auxiliary branch thereof.",
     "(2) A nonresident for the entire taxable year who had no income from a California source.",
     "(d) Notwithstanding subdivision (a), registered domestic partners, as described in Section 297 of the Family Code, who are registered as domestic partners as of the close of the taxable year and who are prohibited under federal law from filing a joint federal income tax return, shall either file a joint state income tax return or separate state income tax returns by applying the standards applicable to spouses who file separately pursuant to Section 6013 of the Internal Revenue Code. A separate return filed by a domestic partner of a registered domestic partnership shall be subject to the same conditions and limitations applicable to the separate return of a spouse.",
     "(e) Except for taxpayers described in subdivision (c), for any taxable year with respect to which a joint return has been filed, a separate return shall not be made by either spouse or domestic partner after the period for either to file a separate return has expired.",
     "(f) No joint return shall be made if the spouses or the domestic partners have different taxable years; except that if their taxable years begin on the same day and end on different days because of the death of either or both, then a joint return may be made with respect to the taxable year of each. The above exception shall not apply if the surviving spouse remarries or the surviving domestic partner enters into a new domestic partnership before the close of his or her taxable year, or if the taxable year of either spouse or domestic partner is a fractional part of a year under Section 443(a) of the Internal Revenue Code.",
     "(g) In the case of the death of one spouse or domestic partner or both spouses or both domestic partners the joint return with respect to the decedent may be made only by the decedent’s executor or administrator; except that, in the case of the death of one spouse or domestic partner, the joint return may be made by the surviving spouse or surviving domestic partner with respect to both that spouse or domestic partner and the decedent if no return for the taxable year has been made by the decedent, no executor or administrator has been appointed, and no executor or administrator is appointed before the last day prescribed by law for filing the return of the surviving spouse or surviving domestic partner. If an executor or administrator of the decedent is appointed after the making of the joint return by the surviving spouse or surviving domestic partner, the executor or administrator may disaffirm the joint return by making, within one year after the last day prescribed by law for filing the return of the surviving spouse or surviving domestic partner, a separate return for the taxable year of the decedent with respect to which the joint return was made, in which case the return made by the survivor shall constitute his or her separate return."]
  -- CA:18531.5@RTC18531.5.201650105
  | .commonYearEnd =>
    ["For purposes of Section 443 of the Internal Revenue Code, where the spouses have different taxable years because of the death of either spouse, the joint return shall be treated as if the taxable years of both spouses ended on the date of the closing of the surviving spouse’s taxable year."]
  -- CA:18532@RTC18532.201650106
  | .commonLiability =>
    ["For the purposes of this article, each of the following shall apply:",
     "(a) The status as spouses of two individuals having taxable years beginning on the same day shall be determined as follows:",
     "(1) If both have the same taxable year, then as of the close of that year.",
     "(2) If one dies before the close of the taxable year of the other, then as of the time of the death.",
     "(b) An individual who is legally separated from his or her spouse under a decree of divorce, termination of registered domestic partnership, or of separate maintenance shall not be considered as married or in a registered domestic partnership.",
     "(c) If a joint return is made, the tax shall be computed on the aggregate income and the liability with respect to the tax shall be joint and several."]
  -- US:6015
  | .innocentFederal =>
    ["Notwithstanding section 6013(d)(3)—",
     "an individual who has made a joint return may elect to seek relief under the procedures prescribed under subsection (b); and",
     "if such individual is eligible to elect the application of subsection (c), such individual may, in addition to any election under paragraph (1), elect to limit such individual’s liability for any deficiency with respect to such joint return in the manner prescribed under subsection (c).",
     "Any determination under this section shall be made without regard to community property laws.",
     "Under procedures prescribed by the Secretary, if—",
     "a joint return has been made for a taxable year;",
     "on such return there is an understatement of tax attributable to erroneous items of one individual filing the joint return;",
     "the other individual filing the joint return establishes that in signing the return he or she did not know, and had no reason to know, that there was such understatement;",
     "taking into account all the facts and circumstances, it is inequitable to hold the other individual liable for the deficiency in tax for such taxable year attributable to such understatement; and",
     "the other individual elects (in such form as the Secretary may prescribe) the benefits of this subsection not later than the date which is 2 years after the date the Secretary has begun collection activities with respect to the individual making the election,",
     "then the other individual shall be relieved of liability for tax (including interest, penalties, and other amounts) for such taxable year to the extent such liability is attributable to such understatement.",
     "If an individual who, but for paragraph (1)(C), would be relieved of liability under paragraph (1), establishes that in signing the return such individual did not know, and had no reason to know, the extent of such understatement, then such individual shall be relieved of liability for tax (including interest, penalties, and other amounts) for such taxable year to the extent that such liability is attributable to the portion of such understatement of which such individual did not know and had no reason to know.",
     "For purposes of this subsection, the term “understatement” has the meaning given to such term by section 6662(d)(2)(A).",
     "Except as provided in this subsection, if an individual who has made a joint return for any taxable year elects the application of this subsection, the individual’s liability for any deficiency which is assessed with respect to the return shall not exceed the portion of such deficiency properly allocable to the individual under subsection (d).",
     "Except as provided in subparagraph (A)(ii) or (C) of paragraph (3), each individual who elects the application of this subsection shall have the burden of proof with respect to establishing the portion of any deficiency allocable to such individual.",
     "An individual shall only be eligible to elect the application of this subsection if—",
     "at the time such election is filed, such individual is no longer married to, or is legally separated from, the individual with whom such individual filed the joint return to which the election relates; or",
     "such individual was not a member of the same household as the individual with whom such joint return was filed at any time during the 12-month period ending on the date such election is filed.",
     "If the Secretary demonstrates that assets were transferred between individuals filing a joint return as part of a fraudulent scheme by such individuals, an election under this subsection by either individual shall be invalid (and section 6013(d)(3) shall apply to the joint return).",
     "An election under this subsection for any taxable year may be made at any time after a deficiency for such year is asserted but not later than 2 years after the date on which the Secretary has begun collection activities with respect to the individual making the election.",
     "If the Secretary demonstrates that an individual making an election under this subsection had actual knowledge, at the time such individual signed the return, of any item giving rise to a deficiency (or portion thereof) which is not allocable to such individual under subsection (d), such election shall not apply to such deficiency (or portion). This subparagraph shall not apply where the individual with actual knowledge establishes that such individual signed the return under duress.",
     "Notwithstanding any other provision of this subsection, the portion of the deficiency for which the individual electing the application of this subsection is liable (without regard to this paragraph) shall be increased by the value of any disqualified asset transferred to the individual.",
     "For purposes of this paragraph—",
     "The term “disqualified asset” means any property or right to property transferred to an individual making the election under this subsection with respect to a joint return by the other individual filing such joint return if the principal purpose of the transfer was the avoidance of tax or payment of tax.",
     "For purposes of clause (i), except as provided in subclause (II), any transfer which is made after the date which is 1 year before the date on which the first letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals is sent shall be presumed to have as its principal purpose the avoidance of tax or payment of tax.",
     "Subclause (I) shall not apply to any transfer pursuant to a decree of divorce or separate maintenance or a written instrument incident to such a decree or to any transfer which an individual establishes did not have as its principal purpose the avoidance of tax or payment of tax.",
     "For purposes of subsection (c)—",
     "The portion of any deficiency on a joint return allocated to an individual shall be the amount which bears the same ratio to such deficiency as the net amount of items taken into account in computing the deficiency and allocable to the individual under paragraph (3) bears to the net amount of all items taken into account in computing the deficiency.",
     "If a deficiency (or portion thereof) is attributable to—",
     "the disallowance of a credit; or",
     "any tax (other than tax imposed by section 1 or 55) required to be included with the joint return;",
     "and such item is allocated to one individual under paragraph (3), such deficiency (or portion) shall be allocated to such individual. Any such item shall not be taken into account under paragraph (1).",
     "For purposes of this subsection—",
     "Except as provided in paragraphs (4) and (5), any item giving rise to a deficiency on a joint return shall be allocated to individuals filing the return in the same manner as it would have been allocated if the individuals had filed separate returns for the taxable year.",
     "Under rules prescribed by the Secretary, an item otherwise allocable to an individual under subparagraph (A) shall be allocated to the other individual filing the joint return to the extent the item gave rise to a tax benefit on the joint return to the other individual.",
     "The Secretary may provide for an allocation of any item in a manner not prescribed by subparagraph (A) if the Secretary establishes that such allocation is appropriate due to fraud of one or both individuals.",
     "If an item of deduction or credit is disallowed in its entirety solely because a separate return is filed, such disallowance shall be disregarded and the item shall be computed as if a joint return had been filed and then allocated between the spouses appropriately. A similar rule shall apply for purposes of section 86.",
     "If the liability of a child of a taxpayer is included on a joint return, such liability shall be disregarded in computing the separate liability of either spouse and such liability shall be allocated appropriately between the spouses.",
     "In the case of an individual against whom a deficiency has been asserted and who elects to have subsection (b) or (c) apply, or in the case of an individual who requests equitable relief under subsection (f)—",
     "In addition to any other remedy provided by law, the individual may petition the Tax Court (and the Tax Court shall have jurisdiction) to determine the appropriate relief available to the individual under this section if such petition is filed—",
     "at any time after the earlier of—",
     "the date the Secretary mails, by certified or registered mail to the taxpayer’s last known address, notice of the Secretary’s final determination of relief available to the individual, or",
     "the date which is 6 months after the date such election is filed or request is made with the Secretary, and",
     "not later than the close of the 90th day after the date described in clause (i)(I).",
     "Except as otherwise provided in section 6851 or 6861, no levy or proceeding in court shall be made, begun, or prosecuted against the individual making an election under subsection (b) or (c) or requesting equitable relief under subsection (f) for collection of any assessment to which such election or request relates until the close of the 90th day referred to in subparagraph (A)(ii), or, if a petition has been filed with the Tax Court under subparagraph (A), until the decision of the Tax Court has become final. Rules similar to the rules of section 7485 shall apply with respect to the collection of such assessment.",
     "Notwithstanding the provisions of section 7421(a), the beginning of such levy or proceeding during the time the prohibition under clause (i) is in force may be enjoined by a proceeding in the proper court, including the Tax Court. The Tax Court shall have no jurisdiction under this subparagraph to enjoin any action or proceeding unless a timely petition has been filed under subparagraph (A) and then only in respect of the amount of the assessment to which the election under subsection (b) or (c) relates or to which the request under subsection (f) relates.",
     "The running of the period of limitations in section 6502 on the collection of the assessment to which the petition under paragraph (1)(A) relates shall be suspended—",
     "for the period during which the Secretary is prohibited by paragraph (1)(B) from collecting by levy or a proceeding in court and for 60 days thereafter, and",
     "if a waiver under paragraph (5) is made, from the date the claim for relief was filed until 60 days after the waiver is filed with the Secretary.",
     "If a suit for refund is begun by either individual filing the joint return pursuant to section 6532—",
     "the Tax Court shall lose jurisdiction of the individual’s action under this section to whatever extent jurisdiction is acquired by the district court or the United States Court of Federal Claims over the taxable years that are the subject of the suit for refund, and",
     "the court acquiring jurisdiction shall have jurisdiction over the petition filed under this subsection.",
     "The Tax Court shall establish rules which provide the individual filing a joint return but not making the election under subsection (b) or (c) or the request for equitable relief under subsection (f) with adequate notice and an opportunity to become a party to a proceeding under either such subsection.",
     "An individual who elects the application of subsection (b) or (c) or who requests equitable relief under subsection (f) (and who agrees with the Secretary’s determination of relief) may waive in writing at any time the restrictions in paragraph (1)(B) with respect to collection of the outstanding assessment (whether or not a notice of the Secretary’s final determination of relief has been mailed).",
     "In the case of a person who is prohibited by reason of a case under title 11, United States Code, from filing a petition under paragraph (1)(A) with respect to a final determination of relief under this section, the running of the period prescribed by such paragraph for filing such a petition with respect to such final determination shall be suspended for the period during which the person is so prohibited from filing such a petition, and for 60 days thereafter.",
     "Any review of a determination made under this section shall be reviewed de novo by the Tax Court and shall be based upon—",
     "the administrative record established at the time of the determination, and",
     "any additional newly discovered or previously unavailable evidence.",
     "Under procedures prescribed by the Secretary, if—",
     "taking into account all the facts and circumstances, it is inequitable to hold the individual liable for any unpaid tax or any deficiency (or any portion of either), and",
     "relief is not available to such individual under subsection (b) or (c),",
     "the Secretary may relieve such individual of such liability.",
     "A request for equitable relief under this subsection may be made with respect to any portion of any liability that—",
     "has not been paid, provided that such request is made before the expiration of the applicable period of limitation under section 6502, or",
     "has been paid, provided that such request is made during the period in which the individual could submit a timely claim for refund or credit of such payment.",
     "Except as provided in paragraphs (2) and (3), notwithstanding any other law or rule of law (other than section 6511, 6512(b), 7121, or 7122), credit or refund shall be allowed or made to the extent attributable to the application of this section.",
     "In the case of any election under subsection (b) or (c) or of any request for equitable relief under subsection (f), if a decision of a court in any prior proceeding for the same taxable year has become final, such decision shall be conclusive except with respect to the qualification of the individual for relief which was not an issue in such proceeding. The exception contained in the preceding sentence shall not apply if the court determines that the individual participated meaningfully in such prior proceeding.",
     "No credit or refund shall be allowed as a result of an election under subsection (c).",
     "The Secretary shall prescribe such regulations as are necessary to carry out the provisions of this section, including—",
     "regulations providing methods for allocation of items other than the methods under subsection (d)(3); and",
     "regulations providing the opportunity for an individual to have notice of, and an opportunity to participate in, any administrative proceeding with respect to an election made under subsection (b) or (c) or a request for equitable relief made under subsection (f) by the other individual filing the joint return."]
  -- CA:18533@RTC18533.20103181
  | .innocentState =>
    ["(a) (1) Notwithstanding subdivision (a) and the first sentence of subdivision (b) of Section 19006:",
     "(A) An individual who has made a joint return may elect to seek relief under the procedures prescribed under subdivision (b), and",
     "(B) If the individual is eligible to elect the application of subdivision (c), the individual may, in addition to any election under subparagraph (A), elect to limit the individual’s liability for any deficiency with respect to the joint return in the manner prescribed under subdivision (c).",
     "(2) Any determination under this section shall be made without regard to community property laws.",
     "(b) (1) Under procedures prescribed by the Franchise Tax Board, if—",
     "(A) A joint return has been made under this chapter for a taxable year,",
     "(B) On that return there is an understatement of tax attributable to erroneous items of one individual filing the joint return,",
     "(C) The other individual filing the joint return establishes that in signing the return he or she did not know of, and had no reason to know of, that understatement,",
     "(D) Taking into account all facts and circumstances, it is inequitable to hold the other individual liable for the deficiency in tax for that taxable year attributable to that understatement, and",
     "(E) The other individual elects (in the form and manner as the Franchise Tax Board may prescribe) the benefits of this subdivision not later than the date that is two years after the date the Franchise Tax Board has begun collection activities with respect to the individual making the election,",
     "then the other individual shall be relieved of liability for tax (including interest, penalties, and other amounts) for that taxable year to the extent that the liability is attributable to that understatement.",
     "(2) If an individual who, but for subparagraph (C) of paragraph (1), would be relieved of liability under paragraph (1), establishes that in signing the return the individual did not know, and had no reason to know, the extent of the understatement, then the individual shall be relieved of liability for tax (including interest, penalties, and other amounts) for that taxable year to the extent that the liability is attributable to the portion of the understatement of which that individual did not know and had no reason to know.",
     "(3) For purposes of this subdivision, the term “understatement” has the meaning given to that term by Section 6662(d)(2)(A) of the Internal Revenue Code.",
     "(c) (1) Except as provided in this subdivision, if an individual who has made a joint return for any taxable year elects the application of this subdivision, the individual’s liability for any deficiency that is assessed with respect to the return may not exceed the portion of the deficiency properly allocable to the individual under subdivision (d).",
     "(2) Except as provided in clause (ii) of subparagraph (A) of paragraph (3) or subparagraph (C) of paragraph (3), each individual who elects the application of this subdivision shall have the burden of proof with respect to establishing the portion of any deficiency allocable to that individual.",
     "(3) (A) (i) An individual shall only be eligible to elect the application of this subdivision if—",
     "(I) At the time the election is filed, that individual is no longer married to, or is legally separated from, the individual with whom that individual filed the joint return to which the election relates, or",
     "(II) That individual was not a member of the same household as the individual with whom the joint return was filed at any time during the 12-month period ending on the date the election is filed.",
     "(ii) If the Franchise Tax Board demonstrates that assets were transferred between individuals filing a joint return as part of a fraudulent scheme by those individuals, an election under this subdivision by either individual shall be invalid (and subdivision (a) and the first sentence of subdivision (b) of Section 19006 shall apply to the joint return).",
     "(B) An election under this subdivision for any taxable year shall be made not later than two years after the date on which the Franchise Tax Board has begun collection activities with respect to the individual making the election.",
     "(C) If the Franchise Tax Board demonstrates that an individual making an election under this subdivision had actual knowledge, at the time the individual signed the return, of any item giving rise to a deficiency (or portion thereof) that is not allocable to the individual under subdivision (d), that election does not apply to that deficiency (or portion). This subparagraph does not apply where the individual with actual knowledge establishes that the individual signed the return under duress.",
     "(4) (A) Notwithstanding any other provision of this subdivision, the portion of the deficiency for which the individual electing the application of this subdivision is liable (without regard to this paragraph) shall be increased by the value of any disqualified asset transferred to the individual.",
     "(B) For purposes of this paragraph—",
     "(i) The term “disqualified asset” means any property or right to property transferred to an individual making the election under this subdivision with respect to a joint return by the other individual filing the joint return if the principal purpose of the transfer was the avoidance of tax or payment of tax.",
     "(ii) (I) For purposes of clause (i), except as provided in subclause (II), any transfer that is made after the date that is one year before the date on which the first notice of proposed assessment under Article 3 (commencing with Section 19031) of Chapter 4 is sent shall be presumed to have as its principal purpose the avoidance of tax or payment of tax.",
     "(II) Subclause (I) does not apply to any transfer pursuant to a decree of divorce or separate maintenance or a written instrument incident to that decree or to any transfer that an individual establishes did not have as its principal purpose the avoidance of tax or payment of tax.",
     "(d) For purposes of subdivision (c)—",
     "(1) The portion of any deficiency on a joint return allocated to an individual shall be the amount that bears the same ratio to the deficiency as the net amount of items taken into account in computing the deficiency and allocable to the individual under paragraph (3) bears to the net amount of all items taken into account in computing the deficiency.",
     "(2) If a deficiency (or portion thereof) is attributable to—",
     "(A) The disallowance of a credit, or",
     "(B) Any tax (other than tax imposed by Section 17041 or 17062) required to be included with the joint return, and the item is allocated to one individual under paragraph (3), that deficiency (or portion) shall be allocated to that individual. Any item so allocated may not be taken into account under paragraph (1).",
     "(3) For purposes of this subdivision—",
     "(A) Except as provided in paragraphs (4) and (5), any item giving rise to a deficiency on a joint return shall be allocated to individuals filing the return in the same manner as it would have been allocated if the individuals had filed separate returns for the taxable year.",
     "(B) Under rules prescribed by the Franchise Tax Board, an item otherwise allocable to an individual under subparagraph (A) shall be allocated to the other individual filing the joint return to the extent the item gave rise to a tax benefit on the joint return to the other individual.",
     "(C) The Franchise Tax Board may provide for an allocation of any item in a manner not prescribed by subparagraph (A) if the Franchise Tax Board establishes that the allocation is appropriate due to fraud of one or both individuals.",
     "(4) If an item of deduction or credit is disallowed in its entirety solely because a separate return is filed, the disallowance shall be disregarded and the item shall be computed as if a joint return had been filed and then allocated between the spouses appropriately.",
     "(5) If the liability of a child of a taxpayer is included on a joint return, that liability shall be disregarded in computing the separate liability of either spouse and that liability shall be allocated appropriately between the spouses.",
     "(e) (1) In the case of an individual who elects to have subdivision (b) or (c) apply, or who requests equitable relief under subdivision (f)—",
     "(A) (i) The determination of the Franchise Tax Board as to whether the liability is to be revised as to one individual filing the joint return shall be made not less than 30 days after notification of the other individual filing the joint return.",
     "(ii) Any action taken under this section shall be treated as though it were action on a protest taken under Section 19044 and shall become final upon the expiration of 30 days from the date that notice of the action is mailed to both individuals filing the joint return, unless, within that 30-day period, the individual making the election under subdivision (b) or (c) or requesting equitable relief under subdivision (f) appeals the determination to the board as provided in clause (iii) or the other individual filing the joint return appeals the determination to the board as provided in Section 19045.",
     "(iii) The individual making the election under subdivision (b) or (c) or requesting equitable relief under subdivision (f) may appeal the determination of the Franchise Tax Board of the appropriate relief available to the individual under this section if that appeal is filed during the 30-day period prescribed in clause (ii) and the appeal shall be treated as an appeal to the board under Section 19045. Notwithstanding the preceding sentence, the individual making the election under subdivision (b) or (c) or requesting equitable relief under subdivision (f) may appeal to the board at any time after the date that is six months after the date the election is filed with the Franchise Tax Board and before the close of the 30-day period prescribed in clause (ii).",
     "(B) Except as otherwise provided in Section 19081 or 19082, no levy or proceeding in court shall be made, begun, or prosecuted against the individual making an election under subdivision (b) or (c) or requesting equitable relief under subdivision (f), for collection of any assessment to which the election relates until the expiration of the 30-day period described in clause (ii) of subparagraph (A), or, if an appeal to the board has been filed under clause (iii) or Section 19045, until the decision of the board has become final.",
     "(2) The running of the period of limitations in Section 19371 on the collection of the assessment to which the petition under subparagraph (A) of paragraph (1) relates shall be suspended for the period during which the Franchise Tax Board is prohibited by subparagraph (B) of paragraph (1) from collecting by levy or a proceeding in court and for 60 days thereafter.",
     "(3) (A) Except as provided in subparagraph (B), notwithstanding any other law or rule of law (other than Section 19306 and Article 6 (commencing with Section 19441) of Chapter 6), a credit or refund shall be allowed or made to the extent attributable to the application of this section.",
     "(B) In the case of any election under subdivision (b) or (c) or request for equitable relief under subdivision (f), if a decision of the board in any prior proceeding for the same taxable year has become final, that decision shall be conclusive except with respect to the qualification of the individual for relief that was not an issue in that proceeding. The exception contained in the preceding sentence does not apply if the board determines that the individual participated meaningfully in the prior proceeding.",
     "(C) No credit or refund shall be allowed as a result of an election under subdivision (c).",
     "(f) Under procedures prescribed by the Franchise Tax Board, if taking into account all the facts and circumstances, it is inequitable to hold the individual liable for any unpaid tax or any deficiency (or any portion of either), and relief is not available to the individual under subdivision (b) or (c), the Franchise Tax Board may relieve the individual of that liability.",
     "(g) (1) The Franchise Tax Board may prescribe regulations providing methods for allocation of items other than the methods under paragraph (3) of subdivision (d).",
     "(2) It is the intent of the Legislature that, in construing this section and any other sections that are specifically cross-referenced in this section, any regulations that may be promulgated by the Secretary of the Treasury under Section 6015 of the Internal Revenue Code shall apply to the extent that those regulations do not conflict with this section or with any regulations that may be promulgated by the Franchise Tax Board.",
     "(h) The amendments made by Section 5 of Chapter 931 of the Statutes of 1999 shall apply to any liability for tax arising after October 10, 1999, and any liability for tax arising on or before that date but remaining unpaid as of that date.",
     "(i) (1) An individual who has made a joint return and has been granted relief under Section 6015 of the Internal Revenue Code, relating to joint and several liability with respect to a federal joint income tax return, shall be eligible for relief under this section if all of the following conditions are satisfied:",
     "(A) The individual requests relief under this section.",
     "(B) The facts and circumstances that apply to the understatement and liabilities for which the relief is requested are the same facts and circumstances that applied to the understatement and liabilities for which that individual was granted relief under Section 6015 of the Internal Revenue Code.",
     "(C) The individual requesting relief under this subdivision furnishes the Franchise Tax Board with a copy of the federal determination granting that individual relief under Section 6015 of the Internal Revenue Code. If the federal determination does not clearly identify the issues and liabilities for which the individual was granted relief under Section 6015 of the Internal Revenue Code, the Franchise Tax Board may request, from the individual requesting relief, any supporting documentation reasonably necessary to substantiate that the issues and liabilities for which relief is requested under this section are the same as the issues and liabilities for which the individual received relief under Section 6015 of the Internal Revenue Code.",
     "(2) This subdivision does not apply if, prior to the expiration of the 30-day period described in clause (i) of subparagraph (A) of paragraph (1) of subdivision (e), the other individual that filed the joint return for which the relief is requested under this subdivision submits information to the Franchise Tax Board that indicates that relief should not be granted. For purposes of this paragraph, “information that indicates that relief should not be granted” is limited to the following:",
     "(A) Information that indicates that the facts and circumstances that apply to the understatement and liabilities for which the relief is requested are not the same facts and circumstances that applied to the understatement and liabilities for which that individual was granted relief under Section 6015 of the Internal Revenue Code.",
     "(B) Information that indicates that there has not been a federal determination granting relief under Section 6015 of the Internal Revenue Code or that the federal determination granting relief under Section 6015 of the Internal Revenue Code has been modified, altered, withdrawn, canceled, or rescinded.",
     "(C) Information indicating that the other individual, as described in the first sentence of this paragraph, did not have the opportunity to participate, within the meaning of Section 6015 of the Internal Revenue Code and the regulations thereunder, in the federal administrative or judicial proceeding that resulted in relief under Section 6015 of the Internal Revenue Code.",
     "(j) If, prior to the date the Franchise Tax Board issues its determination with respect to a request for relief under this section, the individual requesting relief demonstrates to the Franchise Tax Board that a request for relief has been filed with the Internal Revenue Service pursuant to Section 6015 of the Internal Revenue Code and demonstrates that the request for relief involves the same facts and circumstances as the request for relief that is pending before the Franchise Tax Board, the Franchise Tax Board may not deny relief with respect to that request, in whole or in part, until federal action on the request for relief under Section 6015 of the Internal Revenue Code is final.",
     "(k) An individual may not be granted relief under this section if a court has revised the tax liability in a proceeding for dissolution of the marriage in accordance with subdivision (b) of Section 19006.",
     "(l) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any procedure or rule prescribed by the Franchise Tax Board pursuant to this section.",
     "(m) (1) This section shall become operative on January 1, 2009.",
     "(2) The provisions of subdivision (i) and (j), as amended by the act adding this paragraph, shall apply on and after January 1, 2009.",
     "(3) The amendments made to subdivisions (e), (g), and (h) shall apply to requests for relief received on or after the effective date of the act adding this paragraph."]
  -- CA:18535@RTC18535.200875165
  | .partnerGroup =>
    ["(a) In lieu of electing nonresident partners filing a return pursuant to Section 18501, the Franchise Tax Board may, pursuant to requirements and conditions set forth in forms and instructions, provide for the filing of a group return for one or more electing nonresident partners by a partnership doing business in, or deriving income from, sources in California. The tax rate or rates applicable to each electing partner’s distributive share shall consist of the highest marginal rate or rates provided by Part 10 (commencing with Section 17001) plus, in the case of any electing nonresident partner included on the group return who would be subject to Section 17043 when filing individually, an additional tax rate of 1 percent. Except as provided in subdivision (b), no deductions shall be allowed except those necessary to determine each partner’s distributive share, and no credits shall be allowed except those directly attributable to the partnership. As required by the Franchise Tax Board, the partnership as agent for the electing partners shall make the payments of tax, additions to tax, interest, and penalties otherwise required to be paid by the electing partners.",
     "(b) Deductions provided by Chapter 5 (commencing with Section 17501) of Part 10, attributable to earned income of a partner derived from a partnership filing a group return on behalf of electing nonresident partners under subdivision (a), shall be allowed if the partner certifies, in the form and manner as the Franchise Tax Board may prescribe, that he or she has no earned income from any other source.",
     "(c) This section shall also be applicable to a nonresident shareholder of a corporation which is treated as an “S” corporation under Chapter 4.5 (commencing with Section 23800) of Part 11. In that case, the provisions of subdivisions (a) and (b) are modified to refer to“shareholder or shareholders” in lieu of “partners” and to “S” corporation in lieu of “partnership.”",
     "(d) This section shall also be applicable to a nonresident individual with a membership or economic interest in a limited liability company, registered limited liability partnership, or foreign limited liability partnership, which is classified as a partnership for California tax purposes. In that case, the provisions of subdivisions (a) and (b) are modified to refer to “holders of a membership or economic interest” in lieu of “partners” and to “limited liability companies” in lieu of “partnerships,” and “partnerships” shall include registered limited liability partnerships and foreign limited liability partnerships.",
     "(e) The Franchise Tax Board may adjust the income of an electing nonresident taxpayer included in a group return filed under this section to properly reflect income under Part 10 (commencing with Section 17001), including Chapter 11 thereof (commencing with Section 17951), this part (commencing with Section 18401), and Part 11 (commencing with Section 23001), including Chapter 17 thereof (commencing with Section 25101)."]
  -- CA:18536@RTC18536.200875166
  | .directorGroup =>
    ["(a) In lieu of electing nonresident directors filing a return pursuant to Section 18501, the Franchise Tax Board may, pursuant to requirements and conditions set forth in applicable forms and instructions, provide for the filing of a group return by a corporation for one or more electing nonresident individuals who receive wages, salaries, fees, or other compensation from that corporation for director services, including attendance of board of directors’ meetings that take place in this state. The tax rate or rates applicable to each director’s compensation for services performed in this state shall consist of highest marginal rate or rates provided for by Part 10 (commencing with Section 17001) of Division 2 plus, in the case of any electing nonresident director included on the group return who would be subject to Section 17043 when filing individually, an additional tax rate of 1 percent and no deductions or credits shall be allowed. As required by the Franchise Tax Board, the corporation, as the agent for the electing nonresident directors, shall make the payments of tax, additions to tax, interest, and penalties otherwise required to be paid by, or imposed on, the electing directors.",
     "(b) The Franchise Tax Board may adjust the income of an electing nonresident taxpayer included in a group return filed under this section to properly reflect the income under Part 10 (commencing with Section 17001) of Division 2."]
  -- CA:18537@RTC18537.2025732
  | .serviceGroup =>
    ["(a) For taxable years beginning on or after January 1, 2021, in lieu of nonresident aliens filing a return pursuant to Section 18501, the Franchise Tax Board shall provide for the filing of a group return by a taxpayer, or an entity authorized by the taxpayer to file on its behalf, for one or more electing nonresident aliens who receive taxable income as computed under paragraph (1) of subdivision (i) of Section 17041 from that taxpayer for services that take place in this state.",
     "(b) For a nonresident alien electing to file in a group return pursuant to subdivision (a), the tax rate or rates applicable to each nonresident’s taxable income for services performed in this state for that taxpayer shall consist of the highest marginal rate or rates provided for by Part 10 (commencing with Section 17001) plus, in the case of any electing nonresident alien included on the group return who would be subject to Section 17043 when filing individually, an additional tax rate of 1 percent, and no deductions or credits shall be allowed, except credits allowed under Section 19002.",
     "(c) The taxpayer, or an entity authorized by the taxpayer to file on its behalf, as the agent for the electing nonresident aliens, shall make the payments of tax, additions to tax, interest, and penalties otherwise required to be paid by, or imposed on, the electing nonresident aliens.",
     "(d) Pursuant to Section 18624, the Franchise Tax Board shall not require a nonresident alien who is not eligible for or has not been issued a federal social security number (SSN) or a federal individual taxpayer identification number (ITIN) to provide a SSN or ITIN in order to file in a group return under this section. If the nonresident alien subsequently becomes eligible for and is issued a SSN or ITIN, the Franchise Tax Board may require the nonresident alien to provide a letter or other form documenting the nonresident alien’s SSN or ITIN.",
     "(e) The Franchise Tax Board may adjust the income of an electing nonresident alien taxpayer included in a group return filed under this section to properly reflect the income under Part 10 (commencing with Section 17001).",
     "(f) (1) The Franchise Tax Board may adopt regulations as necessary or appropriate to carry out the purposes of this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board.",
     "(g) For purposes of this section, “nonresident alien” shall have the same meaning as described in subdivision (f) of Section 18624."]
  -- CA:18624@RTC18624.202623630
  | .stateIdNumber =>
    ["(a) Section 6109 of the Internal Revenue Code, relating to identifying numbers, shall apply, except as otherwise provided.",
     "(b) Identifying numbers shall be required on state tax returns, statements, or other documents in the form and manner as the Franchise Tax Board may require.",
     "(c) Section 6109(h) of the Internal Revenue Code, relating to identifying information required with respect to certain seller-provided financing, shall not apply.",
     "(d) (1) For taxable years beginning on or after January 1, 2021, the Franchise Tax Board shall not require a nonresident alien who is not eligible for or has not been issued a federal social security number (SSN) or a federal individual taxpayer identification number (ITIN) to provide a SSN or ITIN in order to file a state tax return, statement, or other document required under this part. If a nonresident alien subsequently becomes eligible for and is issued a SSN or ITIN, the Franchise Tax Board may require the nonresident alien to provide a letter or other form documenting the nonresident alien’s SSN or ITIN.",
     "(2) For purposes of this subdivision, “nonresident alien” shall mean a nonresident, as defined in Section 17015, who also meets the requirements of Section 7701(b)(1)(B) of the Internal Revenue Code."]
  -- US:6012
  | .reportIncome =>
    ["Returns with respect to income taxes under subtitle A shall be made by the following:",
     "Every individual having for the taxable year gross income which equals or exceeds the exemption amount, except that a return shall not be required of an individual—",
     "who is not married (determined by applying section 7703), is not a surviving spouse (as defined in section 2(a)), is not a head of a household (as defined in section 2(b)), and for the taxable year has gross income of less than the sum of the exemption amount plus the basic standard deduction applicable to such an individual,",
     "who is a head of a household (as so defined) and for the taxable year has gross income of less than the sum of the exemption amount plus the basic standard deduction applicable to such an individual,",
     "who is a surviving spouse (as so defined) and for the taxable year has gross income of less than the sum of the exemption amount plus the basic standard deduction applicable to such an individual, or",
     "who is entitled to make a joint return and whose gross income, when combined with the gross income of his spouse, is, for the taxable year, less than the sum of twice the exemption amount plus the basic standard deduction applicable to a joint return, but only if such individual and his spouse, at the close of the taxable year, had the same household as their home.",
     "Clause (iv) shall not apply if for the taxable year such spouse makes a separate return or any other taxpayer is entitled to an exemption for such spouse under section 151(c).",
     "The amount specified in clause (i), (ii), or (iii) of subparagraph (A) shall be increased by the amount of 1 additional standard deduction (within the meaning of section 63(c)(3)) in the case of an individual entitled to such deduction by reason of section 63(f)(1)(A) (relating to individuals age 65 or more), and the amount specified in clause (iv) of subparagraph (A) shall be increased by the amount of the additional standard deduction for each additional standard deduction to which the individual or his spouse is entitled by reason of section 63(f)(1).",
     "The exception under subparagraph (A) shall not apply to any individual—",
     "who is described in section 63(c)(5) and who has—",
     "income (other than earned income) in excess of the sum of the amount in effect under section 63(c)(5)(A) plus the additional standard deduction (if any) to which the individual is entitled, or",
     "total gross income in excess of the standard deduction, or",
     "for whom the standard deduction is zero under section 63(c)(6).",
     "For purposes of this subsection—",
     "The terms “standard deduction”, “basic standard deduction” and “additional standard deduction” have the respective meanings given such terms by section 63(c).",
     "The term “exemption amount” has the meaning given such term by section 151(d). In the case of an individual described in section 151(d)(2), the exemption amount shall be zero.",
     "Every corporation subject to taxation under subtitle A;",
     "Every estate the gross income of which for the taxable year is $600 or more;",
     "Every trust having for the taxable year any taxable income, or having gross income of $600 or over, regardless of the amount of taxable income;",
     "Every estate or trust of which any beneficiary is a nonresident alien;",
     "Every political organization (within the meaning of section 527(e)(1)), and every fund treated under section 527(g) as if it constituted a political organization, which has political organization taxable income (within the meaning of section 527(c)(1)) for the taxable year;",
     "Every homeowners association (within the meaning of section 528(c)(1)) which has homeowners association taxable income (within the meaning of section 528(d)) for the taxable year; and",
     "Every estate of an individual under chapter 7 or 11 of title 11 of the United States Code (relating to bankruptcy) the gross income of which for the taxable year is not less than the sum of the exemption amount plus the basic standard deduction under section 63(c)(2)(C);",
     "except that subject to such conditions, limitations, and exceptions and under such regulations as may be prescribed by the Secretary, nonresident alien individuals subject to the tax imposed by section 871 and foreign corporations subject to the tax imposed by section 881 may be exempted from the requirement of making returns under this section.",
     "If an individual is deceased, the return of such individual required under subsection (a) shall be made by his executor, administrator, or other person charged with the property of such decedent.",
     "If an individual is unable to make a return required under subsection (a), the return of such individual shall be made by a duly authorized agent, his committee, guardian, fiduciary or other person charged with the care of the person or property of such individual. The preceding sentence shall not apply in the case of a receiver appointed by authority of law in possession of only a part of the property of an individual.",
     "In a case where a receiver, trustee in a case under title 11 of the United States Code, or assignee, by order of a court of competent jurisdiction, by operation of law or otherwise, has possession of or holds title to all or substantially all the property or business of a corporation, whether or not such property or business is being operated, such receiver, trustee, or assignee shall make the return of income for such corporation in the same manner and form as corporations are required to make such returns.",
     "Returns of an estate, a trust, or an estate of an individual under chapter 7 or 11 of title 11 of the United States Code shall be made by the fiduciary thereof.",
     "Under such regulations as the Secretary may prescribe, a return made by one of two or more joint fiduciaries shall be sufficient compliance with the requirements of this section. A return made pursuant to this paragraph shall contain a statement that the fiduciary has sufficient knowledge of the affairs of the person for whom the return is made to enable him to make the return, and that the return is, to the best of his knowledge and belief, true and correct.",
     "In the case of a trust which is exempt from taxation under section 408(e), for purposes of this section, the trust’s distributive share of items of gross income and gain of any partnership to which subchapter C or D of chapter 63 applies shall be treated as equal to the trust’s distributive share of the taxable income of such partnership.",
     "For purposes of this section, gross income shall be computed without regard to the exclusion provided for in section 121 (relating to gain from sale of principal residence) and without regard to the exclusion provided for in section 911 (relating to citizens or residents of the United States living abroad).",
     "Every person required to file a return under this section for the taxable year shall include on such return the amount of interest received or accrued during the taxable year which is exempt from the tax imposed by chapter 1.",
     "For provisions relating to consolidated returns by affiliated corporations, see chapter 6.",
     "In the case of a taxable year beginning after December 31, 2017 , and before January 1, 2026 , subsection (a)(1) shall not apply, and every individual who has gross income for the taxable year shall be required to make returns with respect to income taxes under subtitle A, except that a return shall not be required of—",
     "an individual who is not married (determined by applying section 7703) and who has gross income for the taxable year which does not exceed the standard deduction applicable to such individual for such taxable year under section 63, or",
     "an individual entitled to make a joint return if—",
     "the gross income of such individual, when combined with the gross income of such individual’s spouse, for the taxable year does not exceed the standard deduction which would be applicable to the taxpayer for such taxable year under section 63 if such individual and such individual’s spouse made a joint return,",
     "such individual and such individual’s spouse have the same household as their home at the close of the taxable year,",
     "such individual’s spouse does not make a separate return, and",
     "neither such individual nor such individual’s spouse is an individual described in section 63(c)(5) who has income (other than earned income) in excess of the amount in effect under section 63(c)(5)(A)."]
  -- US:6014
  | .omitComputedTax =>
    ["An individual who does not itemize his deductions and who is not described in section 6012(a)(1)(C)(i), whose gross income is less than $10,000 and includes no income other than remuneration for services performed by him as an employee, dividends or interest, and whose gross income other than wages, as defined in section 3401(a), does not exceed $100, shall at his election not be required to show on the return the tax imposed by section 1. Such election shall be made by using the form prescribed for purposes of this section. In such case the tax shall be computed by the Secretary who shall mail to the taxpayer a notice stating the amount determined as payable.",
     "The Secretary shall prescribe regulations for carrying out this section, and such regulations may provide for the application of the rules of this section—",
     "to cases where the gross income includes items other than those enumerated by subsection (a),",
     "to cases where the gross income from sources other than wages on which the tax has been withheld at the source is more than $100,",
     "to cases where the gross income is $10,000 or more, or",
     "to cases where the taxpayer itemizes his deductions or where the taxpayer claims a reduced standard deduction by reason of section 63(c)(5).",
     "Such regulations shall provide for the application of this section in the case of husband and wife, including provisions determining when a joint return under this section may be permitted or required, whether the liability shall be joint and several, and whether one spouse may make return under this section and the other without regard to this section."]
  -- US:6017
  | .reportSelfEmployment =>
    ["Every individual (other than a nonresident alien individual) having net earnings from self-employment of $400 or more for the taxable year shall make a return with respect to the self-employment tax imposed by chapter 2. In the case of a husband and wife filing a joint return under section 6013, the tax imposed by chapter 2 shall not be computed on the aggregate income but shall be the sum of the taxes computed under such chapter on the separate self-employment income of each spouse."]
  -- US:6018
  | .executorReports =>
    ["In all cases where the gross estate at the death of a citizen or resident exceeds the basic exclusion amount in effect under section 2010(c) for the calendar year which includes the date of death, the executor shall make a return with respect to the estate tax imposed by subtitle B.",
     "In the case of the estate of every nonresident not a citizen of the United States if that part of the gross estate which is situated in the United States exceeds $60,000, the executor shall make a return with respect to the estate tax imposed by subtitle B.",
     "The amount applicable under paragraph (1) and the amount set forth in paragraph (2) shall each be reduced (but not below zero) by the sum of—",
     "the amount of the adjusted taxable gifts (within the meaning of section 2001(b)) made by the decedent after December 31, 1976 , plus",
     "the aggregate amount allowed as a specific exemption under section 2521 (as in effect before its repeal by the Tax Reform Act of 1976) with respect to gifts made by the decedent after September 8, 1976 .",
     "If the executor is unable to make a complete return as to any part of the gross estate of the decedent, he shall include in his return a description of such part and the name of every person holding a legal or beneficial interest therein. Upon notice from the Secretary such person shall in like manner make a return as to such part of the gross estate."]
  -- US:6019
  | .annualGifts =>
    ["Any individual who in any calendar year makes any transfer by gift other than—",
     "a transfer which under subsection (b) or (e) of section 2503 is not to be included in the total amount of gifts for such year,",
     "a transfer of an interest with respect to which a deduction is allowed under section 2523, or",
     "a transfer with respect to which a deduction is allowed under section 2522 but only if—",
     "such transfer is of the donor’s entire interest in the property transferred, and",
     "no other interest in such property is or has been transferred (for less than adequate and full consideration in money or money’s worth) from the donor to a person, or for a use, not described in subsection (a) or (b) of section 2522, or",
     "such transfer is described in section 2522(d),",
     "shall make a return for such year with respect to the gift tax imposed by subtitle B."]
  -- CA:18501@RTC18501.201650102
  | .stateIncomeReport =>
    ["(a) Every individual taxable under Part 10 (commencing with Section 17001) shall make a return to the Franchise Tax Board, stating specifically the items of the individual’s gross income from all sources and the deductions and credits allowable, if the individual has any of the following for the taxable year:",
     "(1) An adjusted gross income from all sources in excess of eight thousand dollars ($8,000), if single.",
     "(2) An adjusted gross income from all sources in excess of sixteen thousand dollars ($16,000), if married or in a registered domestic partnership.",
     "(3) A gross income from all sources in excess of ten thousand dollars ($10,000), if single, and twenty thousand dollars ($20,000), if married or in a registered domestic partnership, regardless of the amount of adjusted gross income.",
     "(4) In the case of an individual described in Section 63(c)(5) of the Internal Revenue Code, relating to limitation on basic standard deduction in the case of certain dependents, a gross income from all sources that exceeds the amount of the standard deduction allowed under that section.",
     "(b) If spouses have for the taxable year an adjusted gross income from all sources in excess of sixteen thousand dollars ($16,000) or a gross income from all sources in excess of twenty thousand dollars ($20,000), each spouse shall make a return or the income of each shall be included on a single joint return as otherwise provided in this article.",
     "(c) For any individual described in paragraph (1) or (2), the Franchise Tax Board shall recompute the amounts provided in subdivision (b) and paragraphs (1) to (3), inclusive, of subdivision (a) as follows:",
     "(1) For any individual eligible to claim the credit described in subdivision (c) of Section 17054, the Franchise Tax Board shall increase the income amounts described in subdivision (b) and paragraphs (1) to (3), inclusive, of subdivision (a), as adjusted by subdivision (d), by the quotient provided by dividing the credit described in subdivision (c) of Section 17054, as adjusted in subdivision (i) of Section 17054, by 2 percent.",
     "(2) For any individual or spouses eligible to claim the credit described in subdivision (d) of Section 17054, the Franchise Tax Board shall increase the income amounts described in subdivision (b) or paragraphs (1) to (3), inclusive, of subdivision (a), as adjusted by subdivision (d), by the quotient provided by dividing each credit described in subdivision (d) of Section 17054, as adjusted in subdivision (i) of Section 17054, by the following:",
     "(A) If the individual or spouses are not eligible to claim the credit allowed in subdivision (c) of Section 17054, 3 percent for the first dependent credit and 4 percent for the second dependent credit, if any.",
     "(B) If the individual or spouses are eligible to claim the credit allowed in subdivision (c) of Section 17054, 4 percent for the first dependent credit and 5 percent for the second dependent credit, if any.",
     "(d) For each taxable year beginning on or after January 1, 1996, the Franchise Tax Board shall recompute the income amounts prescribed in paragraphs (1) to (3), inclusive, of subdivision (a) and in subdivision (b), as follows:",
     "(1) The Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
     "(2) The Franchise Tax Board shall do both of the following:",
     "(A) Compute an inflation adjustment factor by adding 100 percent to the percentage change figure that is furnished pursuant to paragraph (1) and dividing the result by 100.",
     "(B) Multiply the income amounts for the preceding taxable year by the inflation adjustment factor determined in subparagraph (A) and round off the resulting products to the nearest one dollar ($1).",
     "(e) The changes to subdivision (c) made by the act adding this subdivision shall apply to each taxable year beginning on or after January 1, 1999."]
  -- CA:18505@RTC18505.20008633
  | .reportForPrincipal =>
    ["Every fiduciary (except a receiver appointed by authority of law in possession of only a part of the property of an individual) taxable under Part 10 (commencing with Section 17001) shall make a return, which shall contain or be verified by a written declaration that it is made under the penalties of perjury, for any of the following taxpayers for whom he or she acts, stating specifically the items of gross income of the taxpayer and the deductions and credits allowed for the taxable year:",
     "(a) Every individual having an adjusted gross income from all sources in excess of eight thousand dollars ($8,000), if single.",
     "(b) Every individual having an adjusted gross income from all sources in excess of sixteen thousand dollars ($16,000), if married.",
     "(c) Every individual having a gross income from all sources in excess of ten thousand dollars ($10,000), if single, and twenty thousand dollars ($20,000), if married, regardless of the amount of adjusted gross income.",
     "(d) Every estate having a net income from all sources in excess of one thousand dollars ($1,000).",
     "(e) Every trust (not treated as a corporation under Section 23038) having a net income from all sources in excess of one hundred dollars ($100).",
     "(f) Every estate or trust (not treated as a corporation under Section 23038) having a gross income from all sources in excess of ten thousand dollars ($10,000), regardless of the amount of the net income.",
     "(g) Every decedent, for the year in which death occurred, and for prior years, if returns for those years should have been filed but have not been filed by the decedent, under the rules and regulations that the Franchise Tax Board may prescribe."]
  -- CA:18505.3@RTC18505.3.20008634
  | .reportDecedent =>
    ["If an individual is deceased, the return of that individual required under Section 18501 shall be made by his or her executor, administrator, or other person charged with property of that decedent."]
  -- CA:18505.6@RTC18505.6.20008631
  | .reportIncapacity =>
    ["If an individual is unable to make a return required under Section 18501, the return of that individual shall be made by a duly authorized agent, his or her committee, guardian, fiduciary, or other person charged with the care of the person or property of the individual. The preceding sentence shall not apply in the case of a receiver appointed by authority of law in possession of only a part of the property of an individual."]
  -- CA:18506@RTC18506.19933126
  | .exemptTrustReturn =>
    ["A trust that qualifies under Section 401(a) of the Internal Revenue Code and which is exempt is not required to file a return unless it changes the character of its organization, the purpose for which it was organized, or its method of operation or unless the trust has unrelated business taxable income. Where an exempt trust has unrelated business taxable income which exceeds one thousand dollars ($1,000) it shall file a return, verified by an executive officer under penalties of perjury in the form prescribed by the Franchise Tax Board on or before the 15th day of the fourth month following the close of the taxable year."]
  -- CA:18508@RTC18508.20008636
  | .severalFiduciaries =>
    ["(a) Returns of an estate, a trust, or an estate of an individual under Chapter 7 or Chapter 11 of Title 11 of the United States Code shall be made by the fiduciary thereof.",
     "(b) Under the rules and regulations that the Franchise Tax Board may prescribe, a return made by one of two or more joint fiduciaries shall be sufficient compliance with the requirements of Section 18501. A return made pursuant to this subdivision shall contain a statement that the fiduciary has sufficient knowledge of the affairs of the person for whom the return is made to enable him or her to make the return, and that the return is, to the best of his or her knowledge and belief, true and correct."]
  -- CA:18509@RTC18509.19933126
  | .responsibilitiesOfFiduciary =>
    ["Any fiduciary required to make a return under Section 18505 is subject to all the provisions of Part 10 (commencing with Section 17001) and this part that apply to individuals."]
  -- CA:18542@RTC18542.19933126
  | .charitiesOnSchedule =>
    ["Notwithstanding any other provision of law, the Franchise Tax Board may design tax returns to provide for the designation of contributions to specified funds, as otherwise provided by law, on a separate schedule which shall be attached to the primary return form."]
  -- CA:18543@RTC18543.20221702
  | .lowCostCoverage =>
    ["For taxable years beginning on or after January 1, 2023, the Franchise Tax Board shall include a checkbox for a taxpayer to indicate on their individual income tax return that they are interested in no-cost or low-cost health care coverage and authorize the Franchise Tax Board to share information from their tax return with the California Health Benefit Exchange for purposes of providing notification under subdivision (b) of Section 100720 of the Government Code."]
  -- CA:18544@RTC18544.20235731
  | .annualOrganQuestion =>
    ["(a) For each taxable year beginning on or after January 1, 2025, the Franchise Tax Board shall include checkboxes on resident income tax returns to allow individuals, including spouses filing a joint return, heads of households, or surviving spouses, to provide written consent for Donate Life California to enroll the individual in the Donate Life California Organ and Tissue Donor Registry and for the Franchise Tax Board to share the individual’s information, as described in Section 19572.5, with Donate Life California for purposes of administering that registry. The individual’s written consent to have their information shared with Donate Life California shall be valid for one year from the date the return is signed.",
     "(b) The Franchise Tax Board shall enter into a memorandum of understanding with the Donate Life California Organ and Tissue Donor Registry for purposes of mutually agreeing on the language to be used on the returns pursuant to subdivision (a).",
     "(c) For purposes of this section, “Donate Life California Organ and Tissue Donor Registry” means the registry established pursuant to Section 7150.90 of the Health and Safety Code."]
  -- CA:19572.5@RTC19572.5.20235732
  | .registryDisclosure =>
    ["(a) Commencing January 1, 2026, notwithstanding Section 19542, the Franchise Tax Board shall annually provide to Donate Life California all of the following information from every resident income tax return that provides the individual’s written consent to enroll in the Donate Life California Organ and Tissue Donor Registry and to share the individual’s information with Donate Life California for purposes of that registry, as described in Section 18544:",
     "(1) The individual’s name.",
     "(2) The individual’s address.",
     "(3) The individual’s date of birth.",
     "(4) The last four digits of the individual’s social security number.",
     "(b) Donate Life California shall use the information received from the Franchise Tax Board, as described in paragraph (1), only for purposes of administering the Donate Life California Organ and Tissue Donor Registry.",
     "(c) Donate Life California shall add individuals consenting to enrollment in the Donate Life California Organ and Tissue Donor Registry pursuant to Section 18544 to that registry within 30 days of receiving the individual’s information from the Franchise Tax Board.",
     "(d) By January 1, 2025, the Franchise Tax Board and Donate Life California shall enter into a data sharing agreement that is consistent with this section.",
     "(e) For purposes of this section, “Donate Life California” means the nonprofit organization established and designated as the California Organ and Tissue Donor Registrar pursuant to Section 7150.90 of the Health and Safety Code."]
  -- CA:18551@RTC18551.19933126
  | .withholdingReturns =>
    ["Section 13021 of the Unemployment Insurance Code sets forth requirements for the filing of returns and payment of tax by every employer required to withhold any personal income tax on wages."]
  -- US:6071
  | .documentTimes =>
    ["When not otherwise provided for by this title, the Secretary shall by regulations prescribe the time for filing any return, statement, or other document required by this title or by regulations.",
     "Returns made under subpart B of part III of this subchapter (other than returns and statements required to be filed with respect to nonemployee compensation) which are filed electronically shall be filed on or before March 31 of the year following the calendar year to which such returns relate.",
     "Forms W–2 and W–3 and any returns or statements required by the Secretary to report nonemployee compensation shall be filed on or before January 31 of the year following the calendar year to which such returns relate.",
     "For payment of special taxes before engaging in certain trades and businesses, see section 4901 and section 5732."]
  -- US:6072
  | .incomeTimes =>
    ["In the case of returns under section 6012, 6013, or 6017 (relating to income tax under subtitle A), returns made on the basis of the calendar year shall be filed on or before the 15th day of April following the close of the calendar year and returns made on the basis of a fiscal year shall be filed on or before the 15th day of the fourth month following the close of the fiscal year, except as otherwise provided in the following subsections of this section.",
     "Returns of partnerships under section 6031 and returns of S corporations under sections 6012 and 6037 made on the basis of the calendar year shall be filed on or before the 15th day of March following the close of the calendar year, and such returns made on the basis of a fiscal year shall be filed on or before the 15th day of the third month following the close of the fiscal year. Returns required for a taxable year by section 6011(c)(2) (relating to returns of a DISC) shall be filed on or before the fifteenth day of the ninth month following the close of the taxable year.",
     "Returns made by nonresident alien individuals (other than those whose wages are subject to withholding under chapter 24) and foreign corporations (other than those having an office or place of business in the United States or a former FSC (as defined in section 922 as in effect before its repeal by the FSC Repeal and Extraterritorial Income Exclusion Act of 2000)) under section 6012 on the basis of a calendar year shall be filed on or before the 15th day of June following the close of the calendar year and such returns made on the basis of a fiscal year shall be filed on or before the 15th day of the 6th month following the close of the fiscal year.",
     "In the case of an income tax return of—",
     "an exempt cooperative association described in section 1381(a)(1), or",
     "an organization described in section 1381(a)(2) which is under an obligation to pay patronage dividends (as defined in section 1388(a)) in an amount equal to at least 50 percent of its net earnings from business done with or for its patrons, or which paid patronage dividends in such an amount out of the net earnings from business done with or for patrons during the most recent taxable year for which it had such net earnings,",
     "a return made on the basis of a calendar year shall be filed on or before the 15th day of September following the close of the calendar year, and a return made on the basis of a fiscal year shall be filed on or before the 15th day of the 9th month following the close of the fiscal year.",
     "In the case of an income tax return of an organization exempt from taxation under section 501(a) (other than an employees’ trust described in section 401(a)), a return shall be filed on or before the 15th day of the 5th month following the close of the taxable year."]
  -- US:6075
  | .transferCutoff =>
    ["Returns made under section 6018(a) (relating to estate taxes) shall be filed within 9 months after the date of the decedent’s death.",
     "Returns made under section 6019 (relating to gift taxes) shall be filed on or before the 15th day of April following the close of the calendar year.",
     "Any extension of time granted the taxpayer for filing the return of income taxes imposed by subtitle A for any taxable year which is a calendar year shall be deemed to be also an extension of time granted the taxpayer for filing the return under section 6019 for such calendar year.",
     "Notwithstanding paragraphs (1) and (2), the time for filing the return made under section 6019 for the calendar year which includes the date of death of the donor shall not be later than the time (including extensions) for filing the return made under section 6018 (relating to estate tax returns) with respect to such donor."]
  -- US:6081
  | .extensionGranted =>
    ["The Secretary may grant a reasonable extension of time for filing any return, declaration, statement, or other document required by this title or by regulations. Except in the case of taxpayers who are abroad, no such extension shall be for more than 6 months.",
     "An extension of 6 months for the filing of the return of income taxes imposed by subtitle A shall be allowed any corporation if, in such manner and at such time as the Secretary may by regulations prescribe, there is filed on behalf of such corporation the form prescribed by the Secretary, and if such corporation pays, on or before the date prescribed for payment of the tax, the amount properly estimated as its tax; but this extension may be terminated at any time by the Secretary by mailing to the taxpayer notice of such termination at least 10 days prior to the date for termination fixed in such notice. In the case of any return for a taxable year of a C corporation which ends on December 31 and begins before January 1, 2026 , the first sentence of this subsection shall be applied by substituting “5 months” for “6 months”. In the case of any return for a taxable year of a C corporation which ends on June 30 and begins before January 1, 2026 , the first sentence of this subsection shall be applied by substituting “7 months” for “6 months”.",
     "For time for performing certain acts postponed by reason of war, see section 7508, and by reason of Presidentially declared disaster or terroristic or military action, see section 7508A."]
  -- US:6151
  | .payAtFiling =>
    ["Except as otherwise provided in this subchapter, when a return of tax is required under this title or regulations, the person required to make such return shall, without assessment or notice and demand from the Secretary, pay such tax to the internal revenue officer with whom the return is filed, and shall pay such tax at the time and place fixed for filing the return (determined without regard to any extension of time for filing the return).",
     "If the taxpayer elects under section 6014 not to show the tax on the return, the amount determined by the Secretary as payable shall be paid within 30 days after the mailing by the Secretary to the taxpayer of a notice stating such amount and making demand therefor.",
     "For authority of the Secretary to require payments to Government depositaries, see section 6302(c).",
     "In any case in which a tax is required to be paid on or before a certain date, or within a certain period, any reference in this title to the date fixed for payment of such tax shall be deemed a reference to the last day fixed for such payment (determined without regard to any extension of time for paying the tax)."]
  -- US:7503
  | .firstBusinessDay =>
    ["When the last day prescribed under authority of the internal revenue laws for performing any act falls on Saturday, Sunday, or a legal holiday, the performance of such act shall be considered timely if it is performed on the next succeeding day which is not a Saturday, Sunday, or a legal holiday. For purposes of this section, the last day for the performance of any act shall be determined by including any authorized extension of time; the term “legal holiday” means a legal holiday in the District of Columbia; and in the case of any return, statement, or other document required to be filed, or any other act required under authority of the internal revenue laws to be performed, at any office of the Secretary or at any other office of the United States or any agency thereof, located outside the District of Columbia but within an internal revenue district, the term “legal holiday” also means a Statewide legal holiday in the State where such office is located."]
  -- CA:18566@RTC18566.19933126
  | .californiaYearEnd =>
    ["Returns filed under this article on the basis of the calendar year shall be filed on or before the 15th day of April following the close of the calendar year. Returns made on the basis of a fiscal year shall be filed on or before the fifteenth day of the fourth month following the close of the fiscal year."]
  -- CA:18567@RTC18567.20172113
  | .californiaExtension =>
    ["(a) (1) The Franchise Tax Board may grant a reasonable extension of time for filing any return, declaration, statement, or other document required by Part 10 (commencing with Section 17001) or this part in the manner and form as the Franchise Tax Board may determine. Except as provided in paragraph (2), no extension shall be for more than six months.",
     "(2) (A) In the case of a taxpayer residing or traveling abroad, returns shall be filed no later than the 15th day of the sixth month following the close of the taxable year, unless the requirements for extension have been fulfilled on or before that date.",
     "(B) In the case of a partnership required to file a return under Section 18633 or 18633.5, the extension shall be for no more than seven months.",
     "(b) An extension of time granted pursuant to this section is not an extension of time for payment of tax required to be paid on or before the due date of the return without regard to extension. Underpayment of tax penalties shall be imposed as provided by law without regard to any extension granted under this section.",
     "(c) A reasonable extension for payment of tax required by this part may be granted by the Franchise Tax Board whenever in its judgment good cause exists.",
     "(d) The amendments made to this section by the act adding this subdivision shall apply to returns required to be filed for taxable years beginning on or after January 1, 2017."]
  -- US:7508
  | .combatPeriod =>
    ["In the case of an individual serving in the Armed Forces of the United States, or serving in support of such Armed Forces, in an area designated by the President of the United States by Executive order as a “combat zone” for purposes of section 112, or when deployed outside the United States away from the individual’s permanent duty station while participating in an operation designated by the Secretary of Defense as a contingency operation (as defined in section 101(a)(13) of title 10 , United States Code) or which became such a contingency operation by operation of law, at any time during the period designated by the President by Executive order as the period of combatant activities in such zone for purposes of such section or at any time during the period of such contingency operation, or hospitalized as a result of injury received while serving in such an area or operation during such time, the period of service in such area or operation, plus the period of continuous qualified hospitalization attributable to such injury, and the next 180 days thereafter, shall be disregarded in determining, under the internal revenue laws, in respect of any tax liability (including any interest, penalty, additional amount, or addition to the tax) of such individual—",
     "Whether any of the following acts was performed within the time prescribed therefor:",
     "Filing any return of income, estate, gift, employment, or excise tax;",
     "Payment of any income, estate, gift, employment, or excise tax or any installment thereof or of any other liability to the United States in respect thereof;",
     "Filing a petition with the Tax Court, or filing a notice of appeal from a decision of the Tax Court;",
     "Allowance of a credit or refund of any tax;",
     "Filing a claim for credit or refund of any tax;",
     "Bringing suit upon any such claim for credit or refund;",
     "Assessment of any tax;",
     "Giving or making any notice or demand for the payment of any tax, or with respect to any liability to the United States in respect of any tax;",
     "Collection, by the Secretary, by levy or otherwise, of the amount of any liability in respect of any tax;",
     "Bringing suit by the United States, or any officer on its behalf, in respect of any liability in respect of any tax or in respect of any erroneous refund; and",
     "Any other act required or permitted under the internal revenue laws specified by the Secretary;",
     "The amount of any credit or refund; and",
     "Any certification of a seriously delinquent tax debt under section 7345.",
     "Subsection (a) shall not apply for purposes of determining the amount of interest on any overpayment of tax.",
     "If an individual is entitled to the benefits of subsection (a) with respect to any return and such return is timely filed (determined after the application of such subsection), subsections (b)(3) and (e) of section 6611 shall not apply.",
     "The provisions of this section shall apply to the spouse of any individual entitled to the benefits of subsection (a). Except in the case of the combat zone designated for purposes of the Vietnam conflict, the preceding sentence shall not cause this section to apply for any spouse for any taxable year beginning more than 2 years after the date designated under section 112 as the date of termination of combatant activities in a combat zone.",
     "The period of service in the area or contingency operation referred to in subsection (a) shall include the period during which an individual entitled to benefits under subsection (a) is in a missing status, within the meaning of section 6013(f)(3).",
     "Notwithstanding the provisions of subsection (a), any action or proceeding authorized by section 6851 (regardless of the taxable year for which the tax arose), chapter 70, or 71, as well as any other action or proceeding authorized by law in connection therewith, may be taken, begun, or prosecuted. In any other case in which the Secretary determines that collection of the amount of any assessment would be jeopardized by delay, the provisions of subsection (a) shall not operate to stay collection of such amount by levy or otherwise as authorized by law. There shall be excluded from any amount assessed or collected pursuant to this paragraph the amount of interest, penalty, additional amount, and addition to the tax, if any, in respect of the period disregarded under subsection (a). In any case to which this paragraph relates, if the Secretary is required to give any notice to or make any demand upon any person, such requirement shall be deemed to be satisfied if the notice or demand is prepared and signed, in any case in which the address of such person last known to the Secretary is in an area for which United States post offices under instructions of the Postmaster General are not, by reason of the combatant activities, accepting mail for delivery at the time the notice or demand is signed. In such case the notice or demand shall be deemed to have been given or made upon the date it is signed.",
     "The assessment or collection of any internal revenue tax or of any liability to the United States in respect of any internal revenue tax, or any action or proceeding by or on behalf of the United States in connection therewith, may be made, taken, begun, or prosecuted in accordance with law, without regard to the provisions of subsection (a), unless prior to such assessment collection, action, or proceeding it is ascertained that the person concerned is entitled to the benefits of subsection (a).",
     "With respect to any period of continuous qualified hospitalization described in subsection (a) and the next 180 days thereafter, subsection (a) shall not apply in the application of section 6502.",
     "Any individual who performed Desert Shield services (and the spouse of such individual) shall be entitled to the benefits of this section in the same manner as if such services were services referred to in subsection (a).",
     "For purposes of this subsection, the term “Desert Shield services” means any services in the Armed Forces of the United States or in support of such Armed Forces if—",
     "such services are performed in the area designated by the President pursuant to this subparagraph as the “Persian Gulf Desert Shield area”, and",
     "such services are performed during the period beginning on August 2, 1990 , and ending on the date on which any portion of the area referred to in subparagraph (A) is designated by the President as a combat zone pursuant to section 112.",
     "For purposes of subsection (a), the term “qualified hospitalization” means—",
     "any hospitalization outside the United States, and",
     "any hospitalization inside the United States, except that not more than 5 years of hospitalization may be taken into account under this paragraph.",
     "Paragraph (2) shall not apply for purposes of applying this section with respect to the spouse of an individual entitled to the benefits of subsection (a)."]
  -- CA:18571@RTC18571.200569141
  | .stateAdoptsCombat =>
    ["(a) The provisions of Section 7508 of the Internal Revenue Code, relating to time for performing certain acts postponed by reason of service in a combat zone or contingency operation, shall apply except as otherwise provided.",
     "(b) Section 7508(e)(1) of the Internal Revenue Code, relating to tax in jeopardy, etc., is modified to refer to jeopardy assessments and liens authorized under this part, in lieu of the references to Section 6851 and Chapter 70 or 71 of the Internal Revenue Code.",
     "(c) Notwithstanding Section 17034, this section shall be operative without regard to taxable years and shall be operative with respect to any actions specified in Section 18570 that are required or permitted to be taken on or after August 2, 1990."]
  -- CA:18570@RTC18570.19933126
  | .stateAbroad =>
    ["(a) In the case of an individual who is serving as a member of the armed forces of the United States or any auxiliary branch thereof, or the merchant marine, beyond the boundaries of the United States, the Franchise Tax Board shall automatically grant, without application being made therefor, an extension of time, free from interest and penalties, for filing the return (except income withheld at source), for payment of the tax (except income withheld at source), for taking any of the steps required by Sections 19041, 19045, 19306, 19324, and 19331, until 180 days after his or her return to the United States.",
     "(b) “United States,” as used in subdivision (a), means the 50 states of the United States and the District of Columbia.",
     "(c) This section shall also apply to the spouse of any individual described in subdivision (a)."]
  -- US:7508A
  | .federalDisaster =>
    ["In the case of a taxpayer determined by the Secretary to be affected by a federally declared disaster (as defined by section 165(i)(5)(A)), a significant fire, or a terroristic or military action (as defined in section 692(c)(2)), the Secretary may specify a period of up to 1 year that may be disregarded in determining, under the internal revenue laws, in respect of any tax liability of such taxpayer—",
     "whether any of the acts described in paragraph (1) of section 7508(a) were performed within the time prescribed therefor (determined without regard to extension under any other provision of this subtitle for periods after the date (determined by the Secretary) of such disaster, fire, or action),",
     "the amount of any interest, penalty, additional amount, or addition to the tax for periods after such date, and",
     "the amount of any credit or refund.",
     "In the case of a pension or other employee benefit plan, or any sponsor, administrator, participant, beneficiary, or other person with respect to such plan, affected by a disaster, fire, or action described in subsection (a), the Secretary may specify a period of up to 1 year which may be disregarded in determining the date by which any action is required or permitted to be completed under this title. No plan shall be treated as failing to be operated in accordance with the terms of the plan solely as the result of disregarding any period by reason of the preceding sentence.",
     "The Secretary (after consultation with the Administrator of the Federal Emergency Management Agency) may, upon the written request of the Governor of a State (or the Mayor, in the case of the District of Columbia), apply the rules of subsections (a) and (b) to a qualified State declared disaster in the same manner as a disaster, fire, or action otherwise described in subsection (a).",
     "For purposes of this section, the term “qualified State declared disaster” means, with respect to any State, any natural catastrophe (including any hurricane, tornado, storm, high water, winddriven water, tidal wave, tsunami, earthquake, volcanic eruption, landslide, mudslide, snowstorm, or drought), or, regardless of cause, any fire, flood, or explosion, in any part of the State, which in the determination of the Governor of such State (or the Mayor, in the case of the District of Columbia) causes damage of sufficient severity and magnitude to warrant the application of the rules of this section.",
     "For purposes of this section, the term “State” includes the District of Columbia, the Commonwealth of Puerto Rico, the Virgin Islands, Guam, American Samoa, and the Commonwealth of the Northern Mariana Islands.",
     "The rules of section 7508(b) shall apply for purposes of this section.",
     "In the case of any qualified taxpayer, the period—",
     "beginning on the earliest incident date specified in the declaration to which the disaster area referred to in paragraph (2) relates, and",
     "ending on the date which is 120 days after the later of such earliest incident date described in subparagraph (A) or the date such declaration was issued,",
     "shall be disregarded in determining, under the internal revenue laws, in respect of any tax liability of such qualified taxpayer, whether any of the acts described in subparagraphs (A) through (F) of section 7508(a)(1) were performed within the time prescribed therefor (determined without regard to extension under any other provision of this subtitle for periods after the date determined under subparagraph (B)).",
     "For purposes of this subsection, the term “qualified taxpayer” means—",
     "any individual whose principal residence (for purposes of section 1033(h)(4)) is located in a disaster area,",
     "any taxpayer if the taxpayer’s principal place of business (other than the business of performing services as an employee) is located in a disaster area,",
     "any individual who is a relief worker affiliated with a recognized government or philanthropic organization and who is assisting in a disaster area,",
     "any taxpayer whose records necessary to meet a deadline for an act described in section 7508(a)(1) are maintained in a disaster area,",
     "any individual visiting a disaster area who was killed or injured as a result of the disaster, and",
     "solely with respect to a joint return, any spouse of an individual described in any preceding subparagraph of this paragraph.",
     "For purposes of this subsection, the term “disaster area” means an area in which a major disaster for which the President provides financial assistance under section 408 of the Robert T. Stafford Disaster Relief and Emergency Assistance Act ( 42 U.S.C. 5174 ) occurs.",
     "In the case of any person described in subsection (b), a rule similar to the rule of paragraph (1) shall apply for purposes of subsection (b) with respect to—",
     "making contributions to a qualified retirement plan (within the meaning of section 4974(c)) under section 219(f)(3), 404(a)(6), 404(h)(1)(B), or 404(m)(2),",
     "making distributions under section 408(d)(4),",
     "recharacterizing contributions under section 408A(d)(6), and",
     "making a rollover under section 402(c), 403(a)(4), 403(b)(8), or 408(d)(3).",
     "Any period described in paragraph (1) with respect to any person (including by reason of the application of paragraph (4)) shall be in addition to (or concurrent with, as the case may be) any period specified under subsection (a) or (b) with respect to such person.",
     "For purposes of paragraph (1), in the case of multiple declarations relating to a disaster area which are issued within a 120-day period, a separate period shall be determined under such paragraph with respect to each such declaration.",
     "For purposes of this section, the term “significant fire” means any fire with respect to which assistance is provided under section 420 of the Robert T. Stafford Disaster Relief and Emergency Assistance Act.",
     "For purposes of section 6511(b)(2)(A), any period disregarded under this section with respect to the time prescribed for filing any return of tax shall be treated as an extension of time for filing such return."]
  -- CA:18572@RTC18572.20243428
  | .stateDisaster =>
    ["(a) Section 7508A of the Internal Revenue Code, relating to postponement of certain tax-related deadlines, shall apply, except as otherwise provided.",
     "(b) Section 7508A of the Internal Revenue Code, relating to postponement of certain tax-related deadlines, shall apply to a taxpayer determined by the Director of Finance to be affected by a state of emergency declared by the Governor.",
     "(c) Notwithstanding any other provision of law, the postponement of certain tax-related deadlines under this section shall be determined by the Director of Finance.",
     "(d) (1) Section 7508A of the Internal Revenue Code, relating to postponement of certain tax-related deadlines, shall apply to an impacted taxpayer, during an additional relief period, that requests relief pursuant to this section.",
     "(2) For purposes of this subdivision, the following definitions shall apply:",
     "(A) “Additional relief period” means the period beginning on the date the state postponement period expires, if any, and ending on the date the federal postponement period expires.",
     "(B) “Federal postponement period” means the postponement period as defined in Section 301.7508A-1(d)(3) of Title 26 of the Code of Federal Regulations.",
     "(C) “Impacted taxpayer” means a taxpayer that meets both of the following:",
     "(i) Otherwise qualifies for relief under subdivision (a) or (b), but did not file their California tax return or make payments of tax or fee, as required under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, before the expiration of the state postponement period.",
     "(ii) Requests relief pursuant to this section in the form and manner prescribed by the Franchise Tax Board and shall, upon request, submit supporting documentation related to the declared disaster, pursuant to this section.",
     "(D) “State postponement period” means the postponement period determined by the Director of Finance pursuant to subdivision (c).",
     "(E) “Supporting documentation” means any of the following:",
     "(i) A letter from the Federal Emergency Management Agency that approves assistance to the impacted taxpayer pursuant to the federal Robert T. Stafford Disaster Relief and Emergency Assistance Act (42 U.S.C. Sec. 5121 et seq.).",
     "(ii) A determination of award letter from the Small Business Administration disaster loan program that approves assistance to the impacted taxpayer.",
     "(iii) A statement, signed under penalty of perjury, from a tax professional indicating the impacted taxpayer’s books and records that are necessary to meet a tax deadline were destroyed in the disaster area or jurisdiction for which the Governor has proclaimed a state of emergency.",
     "(iv) A law enforcement report issued to the impacted taxpayer, related to theft or looting due to lawlessness occurring during the disaster or emergency and in the disaster area or jurisdiction for which the Governor proclaimed a state of emergency.",
     "(v) An insurance claim submitted by or on behalf of the impacted taxpayer, related to the disaster or conditions of emergency.",
     "(vi) Verification of disaster relief related to housing assistance, property damage, employment, public health, mortgage assistance, or business operation received from a government entity, banking institution, or organization described in Section 501(c)(3) of the Internal Revenue Code.",
     "(e) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this section.",
     "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
     "(f) The amendments made to this section by the act adding this subdivision shall apply to any federally declared disaster or Governor-proclaimed state of emergency on or after the effective date of the act adding this subdivision."]
  -- US:6011
  | .federalMedium =>
    ["When required by regulations prescribed by the Secretary any person made liable for any tax imposed by this title, or with respect to the collection thereof, shall make a return or statement according to the forms and regulations prescribed by the Secretary. Every person required to make a return or statement shall include therein the information required by such forms or regulations.",
     "The Secretary is authorized to require such information with respect to persons subject to the taxes imposed by chapter 21 or chapter 24 as is necessary or helpful in securing proper identification of such persons.",
     "A DISC, former DISC, or former FSC (as defined in section 922 as in effect before its repeal by the FSC Repeal and Extraterritorial Income Exclusion Act of 2000) shall for the taxable year—",
     "furnish such information to persons who were shareholders at any time during such taxable year, and to the Secretary, and",
     "keep such records, as may be required by regulations prescribed by the Secretary.",
     "A DISC shall file for the taxable year such returns as may be prescribed by the Secretary by forms or regulations.",
     "The Secretary may by regulations require any individual who receives allowances which are excluded from gross income under section 912 for any taxable year to include on his return of the taxes imposed by subtitle A for such taxable year such information with respect to the amount and type of such allowances as the Secretary determines to be appropriate.",
     "The Secretary shall prescribe regulations providing standards for determining which returns must be filed on magnetic media or in other machine-readable form. Except as provided in paragraph (3), the Secretary may not require returns of any tax imposed by subtitle A on individuals, estates, and trusts to be other than on paper forms supplied by the Secretary.",
     "In prescribing regulations under paragraph (1), the Secretary—",
     "shall not require any person to file returns on magnetic media unless such person is required to file at least the applicable number of returns during the calendar year, and",
     "shall take into account (among other relevant factors) the ability of the taxpayer to comply at reasonable cost with the requirements of such regulations.",
     "The Secretary shall require that any individual income tax return prepared by a tax return preparer be filed on magnetic media if—",
     "such return is filed by such tax return preparer, and",
     "such tax return preparer is a specified tax return preparer for the calendar year during which such return is filed.",
     "For purposes of this paragraph, the term “specified tax return preparer” means, with respect to any calendar year, any tax return preparer unless such preparer reasonably expects to file 10 or fewer individual income tax returns during such calendar year.",
     "For purposes of this paragraph, the term “individual income tax return” means any return of the tax imposed by subtitle A on individuals, estates, or trusts.",
     "The Secretary may waive the requirement of subparagraph (A) if the Secretary determines, on the basis of an application by the tax return preparer, that the preparer cannot meet such requirement by reason of being located in a geographic area which does not have access to internet service (other than dial-up or satellite service).",
     "The numerical limitation under paragraph (2)(A) shall not apply to any return filed by a financial institution (as defined in section 1471(d)(5)) with respect to tax for which such institution is made liable under section 1461 or 1474(a).",
     "For purposes of paragraph (2)(A), the applicable number shall be—",
     "except as provided in subparagraph (B), in the case of calendar years before 2021, 250,",
     "in the case of calendar year 2021, 100, and",
     "in the case of calendar years after 2021, 10.",
     "In the case of a partnership, for any calendar year before 2022, the applicable number shall be—",
     "in the case of calendar year 2018, 200,",
     "in the case of calendar year 2019, 150,",
     "in the case of calendar year 2020, 100, and",
     "in the case of calendar year 2021, 50.",
     "Notwithstanding paragraph (2)(A), the Secretary shall require partnerships having more than 100 partners to file returns on magnetic media.",
     "For purposes of applying the numerical limitation under paragraph (2)(A) to any return required under section 6058, information regarding each plan for which information is provided on such return shall be treated as a separate return.",
     "Notwithstanding paragraphs (1) and (2), any return filed by a qualified opportunity fund or qualified rural opportunity fund under section 6039K shall be filed on magnetic media or other machine-readable form.",
     "The Secretary is authorized to promote the benefits of and encourage the use of electronic tax administration programs, as they become available, through the use of mass communications and other means.",
     "The Secretary may implement procedures to provide for the payment of appropriate incentives for electronically filed returns.",
     "Any taxable party to a prohibited tax shelter transaction (as defined in section 4965(e)(1)) shall by statement disclose to any tax-exempt entity (as defined in section 4965(c)) which is a party to such transaction that such transaction is such a prohibited tax shelter transaction.",
     "Any organization required to file an annual return under this section which relates to any tax imposed by section 511 shall file such return in electronic form.",
     "For requirement that returns of income, estate, and gift taxes be made whether or not there is tax liability, see subparts B and C."]
  -- CA:18621.9@RTC18621.9.20034551
  | .stateMedium =>
    ["(a) If an income tax return preparer prepared more than 100 timely original individual income tax returns that were filed during any calendar year that began on and after January 1, 2003, and if in the current calendar year that income tax preparer prepares one or more acceptable individual income tax returns using tax preparation software, then, for that calendar year and for each subsequent calendar year thereafter, all acceptable individual income tax returns prepared by that income tax preparer shall be filed using electronic technology, as defined in Section 18621.5.",
     "(b) For purposes of this section:",
     "(1) “Income tax preparer” means a person that meets both of the following:",
     "(A) Any person that prepares, in exchange for compensation, or who employs another person to prepare, in exchange for compensation, any return for the tax imposed by Part 10 (commencing with Section 17001) (hereafter Part 10). A person that only performs those acts described in clauses (i) through (iv) of Section 7701(a)(36)(B) of the Internal Revenue Code, with respect to the preparation of a return for the tax imposed by Part 10, is not an income tax preparer for purposes of this section or for purposes of Section 19170.",
     "(B) Any person that prepares returns for the tax imposed by Part 10 that is also required, by this article, to include an identification number on any return prepared by that tax preparer for the tax imposed by Part 10.",
     "(2) “Original individual income tax return” means any return that is required, by Section 18501, to be made with respect to the tax imposed by Part 10. For purposes of subdivision (a), a “timely” original individual tax return means any original individual tax return that is filed, without regard to extensions, during the calendar year for which that tax return is required to be filed.",
     "(3) “Acceptable individual income tax return” means any original individual tax return that is authorized by the Franchise Tax Board to be filed using electronic technology, as defined in Section 18621.5. For purposes of this section, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any rule, notice, or guideline issued by the Franchise Tax Board that identifies a tax return as an acceptable individual income tax return.",
     "(4) “Tax preparation software” means any computer software program intended for accounting, tax return preparation, or tax compliance.",
     "(c) Subdivision (a) shall cease to apply to an income tax preparer if, during the previous calendar year, that income tax preparer prepared no more than 25 original individual income tax returns.",
     "(d) (1) This section applies to acceptable individual income tax returns required to be filed on and after January 1, 2004.",
     "(2) This section may not be interpreted to require electronic filing of acceptable individual income tax returns that are required to be filed before January 1, 2004."]
  -- CA:18621.10@RTC18621.10.20144785
  | .businessMedium =>
    ["(a) For taxable years beginning on or after January 1, 2014, if an acceptable return of a business entity was prepared using a tax preparation software, that return shall be filed using electronic technology in a form and manner prescribed by the Franchise Tax Board.",
     "(b) For purposes of this section:",
     "(1) “Acceptable return” means any original or amended return that is required to be filed pursuant to Article 2 (commencing with Section 18601), Section 18633, Section 18633.5, or Article 3 (commencing with Section 23771) of Chapter 4 of Part 11, other than the return for unrelated business taxable income required by Section 23771.",
     "(2) “Business entity” means a corporation, including an “S” corporation, an organization exempt from tax pursuant to Chapter 4 (commencing with Section 23701) of Part 11, a partnership, or a limited liability company.",
     "(3) “Tax preparation software” means any computer software program used to prepare an acceptable return or for use in tax compliance.",
     "(4) “Electronic technology” includes, but is not limited to, the Internet, cloud computing, or an electronic information delivery system.",
     "(5) “Technology constraints” means an inability of the tax preparation software used by a business entity to electronically file the acceptable return as required by this section as a result of the complex nature of the return or inadequacy of the software.",
     "(c) Any business entity required to file a return electronically under this section may annually request a waiver of the requirements of this section from the Franchise Tax Board with respect to an acceptable return filed for a taxable year. The Franchise Tax Board may grant a waiver if it determines the business entity is unable to comply with the requirements of this section due to, but not limited to, technology constraints, where compliance would result in undue financial burden, or due to circumstances that constitute reasonable cause, and not willful neglect, as applicable with respect to the penalty imposed under Section 19171.",
     "(d) This section applies to an acceptable return required to be filed on or after January 1, 2015."]
  -- US:6061
  | .signingOptions =>
    ["Except as otherwise provided by subsection (b) and sections 6062 and 6063, any return, statement, or other document required to be made under any provision of the internal revenue laws or regulations shall be signed in accordance with forms or regulations prescribed by the Secretary.",
     "The Secretary shall develop procedures for the acceptance of signatures in digital or other electronic form. Until such time as such procedures are in place, the Secretary may—",
     "waive the requirement of a signature for; or",
     "provide for alternative methods of signing or subscribing,",
     "a particular type or class of return, declaration, statement, or other document required or permitted to be made or written under internal revenue laws and regulations.",
     "Notwithstanding any other provision of law, any return, declaration, statement, or other document filed and verified, signed, or subscribed under any method adopted under paragraph (1)(B) shall be treated for all purposes (both civil and criminal, including penalties for perjury) in the same manner as though signed or subscribed.",
     "The Secretary shall publish guidance as appropriate to define and implement any waiver of the signature requirements or any method adopted under paragraph (1).",
     "Not later than 6 months after the date of the enactment of this subparagraph, the Secretary shall publish guidance to establish uniform standards and procedures for the acceptance of taxpayers’ signatures appearing in electronic form with respect to any request for disclosure of a taxpayer’s return or return information under section 6103(c) to a practitioner or any power of attorney granted by a taxpayer to a practitioner.",
     "For purposes of subparagraph (B), the term “practitioner” means any individual in good standing who is regulated under section 330 of title 31 , United States Code."]
  -- US:6062
  | .corporateSigner =>
    ["The return of a corporation with respect to income shall be signed by the president, vice-president, treasurer, assistant treasurer, chief accounting officer or any other officer duly authorized so to act. In the case of a return made for a corporation by a fiduciary pursuant to the provisions of section 6012(b)(3), such fiduciary shall sign the return. The fact that an individual’s name is signed on the return shall be prima facie evidence that such individual is authorized to sign the return on behalf of the corporation."]
  -- US:6063
  | .partnershipSigner =>
    ["The return of a partnership made under section 6031 shall be signed by any one of the partners. The fact that a partner’s name is signed on the return shall be prima facie evidence that such partner is authorized to sign the return on behalf of the partnership."]
  -- US:6064
  | .nameOnDocument =>
    ["The fact that an individual’s name is signed to a return, statement, or other document shall be prima facie evidence for all purposes that the return, statement, or other document was actually signed by him."]
  -- US:6065
  | .verification6065 =>
    ["Except as otherwise provided by the Secretary, any return, declaration, statement, or other document required to be made under any provision of the internal revenue laws or regulations shall contain or be verified by a written declaration that it is made under the penalties of perjury."]
  -- CA:18621@RTC18621.1994124341
  | .verifiedState =>
    ["Except as otherwise provided by the Franchise Tax Board and in Section 18621.5, any return, declaration, statement, or other document required to be made under any provision of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), this part, or any applicable regulation shall contain, or be verified by, a written declaration that it is made under the penalties of perjury. Those returns, and all other returns, declarations, statements, or other documents or copies thereof required, shall be in any form as the Franchise Tax Board may from time to time prescribe, including, but not limited to, on paper, on magnetic media pursuant to Section 19524, or by electronic technology or electronic imaging technology pursuant to Section 18621.5, and shall be filed with the Franchise Tax Board. The Franchise Tax Board shall prepare blank forms for the returns, declarations, statements, or other documents and shall distribute them throughout the state and furnish them upon application. Failure to receive or secure the form does not relieve any taxpayer from making any return, declaration, statement, or other document required."]
  -- CA:18621.5@RTC18621.5.199760510
  | .electronicState =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic technology shall be in a form as the Franchise Tax Board may prescribe and is not complete, and therefore not filed, unless an electronic filing declaration is signed by the taxpayer, in accordance with Section 18621 in the case of individuals, subdivision (a) of Section 18505 in the case of estates or trusts, corporations, or limited liability companies classified as corporations for California income tax purposes, subdivision (a) of Section 18633 in the case of a partnership, or Section 18633.5 in the case of limited liability companies classified as partnerships for California income tax purposes. The Franchise Tax Board may prescribe forms and instructions for requiring the electronic filing declaration to be retained by the preparer or taxpayer and may require the declaration to be furnished to the Franchise Tax Board upon request.",
     "(b) Notwithstanding any other provision of law, any return, declaration, statement, or other document otherwise required to be signed that is filed in a traditional medium and captured using electronic imaging technology shall be deemed to be a valid original document upon reproduction to paper form by the Franchise Tax Board.",
     "(c) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic technology in a form as required by the Franchise Tax Board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the Franchise Tax Board.",
     "(d) “Electronic imaging technology” means a system of microphotography, optical disk, or reproduction by other technique that does not permit additions, deletions, or changes to the original document. The system may include, but is not limited to, any magnetic media or other machine readable form.",
     "(e) “Traditional medium” means any return, declaration, statement, or other document required to be made pursuant to this article other than those made using electronic imaging technology.",
     "(f) “Electronic technology” includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:18621.7@RTC18621.7.200010846
  | .compulsoryDisclosure =>
    ["The Franchise Tax Board shall not approve for electronic filing any proprietary filing software or electronic tax preparation forms that require a taxpayer to consent to the disclosure of any information for which a consent to disclose is required by Section 17530.5 of the Business and Professions Code as a condition of access to that software or to those electronic tax preparation forms."]
  -- CA:18626@RTC18626.19958451
  | .electronicUnderChapter9 =>
    ["For purposes of Chapter 9 (commencing with Section 19701), which relates to criminal penalties in the case of fraudulent returns, the term “return” includes any return filed under this part using electronic technology pursuant to Section 18621.5."]
  -- US:6001
  | .requiredRecords =>
    ["Every person liable for any tax imposed by this title, or for the collection thereof, shall keep such records, render such statements, make such returns, and comply with such rules and regulations as the Secretary may from time to time prescribe. Whenever in the judgment of the Secretary it is necessary, he may require any person, by notice served upon such person or by regulations, to make such returns, render such statements, or keep such records, as the Secretary deems sufficient to show whether or not such person is liable for tax under this title. The only records which an employer shall be required to keep under this section in connection with charged tips shall be charge receipts, records necessary to comply with section 6053(c), and copies of statements furnished by employees under section 6053(a)."]
  -- US:6020
  | .officerPrepares =>
    ["If any person shall fail to make a return required by this title or by regulations prescribed thereunder, but shall consent to disclose all information necessary for the preparation thereof, then, and in that case, the Secretary may prepare such return, which, being signed by such person, may be received by the Secretary as the return of such person.",
     "If any person fails to make any return required by any internal revenue law or regulation made thereunder at the time prescribed therefor, or makes, willfully or otherwise, a false or fraudulent return, the Secretary shall make such return from his own knowledge and from such information as he can obtain through testimony or otherwise.",
     "Any return so made and subscribed by the Secretary shall be prima facie good and sufficient for all legal purposes."]
  -- US:6101
  | .requestedPeriod =>
    ["When not otherwise provided for by this title, the Secretary may by regulations prescribe the period for which, or the date as of which, any return, statement, or other document required by this title or by regulations, shall be made."]
  -- US:6060
  | .registrationOfPreparers =>
    ["Any person who employs a tax return preparer to prepare any return or claim for refund other than for such person at any time during a return period shall make a return setting forth the name, taxpayer identification number, and place of work of each tax return preparer employed by him at any time during such period. For purposes of this section, any individual who in acting as a tax return preparer is not the employee of another tax return preparer shall be treated as his own employer. The return required by this section shall be filed, in such manner as the Secretary may by regulations prescribe, on or before the first July 31 following the end of such return period.",
     "In lieu of the return required by subsection (a), the Secretary may approve an alternative reporting method if he determines that the necessary information is available to him from other sources.",
     "For purposes of subsection (a), the term “return period” means the 12-month period beginning on July 1 of each year."]
  -- US:6107
  | .preparerRetains =>
    ["Any person who is a tax return preparer with respect to any return or claim for refund shall furnish a completed copy of such return or claim to the taxpayer not later than the time such return or claim is presented for such taxpayer’s signature.",
     "Any person who is a tax return preparer with respect to a return or claim for refund shall, for the period ending 3 years after the close of the return period—",
     "retain a completed copy of such return or claim, or retain, on a list, the name and taxpayer identification number of the taxpayer for whom such return or claim was prepared, and",
     "make such copy or list available for inspection upon request by the Secretary.",
     "The Secretary shall prescribe regulations under which, in cases where 2 or more persons are tax return preparers with respect to the same return or claim for refund, compliance with the requirements of subsection (a) or (b), as the case may be, of one such person shall be deemed to be compliance with the requirements of such subsection by the other persons.",
     "For purposes of this section, the terms “return” and “claim for refund” have the respective meanings given to such terms by section 6696(e), and the term “return period” has the meaning given to such term by section 6060(c)."]
  -- CA:18625@RTC18625.19933126
  | .stateRetains =>
    ["An income tax return preparer shall furnish a copy of any state tax return to a taxpayer and retain information in accordance with Section 6107 of the Internal Revenue Code."]
  -- US:6102
  | .federalFractions =>
    ["The Secretary is authorized to provide with respect to any amount required to be shown on a form prescribed for any internal revenue return, statement, or other document, that if such amount of such item is other than a whole-dollar amount, either—",
     "the fractional part of a dollar shall be disregarded; or",
     "the fractional part of a dollar shall be disregarded unless it amounts to one-half dollar or more, in which case the amount (determined without regard to the fractional part of a dollar) shall be increased by $1.",
     "Any person making a return, statement, or other document shall be allowed, under regulations prescribed by the Secretary, to make such return, statement, or other document without regard to subsection (a).",
     "The provisions of subsections (a) and (b) shall not be applicable to items which must be taken into account in making the computations necessary to determine the amount required to be shown on a form, but shall be applicable only to such final amount."]
  -- CA:18623@RTC18623.19933126
  | .stateFractions =>
    ["(a) The Franchise Tax Board is authorized to provide, with respect to any amount required to be shown on any return, form, statement, or other document required to be filed with the Franchise Tax Board, that if the amount of the item is other than a whole dollar amount, either of the following shall apply:",
     "(1) The fractional part of a dollar shall be disregarded.",
     "(2) The fractional part of a dollar shall be disregarded unless it amounts to one-half dollar ($0.50) or more, in which case the amount (determined without regard to the fractional part of a dollar) shall be increased by one dollar ($1).",
     "(b) Any person making a return, statement, or other document shall be allowed, under regulations prescribed by the Franchise Tax Board, to make the return, statement, or other document without regard to subdivision (a).",
     "(c) Subdivisions (a) and (b) shall not be applicable to items which must be taken into account in making the computations necessary to determine the amount required to be shown on a form, but shall be applicable only to the final amount."]
  -- US:6203
  | .recordedAssessment =>
    ["The assessment shall be made by recording the liability of the taxpayer in the office of the Secretary in accordance with rules or regulations prescribed by the Secretary. Upon request of the taxpayer, the Secretary shall furnish the taxpayer a copy of the record of the assessment."]
  -- CA:18622@RTC18622.199998756
  | .changesToReport =>
    ["(a) If any item required to be shown on a federal tax return, including any gross income, deduction, penalty, credit, or tax for any year of any taxpayer is changed or corrected by the Commissioner of Internal Revenue or other officer of the United States or other competent authority, or where a renegotiation of a contract or subcontract with the United States results in a change in gross income or deductions, that taxpayer shall report each change or correction, or the results of the renegotiation, within six months after the date of each final federal determination of the change or correction or renegotiation, or as required by the Franchise Tax Board, and shall concede the accuracy of the determination or state wherein it is erroneous. For any individual subject to tax under Part 10 (commencing with Section 17001), changes or corrections need not be reported unless they increase the amount of tax payable under Part 10 (commencing with Section 17001) for any year.",
     "(b) Any taxpayer filing an amended return with the Commissioner of Internal Revenue shall also file within six months thereafter an amended return with the Franchise Tax Board which shall contain any information as it shall require. For any individual subject to tax under Part 10 (commencing with Section 17001), an amended return need not be filed unless the change therein would increase the amount of tax payable under Part 10 (commencing with Section 17001) for any year.",
     "(c) Notification of a change or correction by the Commissioner of Internal Revenue or other officer of the United States or other competent authority, or renegotiation of a contract or subcontract with the United States that results in a change in any item or the filing of an amended return must be sufficiently detailed to allow computation of the resulting California tax change and shall be reported in the form and manner as prescribed by the Franchise Tax Board.",
     "(d) For purposes of this part, the date of each final federal determination shall be the date on which each adjustment or resolution resulting from an Internal Revenue Service examination is assessed pursuant to Section 6203 of the Internal Revenue Code."]
  -- CA:19059@RTC19059.199998771
  | .timelyFederalChange =>
    ["(a) If a taxpayer is required by subdivision (a) of Section 18622 to report a change or correction by the Commissioner of Internal Revenue or other officer of the United States or other competent authority and does report the change or correction within six months after the final federal determination, or the Internal Revenue Service reports that change or correction within six months after the final federal determination, a notice of proposed deficiency assessment resulting from those adjustments may be mailed to the taxpayer within two years from the date when the notice is filed with the Franchise Tax Board by the taxpayer or the Internal Revenue Service, or within the periods provided in Section 19057, 19058, or 19065, whichever period expires later.",
     "(b) If a taxpayer is required by subdivision (b) of Section 18622 to file an amended return and does file the return within six months of filing an amended return with the Commissioner of Internal Revenue, a notice of proposed deficiency assessment in excess of the self-assessed tax on the amended return, and resulting from the adjustments may be mailed to the taxpayer within two years from the date when the amended return is filed with the Franchise Tax Board by the taxpayer, or within the periods provided in Section 19057, 19058, or 19065, whichever period expires later."]
  -- CA:19060@RTC19060.199998772
  | .lateFederalChange =>
    ["(a) If a taxpayer fails to report a change or correction by the Commissioner of Internal Revenue or other officer of the United States or other competent authority or fails to file an amended return as required by Section 18622, a notice of proposed deficiency assessment resulting from the adjustment may be mailed to the taxpayer at any time.",
     "(b) If, after the six-month period required in Section 18622, a taxpayer or the Internal Revenue Service reports a change or correction by the Commissioner of Internal Revenue or other officer of the United States or other competent authority or files an amended return as required by Section 18622, a notice of proposed deficiency assessment resulting from the adjustment may be mailed to the taxpayer within four years from the date the taxpayer or the Internal Revenue Service notifies the Franchise Tax Board of that change or correction or files that return."]
  -- CA:19311@RTC19311.202623632
  | .refundAfterChange =>
    ["(a) (1) If a change or correction is made or allowed by the Commissioner of Internal Revenue or other officer of the United States or other competent authority, a claim for credit or refund resulting from the adjustment may be filed by the taxpayer within two years from the date of the final federal determination (as defined in Section 18622 or 18622.5), or within the period provided in Section 19306, 19307, 19308, or 19316, whichever period expires later.",
     "(2) Within two years of the date of the final determination (as defined in Section 18622 or 18622.5) or within the period provided in Section 19306, 19307, or 19308, whichever period expires later, the Franchise Tax Board may allow a credit, make a refund, or mail to the taxpayer a notice of proposed overpayment resulting from the final federal determination.",
     "(b) The amendments made by the act adding this paragraph shall apply, without regard to taxable year, to federal determinations that become final on or after January 1, 2002.",
     "(c) For adjustments resulting in a tax imposed under paragraph (1) of subdivision (c) of Section 18622.5, paragraph (1) of subdivision (a) is modified by substituting “partnership” for “taxpayer.”"]
end TaxLaw.CodeConstructionLaw
