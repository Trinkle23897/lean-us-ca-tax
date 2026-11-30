import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.HouseholdCreditsLaw
open Lean

inductive Code where
  | adviserFailureIRS
  | adviserFailureFTB
  | listIRS
  | listFTB
  | taxpayerReport
  | adviserUS
  | adviserCA
  | drivenPreviously
  | factorySale
  | coveredParts
  | incomeWords
  | sameDocuments
  | employeeRule
  | withholdingIdentity
  | machineReturn
  | holiday7503
  | continuation93
  | accruedRights
  | priorIncomeRule
  | changeInAct
  | relatedAuthority
  | cleanProperty
  | collection6232
  | interest6233
  | fleetCredit
  | deficiencyIRS
  | lastAddress
  | secureFolder
  | efficientDwelling
  | k1Federal
  | k1State
  | chapterChange
  | extendCorpCA
  | corporateBankruptcy
  | auditReportCA
  | noticeDelivery
  | petitionCourt
  | auditLastDay
  | civilFraud
  | collectPenalty
  | benefitStatement
  | missingDonorStatement
  | payInAdjustmentYear
  | ordinaryIRS
  | ordinaryFTB
  | teacherCreditPeriod
  | return568
  | pushToPartners
  | requestAdjustment
  | ageOrDisability
  | missing8886
  | missingFTB
  | partnershipMonths
  | shareholderMonths
  | statePartnerMonths
  | stateHolderMonths
  | statements6031
  | distribute565
  | centralized
  | partnerK1
  | soleVoice
  | reportableShortUS
  | reportableShortCA
  | lacksSubstance
  | reasonableDefense
  | refillPort
  | newProgram
  | cureWatersEdge
  | wageLenderUS
  | wageLenderCA
  | successorOfPayer
  | retirementSavings
  | otherAuditRules
  | payeeIdentification
  | wageTable
  | backupPayment
  | calendarChange
  | certificateReview
  | refundRouting
  | serveState
  | boatIRS
  | boatFTB
  | coopIRS
  | coopFTB
  | tippedOccupation
  | premiumWork
  | checkCashing
  | wageCollection
  | interestInState
  | agencyContracts
  | originalIssue
  | federalTrustDetail
  | stateTrustDetail
  | federalOwnerDetail
  | stateOwnerDetail
  | lateListIRS
  | lateListFTB
  | personalProperty
  | electronicBank
  | successivePayments
  | unremittedAmount
  | missingEmployer
  | agentRemittance
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .adviserFailureIRS => "US:6707"
  | .adviserFailureFTB => "19182"
  | .listIRS => "US:6112"
  | .listFTB => "18648"
  | .taxpayerReport => "18407"
  | .adviserUS => "US:6111"
  | .adviserCA => "18628"
  | .drivenPreviously => "US:25E"
  | .factorySale => "US:30D"
  | .coveredParts => "18401"
  | .incomeWords => "18402"
  | .sameDocuments => "18403"
  | .employeeRule => "18406"
  | .withholdingIdentity => "18408"
  | .machineReturn => "18409"
  | .holiday7503 => "18410"
  | .continuation93 => "18412"
  | .accruedRights => "18413"
  | .priorIncomeRule => "18414"
  | .changeInAct => "18415"
  | .relatedAuthority => "18417"
  | .cleanProperty => "US:25D"
  | .collection6232 => "US:6232"
  | .interest6233 => "US:6233"
  | .fleetCredit => "US:45W"
  | .deficiencyIRS => "US:6211"
  | .lastAddress => "18416"
  | .secureFolder => "18416.5"
  | .efficientDwelling => "US:25C"
  | .k1Federal => "US:6037"
  | .k1State => "18601"
  | .chapterChange => "18602"
  | .extendCorpCA => "18604"
  | .corporateBankruptcy => "18606"
  | .auditReportCA => "18622.5"
  | .noticeDelivery => "US:6231"
  | .petitionCourt => "US:6234"
  | .auditLastDay => "US:6235"
  | .civilFraud => "US:6663"
  | .collectPenalty => "US:6665"
  | .benefitStatement => "18648.5"
  | .missingDonorStatement => "19182.5"
  | .payInAdjustmentYear => "US:6225"
  | .ordinaryIRS => "US:6662"
  | .ordinaryFTB => "19164"
  | .teacherCreditPeriod => "19164.1"
  | .return568 => "18633.5"
  | .pushToPartners => "US:6226"
  | .requestAdjustment => "US:6227"
  | .ageOrDisability => "US:22"
  | .missing8886 => "US:6707A"
  | .missingFTB => "19772"
  | .partnershipMonths => "US:6698"
  | .shareholderMonths => "US:6699"
  | .statePartnerMonths => "19172"
  | .stateHolderMonths => "19172.5"
  | .statements6031 => "US:6031"
  | .distribute565 => "18633"
  | .centralized => "US:6221"
  | .partnerK1 => "US:6222"
  | .soleVoice => "US:6223"
  | .reportableShortUS => "US:6662A"
  | .reportableShortCA => "19164.5"
  | .lacksSubstance => "19774"
  | .reasonableDefense => "US:6664"
  | .refillPort => "US:30C"
  | .newProgram => "18405"
  | .cureWatersEdge => "18405.1"
  | .wageLenderUS => "US:3505"
  | .wageLenderCA => "18677"
  | .successorOfPayer => "18669"
  | .retirementSavings => "US:25B"
  | .otherAuditRules => "US:6241"
  | .payeeIdentification => "18661"
  | .wageTable => "18663"
  | .backupPayment => "18664"
  | .calendarChange => "18665"
  | .certificateReview => "18667"
  | .refundRouting => "18675"
  | .serveState => "18676"
  | .boatIRS => "US:6050A"
  | .boatFTB => "18644"
  | .coopIRS => "US:6044"
  | .coopFTB => "18640"
  | .tippedOccupation => "US:224"
  | .premiumWork => "US:225"
  | .checkCashing => "18631.7"
  | .wageCollection => "18632"
  | .interestInState => "18639"
  | .agencyContracts => "18646"
  | .originalIssue => "18649"
  | .federalTrustDetail => "US:6034"
  | .stateTrustDetail => "18635"
  | .federalOwnerDetail => "US:6034A"
  | .stateOwnerDetail => "18635.5"
  | .lateListIRS => "US:6708"
  | .lateListFTB => "19173"
  | .personalProperty => "18670"
  | .electronicBank => "18670.5"
  | .successivePayments => "18671"
  | .unremittedAmount => "18672"
  | .missingEmployer => "18673"
  | .agentRemittance => "18674"

-- Full normalized bodies, checked against the independent legislative inventory.
def Code.words : Code → List String
  -- US:6707
  | .adviserFailureIRS =>
    ["If a person who is required to file a return under section 6111(a) with respect to any reportable transaction—",
     "fails to file such return on or before the date prescribed therefor, or",
     "files false or incomplete information with the Secretary with respect to such transaction,",
     "such person shall pay a penalty with respect to such return in the amount determined under subsection (b).",
     "Except as provided in paragraph (2), the penalty imposed under subsection (a) with respect to any failure shall be $50,000.",
     "The penalty imposed under subsection (a) with respect to any listed transaction shall be an amount equal to the greater of—",
     "$200,000, or",
     "50 percent of the gross income derived by such person with respect to aid, assistance, or advice which is provided with respect to the listed transaction before the date the return is filed under section 6111.",
     "Subparagraph (B) shall be applied by substituting “75 percent” for “50 percent” in the case of an intentional failure or act described in subsection (a).",
     "The provisions of section 6707A(d) (relating to authority of Commissioner to rescind penalty) shall apply to any penalty imposed under this section.",
     "For purposes of this section, the terms “reportable transaction” and “listed transaction” have the respective meanings given to such terms by section 6707A(c)."]
  -- CA:19182@RTC19182.200569147.7
  | .adviserFailureFTB =>
    ["(a) A penalty shall be imposed for failure to furnish information pursuant to Section 18628 and shall be determined in accordance with Section 6707 of the Internal Revenue Code, relating to failure to furnish information regarding reportable transactions, except as otherwise provided.",
     "(b) Article 3 (commencing with Section 19031) of this chapter (relating to deficiency assessments) does not apply in respect of the assessment or collection of any penalty imposed under this section.",
     "(c) A penalty under this section does not apply if it is shown that the additional information required under paragraph (2) of subdivision (d) of Section 18628 was not identified in a Franchise Tax Board notice issued prior to the date the transaction or shelter was entered into.",
     "(d) The provisions of subdivision (e) of Section 19173, relating to the rescission of the penalty by the Chief Counsel of the Franchise Tax Board, shall apply to any penalty imposed by this section."]
  -- US:6112
  | .listIRS =>
    ["Each material advisor (as defined in section 6111) with respect to any reportable transaction (as defined in section 6707A(c)) shall (whether or not required to file a return under section 6111 with respect to such transaction) maintain (in such manner as the Secretary may by regulations prescribe) a list—",
     "identifying each person with respect to whom such advisor acted as a material advisor with respect to such transaction, and",
     "containing such other information as the Secretary may by regulations require.",
     "Any person who is required to maintain a list under subsection (a) (or was required to maintain a list under subsection (a) as in effect before the enactment of the American Jobs Creation Act of 2004)—",
     "shall make such list available to the Secretary for inspection upon written request by the Secretary, and",
     "except as otherwise provided under regulations prescribed by the Secretary, shall retain any information which is required to be included on such list for 7 years.",
     "The Secretary may prescribe regulations which provide that, in cases in which 2 or more persons are required under subsection (a) to maintain the same list (or portion thereof), only 1 person shall be required to maintain such list (or portion)."]
  -- CA:18648@RTC18648.200569143.5
  | .listFTB =>
    ["(a) Section 6112 of the Internal Revenue Code, relating to material advisors of reportable transactions that must keep lists of advisees, applies except as otherwise provided.",
     "(b) Section 6112 of the Internal Revenue Code is modified by substituting the phrase “Secretary or the Franchise Tax Board” for the word “Secretary” each place it appears.",
     "(c) The requirement to maintain lists under this section shall apply to any material advisor, as defined in Section 6111 of the Internal Revenue Code, with respect to any reportable transaction, as defined in Section 6707A(c) of the Internal Revenue Code and regardless of whether a return is required to be filed under Section 18628 with respect to that reportable transaction and with respect to a material advisor that satisfies any of the following conditions:",
     "(1) Is organized in this state.",
     "(2) Is doing business in this state.",
     "(3) Derives income from sources in this state.",
     "(4) Provides any material aid, assistance, or advice with respect to organizing, managing, promoting, selling, implementing, insuring, or carrying out any reportable transaction with respect to a taxpayer that meets any of the following conditions:",
     "(A) Is organized in this state.",
     "(B) Does business in this state.",
     "(C) Derives income from sources in this state.",
     "(d) (1) In addition to any regulation issued under Section 6112 of the Internal Revenue Code, the list required to be maintained by this section for listed transactions, as defined in Section 6707A(c)(2) of the Internal Revenue Code, shall be maintained in the form and manner prescribed by the Franchise Tax Board.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any requirement prescribed by the Franchise Tax Board under this section.",
     "(3) For transactions entered into on or after February 28, 2000, that become listed transactions (as defined under Section 6707A(c)(2) of the Internal Revenue Code) at any time, the lists shall be provided to the Franchise Tax Board by the later of:",
     "(A) Sixty days after entering into the transaction.",
     "(B) Sixty days after the transaction becomes a listed transaction.",
     "(4) For transactions entered into on or after September 2, 2003, that are specifically identified by the Franchise Tax Board for California income or franchise tax purposes (under the authority of paragraph (4) of subdivision (a) of Section 18407) as a “listed transaction” at any time, the list shall be provided to the Franchise Tax Board by the later of:",
     "(A) Sixty days after entering into the transaction.",
     "(B) Sixty days after the transaction becomes a listed transaction."]
  -- CA:18407@RTC18407.2004183327
  | .taxpayerReport =>
    ["Section 6011 of the Internal Revenue Code, relating to general requirement of return, statement, or list, shall apply, except as otherwise provided.",
     "(a) Section 6011(a) of the Internal Revenue Code, relating to general rule, is modified as follows:",
     "(1) The phrase “any person liable for any tax imposed by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part,” shall be substituted for the phrase “when required by regulations prescribed by the Secretary any person made liable for any tax imposed by this title,” contained therein.",
     "(2) “Secretary of the Treasury under Section 6011 of the Internal Revenue Code for federal income tax purposes or by the Franchise Tax Board” shall be substituted for “Secretary.”",
     "(3) To additionally provide that “reportable transaction” includes any transaction of a type that the Secretary of the Treasury under Section 6011 of the Internal Revenue Code for federal income tax purposes or the Franchise Tax Board under this section for California income or franchise tax purposes determines as having a potential for tax avoidance or evasion including deductions, basis, credits, entity classification, dividend elimination, or omission of income, and shall be reported on the return or the statement required to be made.",
     "(4) To additionally provide that “listed transaction” includes any transaction that is the same as, or substantially similar to, a transaction specifically identified by the Secretary of the Treasury under Section 6011 of the Internal Revenue Code for federal income tax purposes or by the Franchise Tax Board under this section for California income or franchise tax purposes, as a tax avoidance transaction including deductions, basis, credits, entity classification, dividend elimination, or omission of income and shall be reported on the return or statement required to be made.",
     "(A) The Franchise Tax Board shall identify and publish “listed transactions” (whether identified by the Secretary of the Treasury under Section 6011 of the Internal Revenue Code for federal income tax purposes or by the Franchise Tax Board) through the use of Franchise Tax Board Notices or other published positions. In addition, the “listed transactions” identified and published pursuant to the preceding sentence shall be published on the Web site of the Franchise Tax Board.",
     "(B) The Franchise Tax Board shall conduct a public outreach program to make taxpayers aware of the new and increased penalties associated with the use of tax avoidance transactions including deductions, basis, credits, entity classification, dividend elimination, or omission of income.",
     "(5) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to paragraph (4).",
     "(b) Section 6011(b) of the Internal Revenue Code, relating to identification of taxpayer, does not apply and, in lieu thereof, Section 18408 shall apply.",
     "(c) Section 6011(c) of the Internal Revenue Code, relating to returns, etc., of DISCs and former DISCs and FSCs and former FSCs, does not apply.",
     "(d) Section 6011(d) of the Internal Revenue Code, relating to authority to require information concerning Section 912 allowances, does not apply.",
     "(e) Section 6011(e) of the Internal Revenue Code, relating to regulations requiring returns on magnetic media, etc., shall take into account Section 18408 and shall also include the modifications made to Section 6011(e) of the Internal Revenue Code by Section 18408.",
     "(f) Section 6011(f)(2) of the Internal Revenue Code, relating to incentives, does not apply."]
  -- US:6111
  | .adviserUS =>
    ["Each material advisor with respect to any reportable transaction shall make a return (in such form as the Secretary may prescribe) setting forth—",
     "information identifying and describing the transaction,",
     "information describing any potential tax benefits expected to result from the transaction, and",
     "such other information as the Secretary may prescribe.",
     "Such return shall be filed not later than the date specified by the Secretary.",
     "For purposes of this section:",
     "The term “material advisor” means any person—",
     "who provides any material aid, assistance, or advice with respect to organizing, managing, promoting, selling, implementing, insuring, or carrying out any reportable transaction, and",
     "who directly or indirectly derives gross income in excess of the threshold amount (or such other amount as may be prescribed by the Secretary) for such aid, assistance, or advice.",
     "For purposes of subparagraph (A), the threshold amount is—",
     "$50,000 in the case of a reportable transaction substantially all of the tax benefits from which are provided to natural persons, and",
     "$250,000 in any other case.",
     "The term “reportable transaction” has the meaning given to such term by section 6707A(c).",
     "The Secretary may prescribe regulations which provide—",
     "that only 1 person shall be required to meet the requirements of subsection (a) in cases in which 2 or more persons would otherwise be required to meet such requirements,",
     "exemptions from the requirements of this section, and",
     "such rules as may be necessary or appropriate to carry out the purposes of this section."]
  -- CA:18628@RTC18628.200569142.5
  | .adviserCA =>
    ["(a) Section 6111 of the Internal Revenue Code, relating to disclosure of reportable transactions, applies, except as otherwise provided.",
     "(b) (1) Except as provided in subdivision (e), a material advisor is required to send a duplicate of the federal return, if applicable, or the same information required to be provided on the federal reportable transactions return for California reportable transactions to the Franchise Tax Board not later than the date specified by the Franchise Tax Board or the Secretary of the Treasury.",
     "(2) (A) The information provided to the Franchise Tax Board pursuant to paragraph (1) shall also include any other information required by a Franchise Tax Board Notice.",
     "(B) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any additional information requested under this section.",
     "(c) Section 6111 of the Internal Revenue Code is modified by substituting the phrase “Secretary or the Franchise Tax Board” for the word “Secretary” in each place it appears.",
     "(d) The reportable transactions return requirements of this section shall apply to any material advisor with respect to any reportable transaction, as defined in Section 6707A(c) of the Internal Revenue Code with respect to a material advisor that satisfies any of the following conditions:",
     "(1) Is organized in this state.",
     "(2) Is doing business in this state.",
     "(3) Derives income from sources in this state.",
     "(4) Provides any material aid, assistance, or advice with respect to organizing, managing, promoting, selling, implementing, insuring, or carrying out any reportable transaction with respect to a taxpayer that meets any of the following requirements:",
     "(A) Is organized in this state.",
     "(B) Does business in this state.",
     "(C) Derives income from sources in this state.",
     "(e) In addition to the requirements set forth in subdivision (a), for any transactions entered into on or after February 28, 2000, that become listed transactions (as defined under Section 6707A(c)(2) of the Internal Revenue Code) at any time, a return for those transactions shall be required to be filed with the Franchise Tax Board by the later of:",
     "(1) Sixty days after entering into the transaction.",
     "(2) Sixty days after the transaction becomes a listed transaction.",
     "(3) Sixty days after the effective date of the act amending this section.",
     "(f) In addition to the requirements set forth in subdivisions (a) and (e), for any transactions entered into on or after September 2, 2003, that are specifically identified by the Franchise Tax Board for California income or franchise tax purposes (under the authority of paragraph (4) of subdivision (a) of Section 18407) as a “listed transaction” at any time, a return for those transactions shall be required to be filed with the Franchise Tax Board by the later of:",
     "(1) Sixty days after entering into the transaction.",
     "(2) Sixty days after the transaction becomes a listed transaction.",
     "(3) Sixty days after the effective date of the act amending this section."]
  -- US:25E
  | .drivenPreviously =>
    ["In the case of a qualified buyer who during a taxable year places in service a previously-owned clean vehicle, there shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to the lesser of—",
     "$4,000, or",
     "the amount equal to 30 percent of the sale price with respect to such vehicle.",
     "No credit shall be allowed under subsection (a) for any taxable year if—",
     "the lesser of—",
     "the modified adjusted gross income of the taxpayer for such taxable year, or",
     "the modified adjusted gross income of the taxpayer for the preceding taxable year, exceeds",
     "the threshold amount.",
     "For purposes of paragraph (1)(B), the threshold amount shall be—",
     "in the case of a joint return or a surviving spouse (as defined in section 2(a)), $150,000,",
     "in the case of a head of household (as defined in section 2(b)), $112,500, and",
     "in the case of a taxpayer not described in subparagraph (A) or (B), $75,000.",
     "For purposes of this subsection, the term “modified adjusted gross income” means adjusted gross income increased by any amount excluded from gross income under section 911, 931, or 933.",
     "For purposes of this section—",
     "The term “previously-owned clean vehicle” means, with respect to a taxpayer, a motor vehicle—",
     "the model year of which is at least 2 years earlier than the calendar year in which the taxpayer acquires such vehicle,",
     "the original use of which commences with a person other than the taxpayer,",
     "which is acquired by the taxpayer in a qualified sale, and",
     "which—",
     "meets the requirements of subparagraphs (C), (D), (E), (F), and (H) (except for clause (iv) thereof) of section 30D(d)(1), or",
     "is a motor vehicle which—",
     "satisfies the requirements under subparagraphs (A) and (B) of section 30B(b)(3), and",
     "has a gross vehicle weight rating of less than 14,000 pounds.",
     "The term “qualified sale” means a sale of a motor vehicle—",
     "by a dealer (as defined in section 30D(g)(8)),",
     "for a sale price which does not exceed $25,000, and",
     "which is the first transfer since the date of the enactment of this section to a qualified buyer other than the person with whom the original use of such vehicle commenced.",
     "The term “qualified buyer” means, with respect to a sale of a motor vehicle, a taxpayer—",
     "who is an individual,",
     "who purchases such vehicle for use and not for resale,",
     "with respect to whom no deduction is allowable with respect to another taxpayer under section 151, and",
     "who has not been allowed a credit under this section for any sale during the 3-year period ending on the date of the sale of such vehicle.",
     "The terms “motor vehicle” and “capacity” have the meaning given such terms in paragraphs (2) and (4) of section 30D(d), respectively.",
     "No credit shall be allowed under subsection (a) with respect to any vehicle unless the taxpayer includes the vehicle identification number of such vehicle on the return of tax for the taxable year.",
     "For purposes of this section, rules similar to the rules of section 30D(f) (without regard to paragraph (10) or (11) thereof) shall apply for purposes of this section.",
     "Rules similar to the rules of section 30D(g) shall apply.",
     "No credit shall be allowed under this section with respect to any vehicle acquired after September 30, 2025 ."]
  -- US:30D
  | .factorySale =>
    ["There shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to the sum of the credit amounts determined under subsection (b) with respect to each new clean vehicle placed in service by the taxpayer during the taxable year.",
     "The amount determined under this subsection with respect to any new clean vehicle is the sum of the amounts determined under paragraphs (2) and (3) with respect to such vehicle.",
     "In the case of a vehicle with respect to which the requirement described in subsection (e)(1)(A) is satisfied, the amount determined under this paragraph is $3,750.",
     "In the case of a vehicle with respect to which the requirement described in subsection (e)(2)(A) is satisfied, the amount determined under this paragraph is $3,750.",
     "So much of the credit which would be allowed under subsection (a) for any taxable year (determined without regard to this subsection) that is attributable to property of a character subject to an allowance for depreciation shall be treated as a credit listed in section 38(b) for such taxable year (and not allowed under subsection (a)).",
     "For purposes of this title, the credit allowed under subsection (a) for any taxable year (determined after application of paragraph (1)) shall be treated as a credit allowable under subpart A for such taxable year.",
     "For purposes of this section—",
     "The term “new clean vehicle” means a motor vehicle—",
     "the original use of which commences with the taxpayer,",
     "which is acquired for use or lease by the taxpayer and not for resale,",
     "which is made by a qualified manufacturer,",
     "which is treated as a motor vehicle for purposes of title II of the Clean Air Act,",
     "which has a gross vehicle weight rating of less than 14,000 pounds,",
     "which is propelled to a significant extent by an electric motor which draws electricity from a battery which—",
     "has a capacity of not less than 7 kilowatt hours, and",
     "is capable of being recharged from an external source of electricity,",
     "the final assembly of which occurs within North America, and",
     "for which the person who sells any vehicle to the taxpayer furnishes a report to the taxpayer and to the Secretary, at such time and in such manner as the Secretary shall provide, containing—",
     "the name and taxpayer identification number of the taxpayer,",
     "the vehicle identification number of the vehicle, unless, in accordance with any applicable rules promulgated by the Secretary of Transportation, the vehicle is not assigned such a number,",
     "the battery capacity of the vehicle,",
     "verification that original use of the vehicle commences with the taxpayer,",
     "the maximum credit under this section allowable to the taxpayer with respect to the vehicle, and",
     "in the case of a taxpayer who makes an election under subsection (g)(1), any amount described in subsection (g)(2)(C) which has been provided to such taxpayer.",
     "The term “motor vehicle” means any vehicle which is manufactured primarily for use on public streets, roads, and highways (not including a vehicle operated exclusively on a rail or rails) and which has at least 4 wheels.",
     "The term “qualified manufacturer” means any manufacturer (within the meaning of the regulations prescribed by the Administrator of the Environmental Protection Agency for purposes of the administration of title II of the Clean Air Act ( 42 U.S.C. 7521 et seq.)) which enters into a written agreement with the Secretary under which such manufacturer agrees to make periodic written reports to the Secretary (at such times and in such manner as the Secretary may provide) providing vehicle identification numbers and such other information related to each vehicle manufactured by such manufacturer as the Secretary may require.",
     "The term “capacity” means, with respect to any battery, the quantity of electricity which the battery is capable of storing, expressed in kilowatt hours, as measured from a 100 percent state of charge to a 0 percent state of charge.",
     "For purposes of paragraph (1)(G), the term “final assembly” means the process by which a manufacturer produces a new clean vehicle at, or through the use of, a plant, factory, or other place from which the vehicle is delivered to a dealer or importer with all component parts necessary for the mechanical operation of the vehicle included with the vehicle, whether or not the component parts are permanently installed in or on the vehicle.",
     "For purposes of this section, the term “new clean vehicle” shall include any new qualified fuel cell motor vehicle (as defined in section 30B(b)(3)) which meets the requirements under subparagraphs (G) and (H) of paragraph (1).",
     "For purposes of this section, the term “new clean vehicle” shall not include—",
     "any vehicle placed in service after December 31, 2024 , with respect to which any of the applicable critical minerals contained in the battery of such vehicle (as described in subsection (e)(1)(A)) were extracted, processed, or recycled by a foreign entity of concern (as defined in section 40207(a)(5) of the Infrastructure Investment and Jobs Act ( 42 U.S.C. 18741(a)(5) )), or",
     "any vehicle placed in service after December 31, 2023 , with respect to which any of the components contained in the battery of such vehicle (as described in subsection (e)(2)(A)) were manufactured or assembled by a foreign entity of concern (as so defined).",
     "The requirement described in this subparagraph with respect to a vehicle is that, with respect to the battery from which the electric motor of such vehicle draws electricity, the percentage of the value of the applicable critical minerals (as defined in section 45X(c)(6)) contained in such battery that were—",
     "extracted or processed—",
     "in the United States, or",
     "in any country with which the United States has a free trade agreement in effect, or",
     "recycled in North America,",
     "is equal to or greater than the applicable percentage (as certified by the qualified manufacturer, in such form or manner as prescribed by the Secretary).",
     "For purposes of subparagraph (A), the applicable percentage shall be—",
     "in the case of a vehicle placed in service after the date on which the proposed guidance described in paragraph (3)(B) is issued by the Secretary and before January 1, 2024 , 40 percent,",
     "in the case of a vehicle placed in service during calendar year 2024, 50 percent,",
     "in the case of a vehicle placed in service during calendar year 2025, 60 percent, and",
     "in the case of a vehicle placed in service during calendar year 2026, 70 percent.",
     "The requirement described in this subparagraph with respect to a vehicle is that, with respect to the battery from which the electric motor of such vehicle draws electricity, the percentage of the value of the components contained in such battery that were manufactured or assembled in North America is equal to or greater than the applicable percentage (as certified by the qualified manufacturer, in such form or manner as prescribed by the Secretary).",
     "For purposes of subparagraph (A), the applicable percentage shall be—",
     "in the case of a vehicle placed in service after the date on which the proposed guidance described in paragraph (3)(B) is issued by the Secretary and before January 1, 2024 , 50 percent,",
     "in the case of a vehicle placed in service during calendar year 2024 or 2025, 60 percent, and",
     "in the case of a vehicle placed in service during calendar year 2026, 70 percent.",
     "The Secretary shall issue such regulations or other guidance as the Secretary determines necessary to carry out the purposes of this subsection, including regulations or other guidance which provides for requirements for recordkeeping or information reporting for purposes of administering the requirements of this subsection.",
     "Not later than December 31, 2022 , the Secretary shall issue proposed guidance with respect to the requirements under this subsection.",
     "For purposes of this subtitle, the basis of any property for which a credit is allowable under subsection (a) shall be reduced by the amount of such credit so allowed (determined without regard to subsection (c)).",
     "The amount of any deduction or other credit allowable under this chapter for a vehicle for which a credit is allowable under subsection (a) shall be reduced by the amount of credit allowed under such subsection for such vehicle (determined without regard to subsection (c)).",
     "",
     "No credit shall be allowable under subsection (a) with respect to any property referred to in section 50(b)(1).",
     "The Secretary shall, by regulations, provide for recapturing the benefit of any credit allowable under subsection (a) with respect to any property which ceases to be property eligible for such credit.",
     "No credit shall be allowed under subsection (a) for any vehicle if the taxpayer elects to not have this section apply to such vehicle.",
     "A vehicle shall not be considered eligible for a credit under this section unless such vehicle is in compliance with—",
     "the applicable provisions of the Clean Air Act for the applicable make and model year of the vehicle (or applicable air quality provisions of State law in the case of a State which has adopted such provision under a waiver under section 209(b) of the Clean Air Act), and",
     "the motor vehicle safety provisions of sections 30101 through 30169 of title 49, United States Code.",
     "In the case of any vehicle, the credit described in subsection (a) shall only be allowed once with respect to such vehicle, as determined based upon the vehicle identification number of such vehicle, including any vehicle with respect to which the taxpayer elects the application of subsection (g).",
     "No credit shall be allowed under this section with respect to any vehicle unless the taxpayer includes the vehicle identification number of such vehicle on the return of tax for the taxable year.",
     "No credit shall be allowed under subsection (a) for any taxable year if—",
     "the lesser of—",
     "the modified adjusted gross income of the taxpayer for such taxable year, or",
     "the modified adjusted gross income of the taxpayer for the preceding taxable year, exceeds",
     "the threshold amount.",
     "For purposes of subparagraph (A)(ii), the threshold amount shall be—",
     "in the case of a joint return or a surviving spouse (as defined in section 2(a)), $300,000,",
     "in the case of a head of household (as defined in section 2(b)), $225,000, and",
     "in the case of a taxpayer not described in clause (i) or (ii), $150,000.",
     "For purposes of this paragraph, the term “modified adjusted gross income” means adjusted gross income increased by any amount excluded from gross income under section 911, 931, or 933.",
     "No credit shall be allowed under subsection (a) for a vehicle with a manufacturer’s suggested retail price in excess of the applicable limitation.",
     "For purposes of subparagraph (A), the applicable limitation for each vehicle classification is as follows:",
     "In the case of a van, $80,000.",
     "In the case of a sport utility vehicle, $80,000.",
     "In the case of a pickup truck, $80,000.",
     "In the case of any other vehicle, $55,000.",
     "For purposes of this paragraph, the Secretary shall prescribe such regulations or other guidance as the Secretary determines necessary for determining vehicle classifications using criteria similar to that employed by the Environmental Protection Agency and the Department of the Energy to determine size and class of vehicles.",
     "Subject to such regulations or other guidance as the Secretary determines necessary, if the taxpayer who acquires a new clean vehicle elects the application of this subsection with respect to such vehicle, the credit which would (but for this subsection) be allowed to such taxpayer with respect to such vehicle shall be allowed to the eligible entity specified in such election (and not to such taxpayer).",
     "For purposes of this subsection, the term “eligible entity” means, with respect to the vehicle for which the credit is allowed under subsection (a), the dealer which sold such vehicle to the taxpayer and has—",
     "subject to paragraph (4), registered with the Secretary for purposes of this paragraph, at such time, and in such form and manner, as the Secretary may prescribe,",
     "prior to the election described in paragraph (1) and not later than at the time of such sale, disclosed to the taxpayer purchasing such vehicle—",
     "the manufacturer’s suggested retail price,",
     "the value of the credit allowed and any other incentive available for the purchase of such vehicle, and",
     "the amount provided by the dealer to such taxpayer as a condition of the election described in paragraph (1),",
     "not later than at the time of such sale, made payment to such taxpayer (whether in cash or in the form of a partial payment or down payment for the purchase of such vehicle) in an amount equal to the credit otherwise allowable to such taxpayer, and",
     "with respect to any incentive otherwise available for the purchase of a vehicle for which a credit is allowed under this section, including any incentive in the form of a rebate or discount provided by the dealer or manufacturer, ensured that—",
     "the availability or use of such incentive shall not limit the ability of a taxpayer to make an election described in paragraph (1), and",
     "such election shall not limit the value or use of such incentive.",
     "An election described in paragraph (1) shall be made by the taxpayer not later than the date on which the vehicle for which the credit is allowed under subsection (a) is purchased.",
     "Upon determination by the Secretary that a dealer has failed to comply with the requirements described in paragraph (2), the Secretary may revoke the registration (as described in subparagraph (A) of such paragraph) of such dealer.",
     "With respect to any payment described in paragraph (2)(C), such payment—",
     "shall not be includible in the gross income of the taxpayer, and",
     "with respect to the dealer, shall not be deductible under this title.",
     "In the case of any election under paragraph (1) with respect to any vehicle—",
     "the requirements of paragraphs (1) and (2) of subsection (f) shall apply to the taxpayer who acquired the vehicle in the same manner as if the credit determined under this section with respect to such vehicle were allowed to such taxpayer,",
     "paragraph (6) of such subsection shall not apply, and",
     "the requirement of paragraph (9) of such subsection (f) shall be treated as satisfied if the eligible entity provides the vehicle identification number of such vehicle to the Secretary in such manner as the Secretary may provide.",
     "The Secretary shall establish a program to make advance payments to any eligible entity in an amount equal to the cumulative amount of the credits allowed under subsection (a) with respect to any vehicles sold by such entity for which an election described in paragraph (1) has been made.",
     "Rules similar to the rules of section 6417(d)(6) shall apply for purposes of this paragraph.",
     "For purposes of section 1324 of title 31 , United States Code, the payments under subparagraph (A) shall be treated in the same manner as a refund due from a credit provision referred to in subsection (b)(2) of such section.",
     "For purposes of this subsection, the term “dealer” means a person licensed by a State, the District of Columbia, the Commonwealth of Puerto Rico, any other territory or possession of the United States, an Indian tribal government, or any Alaska Native Corporation (as defined in section 3 of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1602(m) ) 1 1 So in original. Another closing parenthesis probably should appear. to engage in the sale of vehicles.",
     "For purposes of this subsection, the term “Indian tribal government” means the recognized governing body of any Indian or Alaska Native tribe, band, nation, pueblo, village, community, component band, or component reservation, individually identified (including parenthetically) in the list published most recently as of the date of enactment of this subsection pursuant to section 104 of the Federally Recognized Indian Tribe List Act of 1994 ( 25 U.S.C. 5131 ).",
     "In the case of any taxpayer who has made an election described in paragraph (1) with respect to a new clean vehicle and received a payment described in paragraph (2)(C) from an eligible entity, if the credit under subsection (a) would otherwise (but for this subsection) not be allowable to such taxpayer pursuant to the application of subsection (f)(10), the tax imposed on such taxpayer under this chapter for the taxable year in which such vehicle was placed in service shall be increased by the amount of the payment received by such taxpayer.",
     "No credit shall be allowed under this section with respect to any vehicle acquired after September 30, 2025 ."]
  -- CA:18401@RTC18401.19933126
  | .coveredParts =>
    ["Each provision of this part shall apply to Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001), unless otherwise provided."]
  -- CA:18402@RTC18402.19976057
  | .incomeWords =>
    ["(a) Except where the context otherwise requires, the general provisions and definitions provided in Chapter 1 (commencing with Section 17001) of Part 10 and in Chapter 1 (commencing with Section 23001) of Part 11 shall apply to this part.",
     "(b) For purposes of this part, “person” includes an individual, fiduciary, partnership, limited liability company, corporation, or organization exempt from taxation under Section 23701.",
     "(c) (1) Whenever provisions of this part are applied in connection with Part 10 (commencing with Section 17001), the terms “taxpayer,” “corporation” and “taxable year” have the same meaning as defined in Chapter 1 (commencing with Section 17001) of Part 10.",
     "(2) Whenever provisions of this part are applied in connection with Part 11 (commencing with Section 23001), the terms “taxpayer,” “corporation,” “income year,” and “taxable year” have the same meaning as defined in Article 2 (commencing with Section 23030) of Chapter 1 of Part 11."]
  -- CA:18403@RTC18403.19933126
  | .sameDocuments =>
    ["For purposes of this part, any return, declaration, report, statement, or other document required to be made or filed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) shall be deemed to have been required to be made or filed under this part."]
  -- CA:18406@RTC18406.2020384
  | .employeeRule =>
    ["For the purposes of this part, except as otherwise provided, the determination of whether an individual is an employee shall be governed by Article 1.5 (commencing with Section 2775) of Chapter 2 of Division 3 of the Labor Code."]
  -- CA:18408@RTC18408.200086311
  | .withholdingIdentity =>
    ["The Franchise Tax Board is authorized to require that information with respect to persons subject to the taxes imposed by Article 5 (commencing with Section 18661) of Chapter 2 (relating to tax withheld at source) as is necessary or helpful in securing proper identification of those persons."]
  -- CA:18409@RTC18409.202523163
  | .machineReturn =>
    ["(a) The Franchise Tax Board shall prescribe regulations providing standards for determining which returns shall be filed on magnetic media or in other machine-readable form. The Franchise Tax Board may not require returns of any tax imposed by Part 10 (commencing with Section 17001) on estates and trusts to be other than on paper forms supplied by the Franchise Tax Board. In prescribing those regulations, the Franchise Tax Board shall take into account, among other relevant factors, the ability of the taxpayer to comply at a reasonable cost with that filing requirement.",
     "(b) (1) Subdivision (a) is applicable only to taxpayers required to file returns on magnetic media or in other machine-readable form pursuant to Section 6011(e) of the Internal Revenue Code, relating to regulations requiring returns on magnetic media, and the regulations adopted thereto.",
     "(2) In addition, the regulations under subdivision (a) shall not require that returns filed on magnetic media or in other machine-readable form contain more information than is required to be included in similar returns filed with the Internal Revenue Service under Section 6011(e) of the Internal Revenue Code and the regulations adopted thereto.",
     "(c) In lieu of the magnetic media or other machine-readable form returns required by this section, a copy of the similar magnetic media or other machine-readable form returns filed with the Internal Revenue Service pursuant to Section 6011(e) of the Internal Revenue Code, and the regulations adopted thereto, may be filed with the Franchise Tax Board."]
  -- CA:18410@RTC18410.20123131
  | .holiday7503 =>
    ["For purposes of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), and this part, a legal holiday includes a federal legal holiday recognized by the Internal Revenue Service under Section 7503 of the Internal Revenue Code."]
  -- CA:18412@RTC18412.19933126
  | .continuation93 =>
    ["The provisions of this part insofar as they are substantially the same as statutory provisions relating to the same subject matter in Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), as those provisions, including applicable regulations, existed on December 31, 1993, shall be construed as restatements and continuations thereof, and not as new enactments."]
  -- CA:18413@RTC18413.19933126
  | .accruedRights =>
    ["The repeal of any provision in Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) made by the act adding this section shall not affect any act done or any right accruing or accrued, or any suit, appeal, or other proceeding having commenced under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), before that repeal; but all rights and liabilities under that law shall continue, and may be enforced in the same manner, as if that repeal had not been made."]
  -- CA:18414@RTC18414.19933126
  | .priorIncomeRule =>
    ["Any provision of this part that refers to the application of any portion of this part to a prior period (or which depends upon the application to a prior period of any portion of this part) shall, when appropriate and consistent with the purpose of that provision, be deemed to refer to (or depend upon the application of) the corresponding provision of Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) as was applicable to the prior period."]
  -- CA:18415@RTC18415.20008624
  | .changeInAct =>
    ["Unless otherwise specifically provided therein, the provisions of any act:",
     "(a) That affect the imposition or computation of taxes, additions to tax other than Sections 19136 or 19142, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
     "(b) That change the provisions of Sections 19023 to 19027, inclusive, (relating to payment of estimated tax) or Section 19136 or Sections 19142 to 19151, inclusive, (relating to underpayment of estimated tax) shall be applied to taxable years beginning on or after January 1 of the year immediately after the year in which the act takes effect.",
     "(c) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
  -- CA:18417@RTC18417.20015437
  | .relatedAuthority =>
    ["Provisions in other codes or general law statutes that are related to this part include all of the following:",
     "(a) Chapter 20.6 (commencing with Section 9891) of Division 3 of the Business and Professions Code, relating to tax preparers.",
     "(b) Sections 1502, 2204 to 2206, inclusive, 6210, 6810, 8210, and 8810 of the Corporations Code, relating to the corporation officer statement penalty.",
     "(c) Section 2104 of the Corporations Code, which prevents the application of any provision of this part against any foreign lending institution whose activities in this state are limited to those described in subdivision (d) of Section 191 of the Corporations Code.",
     "(d) Sections 15700 to 15702.1, inclusive, of the Government Code, relating to the Franchise Tax Board.",
     "(e) Part 10 (commencing with Section 17001) of this division, relating to the Personal Income Tax Law.",
     "(f) Part 10.5 (commencing with Section 20501) of this division, relating to the Senior Citizens Property Tax Assistance and Postponement Law.",
     "(g) Part 10.7 (commencing with Section 21001) of this division, relating to the Taxpayers’ Bill of Rights.",
     "(h) Part 11 (commencing with Section 23001) of this division, relating to the Corporation Tax Law."]
  -- US:25D
  | .cleanProperty =>
    ["In the case of an individual, there shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to the sum of the applicable percentages of—",
     "the qualified solar electric property expenditures,",
     "the qualified solar water heating property expenditures,",
     "the qualified fuel cell property expenditures,",
     "the qualified small wind energy property expenditures,",
     "the qualified geothermal heat pump property expenditures, and",
     "the qualified battery storage technology expenditures,",
     "made by the taxpayer during such year.",
     "In the case of any qualified fuel cell property expenditure, the credit allowed under subsection (a) (determined without regard to subsection (c)) for any taxable year shall not exceed $500 with respect to each half kilowatt of capacity of the qualified fuel cell property (as defined in section 48(c)(1)) to which such expenditure relates.",
     "No credit shall be allowed under this section for an item of property described in subsection (d)(1) unless such property is certified for performance by the non-profit Solar Rating Certification Corporation or a comparable entity endorsed by the government of the State in which such property is installed.",
     "If the credit allowable under subsection (a) exceeds the limitation imposed by section 26(a) for such taxable year reduced by the sum of the credits allowable under this subpart (other than this section), such excess shall be carried to the succeeding taxable year and added to the credit allowable under subsection (a) for such succeeding taxable year.",
     "For purposes of this section—",
     "The term “qualified solar water heating property expenditure” means an expenditure for property to heat water for use in a dwelling unit located in the United States and used as a residence by the taxpayer if at least half of the energy used by such property for such purpose is derived from the sun.",
     "The term “qualified solar electric property expenditure” means an expenditure for property which uses solar energy to generate electricity for use in a dwelling unit located in the United States and used as a residence by the taxpayer.",
     "The term “qualified fuel cell property expenditure” means an expenditure for qualified fuel cell property (as defined in section 48(c)(1), without regard to subparagraph (D) thereof) installed on or in connection with a dwelling unit located in the United States and used as a principal residence (within the meaning of section 121) by the taxpayer.",
     "The term “qualified small wind energy property expenditure” means an expenditure for property which uses a wind turbine to generate electricity for use in connection with a dwelling unit located in the United States and used as a residence by the taxpayer.",
     "The term “qualified geothermal heat pump property expenditure” means an expenditure for qualified geothermal heat pump property installed on or in connection with a dwelling unit located in the United States and used as a residence by the taxpayer.",
     "The term “qualified geothermal heat pump property” means any equipment which—",
     "uses the ground or ground water as a thermal energy source to heat the dwelling unit referred to in subparagraph (A) or as a thermal energy sink to cool such dwelling unit, and",
     "meets the requirements of the Energy Star program which are in effect at the time that the expenditure for such equipment is made.",
     "The term “qualified battery storage technology expenditure” means an expenditure for battery storage technology which—",
     "is installed in connection with a dwelling unit located in the United States and used as a residence by the taxpayer, and",
     "has a capacity of not less than 3 kilowatt hours.",
     "For purposes of this section—",
     "Expenditures for labor costs properly allocable to the onsite preparation, assembly, or original installation of the property described in subsection (d) and for piping or wiring to interconnect such property to the dwelling unit shall be taken into account for purposes of this section.",
     "No expenditure relating to a solar panel or other property installed as a roof (or portion thereof) shall fail to be treated as property described in paragraph (1) or (2) of subsection (d) solely because it constitutes a structural component of the structure on which it is installed.",
     "Expenditures which are properly allocable to a swimming pool, hot tub, or any other energy storage medium which has a function other than the function of such storage shall not be taken into account for purposes of this section.",
     "In the case of any dwelling unit with respect to which qualified fuel cell property expenditures are made and which is jointly occupied and used during any calendar year as a residence by two or more individuals, the following rules shall apply:",
     "The maximum amount of such expenditures which may be taken into account under subsection (a) by all such individuals with respect to such dwelling unit during such calendar year shall be $1,667 in the case of each half kilowatt of capacity of qualified fuel cell property (as defined in section 48(c)(1)) with respect to which such expenditures relate.",
     "The expenditures allocated to any individual for the taxable year in which such calendar year ends shall be an amount equal to the lesser of—",
     "the amount of expenditures made by such individual with respect to such dwelling during such calendar year, or",
     "the maximum amount of such expenditures set forth in subparagraph (A) multiplied by a fraction—",
     "the numerator of which is the amount of such expenditures with respect to such dwelling made by such individual during such calendar year, and",
     "the denominator of which is the total expenditures made by all such individuals with respect to such dwelling during such calendar year.",
     "In the case of an individual who is a tenant-stockholder (as defined in section 216) in a cooperative housing corporation (as defined in such section), such individual shall be treated as having made his tenant-stockholder’s proportionate share (as defined in section 216(b)(3)) of any expenditures of such corporation.",
     "In the case of an individual who is a member of a condominium management association with respect to a condominium which the individual owns, such individual shall be treated as having made the individual’s proportionate share of any expenditures of such association.",
     "For purposes of this paragraph, the term “condominium management association” means an organization which meets the requirements of paragraph (1) of section 528(c) (other than subparagraph (E) thereof) with respect to a condominium project substantially all of the units of which are used as residences.",
     "If less than 80 percent of the use of an item is for nonbusiness purposes, only that portion of the expenditures for such item which is properly allocable to use for nonbusiness purposes shall be taken into account.",
     "Except as provided in subparagraph (B), an expenditure with respect to an item shall be treated as made when the original installation of the item is completed.",
     "In the case of an expenditure in connection with the construction or reconstruction of a structure, such expenditure shall be treated as made when the original use of the constructed or reconstructed structure by the taxpayer begins.",
     "For purposes of this subtitle, if a credit is allowed under this section for any expenditure with respect to any property, the increase in the basis of such property which would (but for this subsection) result from such expenditure shall be reduced by the amount of the credit so allowed.",
     "For purposes of subsection (a), the applicable percentage shall be—",
     "in the case of property placed in service after December 31, 2016 , and before January 1, 2020 , 30 percent,",
     "in the case of property placed in service after December 31, 2019 , and before January 1, 2022 , 26 percent, and",
     "in the case of property placed in service after December 31, 2021 , 30 percent.",
     "The credit allowed under this section shall not apply with respect to any expenditures made after December 31, 2025 ."]
  -- US:6232
  | .collection6232 =>
    ["Any imputed underpayment shall be assessed and collected in the same manner as if it were a tax imposed for the adjustment year by subtitle A, except that—",
     "subchapter B of chapter 63 shall not apply, and",
     "in the case of an administrative adjustment request to which section 6227(b)(1) applies, the underpayment shall be paid and may be assessed when the request is filed.",
     "Except as otherwise provided in this subtitle (other than subchapter B of this chapter), no assessment of an imputed underpayment may be made (and no levy or proceeding in any court for the collection of any amount resulting from such adjustment may be made, begun or prosecuted) before—",
     "the close of the 90th day after the day on which a notice of a final partnership adjustment was mailed, and",
     "if a petition is filed under section 6234 with respect to such notice, the decision of the court has become final.",
     "The preceding sentence shall not apply in the case of a specified similar amount (as defined in subsection (f)(2)).",
     "Notwithstanding section 7421(a), any action which violates subsection (b) may be enjoined in the proper court, including the Tax Court. The Tax Court shall have no jurisdiction to enjoin any action under this subsection unless a timely petition has been filed under section 6234 and then only in respect of the adjustments that are the subject of such petition.",
     "If the partnership is notified that, on account of a mathematical or clerical error appearing on the partnership return, an adjustment to an item is required, rules similar to the rules of paragraphs (1) and (2) of section 6213(b) shall apply to such adjustment.",
     "If a partnership is a partner in another partnership, any adjustment on account of such partnership’s failure to comply with the requirements of section 6222(a) with respect to its interest in such other partnership shall be treated as an adjustment referred to in subparagraph (A), except that paragraph (2) of section 6213(b) shall not apply to such adjustment.",
     "The partnership may at any time (whether or not any notice of partnership adjustment has been issued), by a signed notice in writing filed with the Secretary, waive the restrictions provided in subsection (b) on the making of any partnership adjustment.",
     "If no proceeding under section 6234 is begun with respect to any notice of a final partnership adjustment during the 90-day period described in subsection (b), the amount for which the partnership is liable under section 6225 shall not exceed the amount determined in accordance with such notice.",
     "If any amount of any imputed underpayment to which section 6225 applies or any specified similar amount (or any interest or penalties with respect to any such amount) has not been paid by the date which is 10 days after the date on which the Secretary provides notice and demand for such payment—",
     "section 6621(a)(2)(B) shall be applied by substituting “5 percentage points” for “3 percentage points” with respect to such amount, and",
     "the Secretary may assess upon each partner of the partnership (determined as of the close of the adjustment year or, if the partnership has ceased to exist as of such time, the former partners of the partnership as determined for purposes of section 6241(7)) a tax equal to such partner’s proportionate share of such amount (including any such interest or penalties, determined after application of subparagraph (A)).",
     "For purposes of this subsection, the term “specified similar amount” means—",
     "the amount described in subclause (II) of section 6226(b)(4)(A)(ii) (including any failure to satisfy the requirement of subclause (I) of such section which is treated as a failure to pay such amount under section 6651(i)), and",
     "any amount assessed under paragraph (1)(B) upon a partner which is a partnership.",
     "For purposes of paragraph (1), a partner’s proportionate share is such percentage as the Secretary may determine on the basis of such partner’s distributive share. The Secretary shall make determinations under the preceding sentence such that the aggregate proportionate shares so determined total 100 percent.",
     "The liability of the partnership for any amount with respect to which a partner is made liable under paragraph (1) shall be reduced upon payment by the partner of such amount. Paragraph (1)(B) shall not apply with respect to any amount after the date on which such amount is paid by the partnership.",
     "For purposes of this subsection, an S corporation and its shareholders shall be treated in the same manner as a partnership and its partners.",
     "Subchapter B shall not apply to any assessment or collection under this paragraph.",
     "Except as otherwise provided in this subtitle, no assessment may be made (or proceeding in court begun without assessment) with respect to any partner with respect to an amount under paragraph (1) after the date which is 2 years after the date on which the Secretary provides the notice and demand referred to in paragraph (1) with respect to such amount."]
  -- US:6233
  | .interest6233 =>
    ["Except to the extent provided in section 6226(c), in the case of a partnership adjustment for a reviewed year—",
     "interest shall be computed under paragraph (2), and",
     "the partnership shall be liable for any penalty, addition to tax, or additional amount as provided in paragraph (3).",
     "The interest computed under this paragraph with respect to any partnership adjustment is the interest which would be determined under chapter 67 for the period beginning on the day after the return due date for the reviewed year and ending on the return due date for the adjustment year (or, if earlier, the date payment of the imputed underpayment is made). Proper adjustments in the amount determined under the preceding sentence shall be made for adjustments required for partnership taxable years after the reviewed year and before the adjustment year by reason of such partnership adjustment.",
     "Any penalty, addition to tax, or additional amount shall be determined at the partnership level as if such partnership had been an individual subject to tax under chapter 1 for the reviewed year and the imputed underpayment were an actual underpayment (or understatement) for such year.",
     "In the case of any failure to pay an imputed underpayment on the date prescribed therefor, the partnership shall be liable—",
     "for interest as determined under paragraph (2), and",
     "for any penalty, addition to tax, or additional amount as determined under paragraph (3).",
     "Interest determined under this paragraph is the interest that would be determined by treating the imputed underpayment as an underpayment of tax imposed in the adjustment year.",
     "Penalties, additions to tax, or additional amounts determined under this paragraph are the penalties, additions to tax, or additional amounts that would be determined—",
     "by applying section 6651(a)(2) to such failure to pay, and",
     "by treating the imputed underpayment as an underpayment of tax for purposes of part II of subchapter A of chapter 68.",
     "For rules allowing deposits to suspend running of interest on potential underpayments, see section 6603."]
  -- US:45W
  | .fleetCredit =>
    ["For purposes of section 38, the qualified commercial clean vehicle credit for any taxable year is an amount equal to the sum of the credit amounts determined under subsection (b) with respect to each qualified commercial clean vehicle placed in service by the taxpayer during the taxable year.",
     "Subject to paragraph (4), the amount determined under this subsection with respect to any qualified commercial clean vehicle shall be equal to the lesser of—",
     "15 percent of the basis of such vehicle (30 percent in the case of a vehicle not powered by a gasoline or diesel internal combustion engine), or",
     "the incremental cost of such vehicle.",
     "For purposes of paragraph (1)(B), the incremental cost of any qualified commercial clean vehicle is an amount equal to the excess of the purchase price for such vehicle over such price of a comparable vehicle.",
     "For purposes of this subsection, the term “comparable vehicle” means, with respect to any qualified commercial clean vehicle, any vehicle which is powered solely by a gasoline or diesel internal combustion engine and which is comparable in size and use to such vehicle.",
     "The amount determined under this subsection with respect to any qualified commercial clean vehicle shall not exceed—",
     "in the case of a vehicle which has a gross vehicle weight rating of less than 14,000 pounds, $7,500, and",
     "in the case of a vehicle not described in subparagraph (A), $40,000.",
     "For purposes of this section, the term “qualified commercial clean vehicle” means any vehicle which—",
     "meets the requirements of section 30D(d)(1)(C) and is acquired for use or lease by the taxpayer and not for resale,",
     "either—",
     "meets the requirements of subparagraph (D) of section 30D(d)(1) and is manufactured primarily for use on public streets, roads, and highways (not including a vehicle operated exclusively on a rail or rails), or",
     "is mobile machinery, as defined in section 4053(8) (including vehicles that are not designed to perform a function of transporting a load over the public highways),",
     "either—",
     "is propelled to a significant extent by an electric motor which draws electricity from a battery which has a capacity of not less than 15 kilowatt hours (or, in the case of a vehicle which has a gross vehicle weight rating of less than 14,000 pounds, 7 kilowatt hours) and is capable of being recharged from an external source of electricity, or",
     "is a motor vehicle which satisfies the requirements under subparagraphs (A) and (B) of section 30B(b)(3), and",
     "is of a character subject to the allowance for depreciation.",
     "Rules similar to the rules under subsection (f) of section 30D (without regard to paragraph (10) or (11) thereof) shall apply for purposes of this section.",
     "Subsection (c)(4) shall not apply to any vehicle which is not subject to a lease and which is placed in service by a tax-exempt entity described in clause (i), (ii), or (iv) of section 168(h)(2)(A).",
     "No credit shall be allowed under this section with respect to any vehicle for which a credit was allowed under section 30D.",
     "No credit shall be determined under subsection (a) with respect to any vehicle unless the taxpayer includes the vehicle identification number of such vehicle on the return of tax for the taxable year.",
     "The Secretary shall issue such regulations or other guidance as the Secretary determines necessary to carry out the purposes of this section, including regulations or other guidance relating to determination of the incremental cost of any qualified commercial clean vehicle.",
     "No credit shall be determined under this section with respect to any vehicle acquired after September 30, 2025 ."]
  -- US:6211
  | .deficiencyIRS =>
    ["For purposes of this title in the case of income, estate, and gift taxes imposed by subtitles A and B and excise taxes imposed by chapters 41, 42, 43, and 44 the term “deficiency” means the amount by which the tax imposed by subtitle A or B, or chapter 41, 42, 43, or 44 exceeds the excess of—",
     "the sum of",
     "the amount shown as the tax by the taxpayer upon his return, if a return was made by the taxpayer and an amount was shown as the tax by the taxpayer thereon, plus",
     "the amounts previously assessed (or collected without assessment) as a deficiency, over—",
     "the amount of rebates, as defined in subsection (b)(2), made.",
     "For purposes of this section—",
     "The tax imposed by subtitle A and the tax shown on the return shall both be determined without regard to payments on account of estimated tax, without regard to the credit under section 31, without regard to the credit under section 33, and without regard to any credits resulting from the collection of amounts assessed under section 6851 or 6852 (relating to termination assessments).",
     "The term “rebate” means so much of an abatement, credit, refund, or other repayment, as was made on the ground that the tax imposed by subtitle A or B or chapter 41, 42, 43, or 44 was less than the excess of the amount specified in subsection (a)(1) over the rebates previously made.",
     "The computation by the Secretary, pursuant to section 6014, of the tax imposed by chapter 1 shall be considered as having been made by the taxpayer and the tax so computed considered as shown by the taxpayer upon his return.",
     "For purposes of subsection (a)—",
     "any excess of the sum of the credits allowable under sections 21 by reason of subsection (g) thereof, 24 by reason of subsections (d) and (i)(1) thereof, 25A by reason of subsection (i) thereof, 32, 34, 35, 36, 36B, 6428, 6428A, 6428B, and 7527A over the tax imposed by subtitle A (determined without regard to such credits), and",
     "any excess of the sum of such credits as shown by the taxpayer on his return over the amount shown as the tax by the taxpayer on such return (determined without regard to such credits),",
     "shall be taken into account as negative amounts of tax.",
     "In determining the amount of any deficiency for purposes of this subchapter, adjustments to partnership-related items shall be made only as provided in subchapter C."]
  -- CA:18416@RTC18416.20073412
  | .lastAddress =>
    ["(a) Unless expressly otherwise provided in this part, any notice may be given by first-class mail postage prepaid.",
     "(b) For purposes of this part, any notice mailed to a taxpayer shall be sufficient if mailed to the taxpayer’s last known address.",
     "(c) The last known address shall be the address that appears on the taxpayer’s last return filed with the Franchise Tax Board, unless the taxpayer has provided to the Franchise Tax Board clear and concise written or electronic notification of a different address, or the Franchise Tax Board has an address it has reason to believe is the most current address for the taxpayer."]
  -- CA:18416.5@RTC18416.5.20241221
  | .secureFolder =>
    ["(a) The Franchise Tax Board may, by regulation, implement an alternative communication method that would allow the Franchise Tax Board, at the request of the taxpayer or the taxpayer’s authorized representative, to provide notification to the taxpayer in a preferred electronic communication method designated by the taxpayer that a notice, statement, bill, or other communication required or authorized under Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001) is available for viewing in the taxpayer’s limited access secure folder on the Franchise Tax Board’s internet website and would allow the taxpayer or the taxpayer’s authorized representative to file a protest, notification, and other communication to the Franchise Tax Board in a secure manner. Prior to obtaining the consent of a taxpayer to participate in the alternative communication method authorized by this section, the Franchise Tax Board shall advise the taxpayer or the taxpayer’s authorized representative of the ramifications of electing to receive notifications from the Franchise Tax Board in the manner selected and of failing to take appropriate action in response to one or more of those notifications.",
     "(b) Sending electronic notification to a taxpayer or the taxpayer’s authorized representative pursuant to the taxpayer’s request made in accordance with regulations authorized under subdivision (a) shall not be considered a violation of Section 19542 or 19542.1. Any electronic notification provided to a taxpayer using the alternative communication method authorized by this section shall include plain language advising the taxpayer that a failure to act may cause the taxpayer to forego procedural or administrative rights to challenge the proposed action.",
     "(c) Notwithstanding any other law regarding the use of United States mail, any notice, statement, bill, protest, and other communication from the Franchise Tax Board to a taxpayer or the taxpayer’s authorized representative and from a taxpayer or the taxpayer’s authorized representative to the Franchise Tax Board pursuant to the alternative communication method authorized by this section shall be treated as if it were mailed by United States mail, postage prepaid."]
  -- US:25C
  | .efficientDwelling =>
    ["In the case of an individual, there shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to 30 percent of the sum of—",
     "the amount paid or incurred by the taxpayer for qualified energy efficiency improvements installed during such taxable year,",
     "the amount of the residential energy property expenditures paid or incurred by the taxpayer during such taxable year, and",
     "the amount paid or incurred by the taxpayer during the taxable year for home energy audits.",
     "The credit allowed under this section with respect to any taxpayer for any taxable year shall not exceed $1,200.",
     "The credit allowed under this section by reason of subsection (a)(2) with respect to any taxpayer for any taxable year shall not exceed, with respect to any item of qualified energy property, $600.",
     "The credit allowed under this section by reason of subsection (a)(1) with respect to any taxpayer for any taxable year shall not exceed, in the aggregate with respect to all exterior windows and skylights, $600.",
     "The credit allowed under this section by reason of subsection (a)(1) with respect to any taxpayer for any taxable year shall not exceed—",
     "$250 in the case of any exterior door, and",
     "$500 in the aggregate with respect to all exterior doors.",
     "Notwithstanding paragraphs (1) and (2), the credit allowed under this section by reason of subsection (a)(2) with respect to any taxpayer for any taxable year shall not, in the aggregate, exceed $2,000 with respect to amounts paid or incurred for property described in clauses (i) and (ii) of subsection (d)(2)(A) and in subsection (d)(2)(B).",
     "The amount of the credit allowed under this section by reason of subsection (a)(3) shall not exceed $150.",
     "No credit shall be allowed under this section by reason of subsection (a)(3) unless the taxpayer includes with the taxpayer’s return of tax such information or documentation as the Secretary may require.",
     "For purposes of this section—",
     "The term “qualified energy efficiency improvements” means any energy efficient building envelope component, if—",
     "such component is installed in or on a dwelling unit located in the United States and owned and used by the taxpayer as the taxpayer’s principal residence (within the meaning of section 121),",
     "the original use of such component commences with the taxpayer, and",
     "such component reasonably can be expected to remain in use for at least 5 years.",
     "The term “energy efficient building envelope component” means a building envelope component which meets—",
     "in the case of an exterior window or skylight, Energy Star most efficient certification requirements,",
     "in the case of an exterior door, applicable Energy Star requirements, and",
     "in the case of any other component, the prescriptive criteria for such component established by the most recent International Energy Conservation Code standard in effect as of the beginning of the calendar year which is 2 years prior to the calendar year in which such component is placed in service.",
     "The term “building envelope component” means—",
     "any insulation material or system, including air sealing material or system, which is specifically and primarily designed to reduce the heat loss or gain of a dwelling unit when installed in or on such dwelling unit,",
     "exterior windows (including skylights), and",
     "exterior doors.",
     "The term “dwelling unit” includes a manufactured home which conforms to Federal Manufactured Home Construction and Safety Standards (part 3280 of title 24, Code of Federal Regulations).",
     "For purposes of this section—",
     "The term “residential energy property expenditures” means expenditures made by the taxpayer for qualified energy property which is—",
     "installed on or in connection with a dwelling unit located in the United States and used as a residence by the taxpayer, and",
     "originally placed in service by the taxpayer.",
     "Such term includes expenditures for labor costs properly allocable to the onsite preparation, assembly, or original installation of the property.",
     "The term “qualified energy property” means any of the following:",
     "Any of the following which meet or exceed the highest efficiency tier (not including any advanced tier) established by the Consortium for Energy Efficiency which is in effect as of the beginning of the calendar year in which the property is placed in service:",
     "An electric or natural gas heat pump water heater.",
     "An electric or natural gas heat pump.",
     "A central air conditioner.",
     "A natural gas, propane, or oil water heater.",
     "A natural gas, propane, or oil furnace or hot water boiler.",
     "A biomass stove or boiler which—",
     "uses the burning of biomass fuel to heat a dwelling unit located in the United States and used as a residence by the taxpayer, or to heat water for use in such a dwelling unit, and",
     "has a thermal efficiency rating of at least 75 percent (measured by the higher heating value of the fuel).",
     "Any oil furnace or hot water boiler which—",
     "meets or exceeds 2021 Energy Star efficiency criteria, and",
     "is rated by the manufacturer for use with fuel blends at least 20 percent of the volume of which consists of an eligible fuel.",
     "Any improvement to, or replacement of, a panelboard, sub-panelboard, branch circuits, or feeders which—",
     "is installed in a manner consistent with the National Electric Code,",
     "has a load capacity of not less than 200 amps,",
     "is installed in conjunction with—",
     "any qualified energy efficiency improvements, or",
     "any qualified energy property described in subparagraphs (A) through (C) for which a credit is allowed under this section for expenditures with respect to such property, and",
     "enables the installation and use of any property described in subclause (I) or (II) of clause (iii).",
     "For purposes of paragraph (2), the term “eligible fuel” means—",
     "biodiesel and renewable diesel (within the meaning of section 40A),",
     "second generation biofuel (within the meaning of section 40), and",
     "transportation fuel (as defined in section 45Z(d)(5)).",
     "For purposes of this section, the term “home energy audit” means an inspection and written report with respect to a dwelling unit located in the United States and owned or used by the taxpayer as the taxpayer’s principal residence (within the meaning of section 121) which—",
     "identifies the most significant and cost-effective energy efficiency improvements with respect to such dwelling unit, including an estimate of the energy and cost savings with respect to each such improvement, and",
     "is conducted and prepared by a home energy auditor that meets the certification or other requirements specified by the Secretary in regulations or other guidance (as prescribed by the Secretary not later than 365 days after the date of the enactment of this subsection).",
     "For purposes of this section—",
     "Rules similar to the rules under paragraphs (4), (5), (6), (7), and (8) of section 25D(e) shall apply.",
     "Any expenditure otherwise qualifying as an expenditure under this section shall not be treated as failing to so qualify merely because such expenditure was made with respect to two or more dwelling units.",
     "In the case of any expenditure described in subparagraph (A), the amount of the credit allowable under subsection (a) shall (subject to paragraph (1)) be computed separately with respect to the amount of the expenditure made for each dwelling unit.",
     "For purposes of determining the amount of expenditures made by any individual with respect to any property, there shall not be taken into account expenditures which are made from subsidized energy financing (as defined in section 48(a)(4)(C)).",
     "For purposes of this subtitle, if a credit is allowed under this section for any expenditure with respect to any property, the increase in the basis of such property which would (but for this subsection) result from such expenditure shall be reduced by the amount of the credit so allowed.",
     "No credit shall be allowed under subsection (a) with respect to any item of specified property placed in service after December 31, 2024 , unless—",
     "such item is produced by a qualified manufacturer, and",
     "the taxpayer includes the qualified product identification number of such item on the return of tax for the taxable year.",
     "For purposes of this section, the term “qualified product identification number” means, with respect to any item of specified property, the product identification number assigned to such item by the qualified manufacturer pursuant to the methodology referred to in paragraph (3).",
     "For purposes of this section, the term “qualified manufacturer” means any manufacturer of specified property which enters into an agreement with the Secretary which provides that such manufacturer will—",
     "assign a product identification number to each item of specified property produced by such manufacturer utilizing a methodology that will ensure that such number (including any alphanumeric) is unique to each such item (by utilizing numbers or letters which are unique to such manufacturer or by such other method as the Secretary may provide),",
     "label such item with such number in such manner as the Secretary may provide, and",
     "make periodic written reports to the Secretary (at such times and in such manner as the Secretary may provide) of the product identification numbers so assigned and including such information as the Secretary may require with respect to the item of specified property to which such number was so assigned.",
     "For purposes of this subsection, the term “specified property” means any qualified energy property and any property described in subparagraph (B) or (C) of subsection (c)(3).",
     "This section shall not apply with respect to any property placed in service after December 31, 2025 ."]
  -- US:6037
  | .k1Federal =>
    ["Every S corporation shall make a return for each taxable year, stating specifically the items of its gross income and the deductions allowable by subtitle A, the names and addresses of all persons owning stock in the corporation at any time during the taxable year, the number of shares of stock owned by each shareholder at all times during the taxable year, the amount of money and other property distributed by the corporation during the taxable year to each shareholder, the date of each such distribution, each shareholder’s pro rata share of each item of the corporation for the taxable year, and such other information, for the purpose of carrying out the provisions of subchapter S of chapter 1, as the Secretary may by forms and regulations prescribe. Any return filed pursuant to this section shall, for purposes of chapter 66 (relating to limitations), be treated as a return filed by the corporation under section 6012.",
     "Each S corporation required to file a return under subsection (a) for any taxable year shall (on or before the day on which the return for such taxable year was filed) furnish to each person who is a shareholder at any time during such taxable year a copy of such information shown on such return as may be required by regulations.",
     "A shareholder of an S corporation shall, on such shareholder’s return, treat a subchapter S item in a manner which is consistent with the treatment of such item on the corporate return.",
     "In the case of any subchapter S item, if—",
     "the corporation has filed a return but the shareholder’s treatment on his return is (or may be) inconsistent with the treatment of the item on the corporate return, or",
     "the corporation has not filed a return, and",
     "the shareholder files with the Secretary a statement identifying the inconsistency,",
     "paragraph (1) shall not apply to such item.",
     "A shareholder shall be treated as having complied with clause (ii) of subparagraph (A) with respect to a subchapter S item if the shareholder—",
     "demonstrates to the satisfaction of the Secretary that the treatment of the subchapter S item on the shareholder’s return is consistent with the treatment of the item on the schedule furnished to the shareholder by the corporation, and",
     "elects to have this paragraph apply with respect to that item.",
     "In any case—",
     "described in subparagraph (A)(i)(I) of paragraph (2), and",
     "in which the shareholder does not comply with subparagraph (A)(ii) of paragraph (2),",
     "any adjustment required to make the treatment of the items by such shareholder consistent with the treatment of the items on the corporate return shall be treated as arising out of mathematical or clerical errors and assessed according to section 6213(b)(1). Paragraph (2) of section 6213(b) shall not apply to any assessment referred to in the preceding sentence.",
     "For purposes of this subsection, the term “subchapter S item” means any item of an S corporation to the extent that regulations prescribed by the Secretary provide that, for purposes of this subtitle, such item is more appropriately determined at the corporation level than at the shareholder level.",
     "For addition to tax in the case of a shareholder’s negligence in connection with, or disregard of, the requirements of this section, see part II of subchapter A of chapter 68."]
  -- CA:18601@RTC18601.20163481
  | .k1State =>
    ["(a) Except as provided in subdivision (b), (c), or (d), every taxpayer subject to the tax imposed by Part 11 (commencing with Section 23001) shall, on or before the 15th day of the fourth month following the close of its taxable year, transmit to the Franchise Tax Board a return in a form prescribed by it, specifying for the taxable year, all the facts as it may by rule, or otherwise, require in order to carry out this part. A tax return, disclosing net income for any taxable year, filed pursuant to Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501) of Part 11 shall be deemed filed pursuant to the proper chapter of Part 11 for the same taxable period, if the chapter under which the return is filed is determined erroneous.",
     "(b) In the case of cooperative associations described in Section 24404, returns shall be filed on or before the 15th day of the ninth month following the close of its taxable year.",
     "(c) In the case of taxpayers required to file a return for a short period under Section 24634, the due date for the short period return shall be the same as the due date of the federal tax return that includes the net income of the taxpayer for that short period, or the due date specified in subdivision (a) if no federal return is required to be filed that would include the net income for that short period.",
     "(d) (1) In the case of an “S corporation” described in Section 1361 of the Internal Revenue Code, relating to S corporation defined, returns shall be filed on or before the 15th day of the third month following the close of its taxable year.",
     "(2) For taxable years beginning on or after January 1, 1997, each “S corporation” required to file a return under subdivision (a) for any taxable year shall, on or before the day on which the return for the taxable year was filed, furnish each person who is a shareholder at any time during the taxable year a copy of the information shown on the return.",
     "(e) For taxable years beginning on or after January 1, 1997:",
     "(1) A shareholder of an “S corporation” shall, on the shareholder’s return, treat a Subchapter S item in a manner that is consistent with the treatment of the item on the corporate return.",
     "(2) (A) In the case of any Subchapter S item, paragraph (1) shall not apply to that item if both of the following occur:",
     "(i) Either of the following occurs:",
     "(I) The corporation has filed a return, but the shareholder’s treatment of the item on the shareholder’s return is, or may be, inconsistent with the treatment of the item on the corporate return.",
     "(II) The corporation has not filed a return.",
     "(ii) The shareholder files with the Franchise Tax Board a statement identifying the inconsistency.",
     "(B) A shareholder shall be treated as having complied with clause (ii) of subparagraph (A) with respect to a Subchapter S item if the shareholder does both of the following:",
     "(i) Demonstrates to the satisfaction of the Franchise Tax Board that the treatment of the Subchapter S item on the shareholder’s return is consistent with the treatment of the item on the schedule furnished to the shareholder by the corporation.",
     "(ii) Elects to have this paragraph apply with respect to that item.",
     "(3) In any case described in subclause (I) of clause (i) of subparagraph (A) of paragraph (2), and in which the shareholder does not comply with clause (ii) of subparagraph (A) of paragraph (2), any adjustment required to make the treatment of the items by the shareholder consistent with the treatment of the items on the corporate return shall be treated as arising out of a mathematical error and assessed and collected under Section 19051.",
     "(4) For purposes of this subdivision, “Subchapter S item” means any item of an “S corporation” to the extent provided by regulations that, for purposes of Part 10 (commencing with Section 17001) or this part, the item is more appropriately determined at the corporation level than at the shareholder level.",
     "(5) The penalties imposed under Article 7 (commencing with Section 19131) of Chapter 4 shall apply in the case of a shareholder’s negligence in connection with, or disregard of, the requirements of this section.",
     "(f) The amendments made to this section by the act adding this subdivision shall apply to returns for taxable years beginning on or after January 1, 2016."]
  -- CA:18602@RTC18602.19933126
  | .chapterChange =>
    ["In the event that taxes, interest, and penalties have been or shall be assessed against, paid by, or collected from a corporation under Chapter 2 (commencing with Section 23101) of Part 11, which assessment, payment, or collection should have been made under Chapter 3 (commencing with Section 23501) of Part 11, those taxes, interest, and penalties shall be considered as having been assessed, paid, or collected under Chapter 3 (commencing with Section 23501) of Part 11 as of the date or dates they were made."]
  -- CA:18604@RTC18604.199998754.5
  | .extendCorpCA =>
    ["(a) The Franchise Tax Board may grant a reasonable extension of time for filing any return, declaration, statement, or other document required by Part 11 (commencing with Section 23001), in the manner and form as the Franchise Tax Board may determine. No extension or extensions shall aggregate more than seven months from the due date for filing the return.",
     "(b) An extension of time granted pursuant to this section is not an extension of time for payment of tax required to be paid on or before the due date of the return without regard to extension. Underpayment of tax penalties shall be imposed as provided by law without regard to any extension granted under this section."]
  -- CA:18606@RTC18606.19976059
  | .corporateBankruptcy =>
    ["(a) In cases where receivers, trustees in a case under Title 11 of the United States Code, or assignees are operating the property or business of a corporation those receivers, trustees, or assignees shall make returns for that corporation in the same manner and form as that corporation is required to make a return.",
     "(b) Any tax due on the basis of returns made by receivers, trustees, or assignees shall be collected in the same manner as if collected from the corporation of whose business or property they have custody and control."]
  -- CA:18622.5@RTC18622.5.202623629
  | .auditReportCA =>
    ["(a) Notwithstanding Section 18622, if any item required to be shown on a federal partnership return, including any partnership-related item, is changed or corrected by the Commissioner of Internal Revenue or other officer of the United States or other competent authority, and the partnership is issued an adjustment under Section 6225 of the Internal Revenue Code or makes a federal election for alternative payment with the Internal Revenue Service as part of a Partnership Level Audit, the partnership shall report each change or correction to the Franchise Tax Board for the reviewed year within six months after the date of each final federal determination. The report of adjustments or return reporting the adjustments shall be sufficiently detailed to allow computation of the California tax change resulting from the federal adjustment and shall be reported in the form and manner as prescribed by the Franchise Tax Board.",
     "(b) For purposes of this section the following terms have the following meanings:",
     "(1) “Administrative adjustment request” means an administrative adjustment request filed by a partnership under Section 6227 of the Internal Revenue Code.",
     "(2) “California share of the adjustments” means the adjustments described in subdivision (a), subject to the provisions of Chapter 11 (commencing with Section 17951) of Part 10 and the provisions of Chapter 17 (commencing with Section 25101) of Part 11.",
     "(3) “Date of each final federal determination” means the date on which each adjustment or resolution resulting from an Internal Revenue Service examination is assessed pursuant to Section 6203 of the Internal Revenue Code.",
     "(4) “Direct partner” means a partner that holds an interest directly in a partnership or pass-through entity.",
     "(5) “Federal adjustment” means a change to an item or amount determined under the Internal Revenue Code that is used by a partner or partnership to compute state tax owed for the reviewed year whether that change results from action by the Internal Revenue Service, including a Partnership Level Audit, or the filing of a federal refund claim, or an Administrative Adjustment Request by the partnership. A Federal Adjustment is positive to the extent that it increases taxable income as determined under Part 10 (commencing with Section 17001) or net income as determined under Part 11 (commencing with Section 23001) and is negative to the extent that it decreases taxable income as determined under Part 10 (commencing with Section 17001) or net income as determined under Part 11 (commencing with Section 23001).",
     "(6) “Federal election for alternative payment” refers to the election described in Section 6226 of the Internal Revenue Code, relating to alternative to payment of imputed underpayment by partnership.",
     "(7) “Indirect partner” means a partner in a partnership or pass-through entity that itself holds an interest directly, or through another indirect partner, in a partnership or pass-through entity.",
     "(8) “Partnership level audit” means an examination by the Internal Revenue Service at the partnership level pursuant to Subchapter C of Chapter 63 of Subtitle F of Title 26 of the Internal Revenue Code, which results in a federal adjustment.",
     "(9) “Publicly traded partnership” means either of the following:",
     "(A) A partnership that is a publicly traded partnership within the meaning of Section 7704 of the Internal Revenue Code.",
     "(B) Any other partnership where more than 10 percent of the profits or capital interest is owned directly or indirectly by a partnership described in subparagraph (A).",
     "(10) “Reallocation adjustment” means a federal adjustment that changes the shares of items of partnership income, gain, loss, expense, or credit allocated to direct partners. A positive reallocation adjustment means a reallocation adjustment that would increase state taxable income for direct partners, and a negative reallocation adjustment means a reallocation adjustment that would decrease state taxable income for direct partners.",
     "(11) “Reviewed year” has the meaning provided in Section 6225(d)(1) of the Internal Revenue Code.",
     "(12) “Tiered partner” means any partner that is a partnership or pass-through entity.",
     "(13) “Partnership-related item” has the meaning provided in Section 6241(2)(B) of the Internal Revenue Code.",
     "(c) (1) Notwithstanding Section 17024.5, and except as otherwise provided in this subdivision, any election made for federal purposes under the provisions of Subchapter C (commencing with Section 6221) of Chapter 63 of the Internal Revenue Code shall be applicable for purposes of Part 10 (commencing with Section 17001), this part, and Part 11 (commencing with Section 23001), and a separate election shall not be allowed.",
     "(2) In the case of any unitary partner whose distributive share of a partnership’s income and apportionment factors would properly be included in the computation of that partner’s business income (within the meaning of subdivision (a) of Section 25120) apportioned to California on that partner’s original California franchise or income tax return, subparagraph (A) of paragraph (1) of subdivision (d) shall not apply and instead such partner shall be treated as having filed an amended return within the meaning of Section 6225(c)(2) of the Internal Revenue Code for purposes of this section and that partner shall file an amended return to separately report its California share of the adjustments under Section 18622.",
     "(3) (A) Notwithstanding paragraph (1), and subject to the requirement of paragraph (2), a partnership may file a request, in the form and manner specified by the Franchise Tax Board, to make an election different from their federal election under this section, and the Franchise Tax Board shall grant such requests as specified in subparagraphs (B) and (C).",
     "(B) In the case where an audited partnership or a tiered partnership makes a federal election for alternative payment, which requires adjustments to be taken into account by the partners, the Franchise Tax Board shall grant a request to make an election different from their federal election pursuant to subparagraph (A), provided that the partnership properly computes the amount of the tax due under the provisions specified in subparagraph (A) of paragraph (1) of subdivision (d).",
     "(C) In the case where an audited partnership pays the tax at the federal level under Section 6225(a) of the Internal Revenue Code or a tiered partnership pays the tax at the federal level under Section 6226(b)(4)(A)(ii)(II), the Franchise Tax Board shall grant a request to make an election different from their federal election pursuant to subparagraph (A), provided the partnership is able to demonstrate to the Franchise Tax Board that the Franchise Tax Board’s ability to collect any state income or franchise taxes would not be impeded and the partnership properly follows the reporting provisions specified in paragraph (2) of subdivision (d).",
     "(4) (A) Each tiered partner and each indirect partner of an audited partnership shall be subject to the applicable election, reporting and payment requirements for audited partnerships and their direct partners under this section.",
     "(B) Each tiered partner and indirect partner must make all reports and payments required to be made by such partners under this section no later than 90 days after the time for filing and furnishing statements to tiered partners and their partners, as required under Section 6226 of the Internal Revenue Code and any regulations thereunder.",
     "(d) (1) (A) If the change or correction described in subdivision (a) results in an increase of the amount of tax payable under Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001), and if paragraph (2) does not apply, then a tax is hereby imposed on the partnership determined as follows, in lieu of taxes owed by its direct partners and indirect partners:",
     "(i) Exclude from federal adjustments and any positive reallocation adjustments the distributive share of these adjustments made to a tax-exempt partner that is not unrelated business taxable income within the meaning of Section 23731.",
     "(ii) Exclude from federal adjustments and any positive reallocation adjustments the distributive share of the adjustments made to a partner that has previously filed an amended return under Section 18622 reporting the distributive share and paid any additional state tax liability due.",
     "(iii) With respect to any corporate partner or tax-exempt partner that is not excluded under paragraph (2) of subdivision (c) or clauses (i) or (ii), determine the total distributive share of all federal adjustments and positive reallocation adjustments, and apportion and allocate the adjustments as provided in Chapter 17 (commencing with Section 25101) of Part 11, and multiply that amount by the highest marginal tax rate provided in Sections 23151 or 23501, as applicable, for the reviewed year.",
     "(iv) With respect to all tiered partners, nonresident individual partners, or nonresident fiduciary partners not excluded under paragraph (2) of subdivision (c) or clause (i) or (ii) or taken into account under clause (iii), determine the total distributive share of all federal adjustments and positive reallocation adjustments and compute the amount of California source income attributable to the adjustments as provided in Chapter 11 (commencing with Section 17951) of Part 10 and the provisions of Chapter 17 (commencing with Section 25101) of Part 11, and multiply that amount by the highest marginal tax rate applicable to individuals for the reviewed year.",
     "(v) With respect to all resident partners, resident fiduciary partners, or any other partners not excluded under paragraph (2) of subdivision (c) or clauses (i) or (ii) or taken into account under clauses (iii) or (iv), determine the total distributive share of all federal adjustments and positive reallocation adjustments that are subject to tax under subdivisions (a) or (c) of Section 17041, and multiply that amount by the highest marginal tax rate applicable to individuals for the reviewed year.",
     "(vi) The total tax imposed under this paragraph shall be equal to the sum of the amounts determined under clauses (iii), (iv), and (v). The tax imposed under this subdivision shall be due and payable as provided in Section 19001 and treated as if imposed under Part 10 (commencing with Section 17001).",
     "(B) Penalties and interest, as applicable, shall be imposed under Article 6 of Chapter 4 (commencing with Section 19101) and Article 7 of Chapter 4 (commencing with Section 19131) from the original due date of the partnership return for the reviewed year.",
     "(2) If the partnership makes a federal election for alternative payment under Section 6226 of the Internal Revenue Code, then the partnership shall file an amended California Nonresident Group Return for all nonresident direct partners under Section 18535 and pay the additional amount of tax due that would have been due had the federal adjustments been reported properly as required. For any partners not included in the amended California Nonresident Group Return, the amount reported to each partner shall be an adjustment to the partner’s share of partnership items as a result of the change or correction in subdivision (a) and each partner shall report any adjustments in accordance with Section 18622.",
     "(e) Subject to the approval of the Franchise Tax Board, an audited partnership or tiered partner may enter into an alternative agreement with the Franchise Tax Board regarding any issue resulting from a federal audit adjustment, amended federal return, or administrative adjustment that would otherwise be subject to this section, including, but not limited to, the reporting and payment of tax, applicable time requirements, or any other provision that will provide, to the satisfaction of the Franchise Tax Board, for the reporting and payment of any taxes, penalties, and interest due pursuant to this section.",
     "(f) (1) If a partnership files a report or return as required under subdivision (a) after the six-month period specified in subdivision (a) or if the partnership or partner does not pay the tax required under subdivision (c) when due and payable, the Franchise Tax Board shall mail notice to the partnership of the deficiency proposed to be assessed pursuant to Section 19033. The deficiency proposed to be assessed must be mailed within four years from the date the change or correction was reported pursuant to subdivision (a), the return or payment was due, or within four years from the date the return was filed, whichever period expires later.",
     "(2) If a partnership files a report, or files a return required under subdivision (a) within six months of the final federal determination, the Franchise Tax Board shall mail notice to the partnership of the deficiency proposed to be assessed pursuant to Section 19033. The deficiency proposed to be assessed must be mailed within two years from the date the change or correction was reported pursuant to subdivision (a).",
     "(3) If the partnership fails to file a report or return as required by subdivision (a), a notice of proposed deficiency assessment resulting from the federal determination may be made at any time.",
     "(g) (1) Nothing in this section is intended to prevent the Franchise Tax Board from assessing direct partners or indirect partners for taxes they owe in the event that an audited partnership or tiered partner fails to timely make any report or payment required by this section for any reason.",
     "(2) If a partnership’s report of the California tax changes resulting from the adjustments filed pursuant to subdivision (a) results in an overstatement of California taxable or net income, the adjustment shall be applied as follows:",
     "(A) If the original adjustments were passed through to the partners under paragraph (2) of subdivision (c), the revised adjustment shall be passed through to the partners. The partnership shall file or amend the return as described in subdivision (a).",
     "(B) If the tax on the adjustments was originally paid by the partnership under paragraph (1) of subdivision (c), the partnership may amend the return filed under paragraph (1) of subdivision (c) to claim a refund of that overpayment within the time periods provided by Section 19311. This subparagraph shall not allow a partnership to claim an overpayment for amounts not actually paid by the partnership.",
     "(3) If properly reported and paid by the partnership or tiered partner, the amount determined in subparagraph (A) of paragraph (1) of subdivision (d) or similarly under an optional election, will be treated as paid in satisfaction of taxes owed by its direct and indirect partners on the same federal adjustments. The direct partners or indirect partners may not take any deduction or credit for this amount or claim a refund of the amount in this state. Nothing in this subdivision shall preclude a partner from claiming a credit against taxes paid to this state pursuant to Chapter 12 (commencing with Section 18001) of Part 10 of Division 2, with respect to any amount paid by the partnership, or any amount paid by any tiered partnership that is a direct partner or indirect partner in the partnership, on that partner’s behalf to another state.",
     "(h) (1) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section, including any requirements or procedures necessary to seek a written consent under paragraph (3) of subdivision (g).",
     "(2) The Franchise Tax Board may prescribe regulations necessary or appropriate to implement the purposes of this section, including regulations to determine the California share of adjustments.",
     "(i) A publicly traded partnership that is otherwise in compliance with this section shall not be subject to paragraph (2) of subdivision (d). For purposes of the reporting requirements set forth in subdivision (a), a publicly traded partnership shall only be required to report their direct partners’ distributive share of a federal adjustment to the Franchise Tax Board. A publicly traded partnership shall be deemed to have made a federal election for alternative payment pursuant to Section 6226 of the Internal Revenue Code unless the publicly traded partnership files a request to make an election different from their federal election pursuant to paragraph (3) of subdivision (c).",
     "(j) In order to reduce the administrative burden on taxpayers that may be imposed by additional filings and payments that do not contribute materially to revenue, the Franchise Tax Board shall convene a meeting or meetings of interested parties for the purpose of determining appropriate de minimis partner reporting and payment requirements as the result of a partnership level audit.",
     "(k) (1) With respect to an action required or permitted to be taken by a partnership under this section and a proceeding under this part with respect to federal adjustments arising from a partnership level audit or an administrative adjustment request, the state partnership representative for the reviewed year shall have the sole authority to act on behalf of the partnership, and its partners and indirect partners shall be bound by those actions.",
     "(2) The state partnership representative for the reviewed year is the partnership’s federal partnership representative, unless the partnership designates in writing another person as its state partnership representative.",
     "(3) The Franchise Tax Board may establish reasonable qualifications for and procedures for designating a person, other than the federal partnership representative, to be the state partnership representative.",
     "(l) This section shall apply to final federal determinations assessed pursuant to amendments made to Subchapter C of Chapter 63 of the Internal Revenue Code."]
  -- US:6231
  | .noticeDelivery =>
    ["The Secretary shall mail to the partnership and the partnership representative—",
     "notice of any administrative proceeding initiated at the partnership level with respect to an adjustment of any partnership-related item for any partnership taxable year, or any partner’s distributive share thereof,",
     "notice of any proposed partnership adjustment resulting from such proceeding, and",
     "notice of any final partnership adjustment resulting from such proceeding.",
     "Any notice of a final partnership adjustment shall be sufficient if mailed to the last known address of the partnership representative or the partnership (even if the partnership has terminated its existence). The first sentence shall apply to any proceeding with respect to an administrative adjustment request filed by a partnership under section 6227.",
     "Any notice of a proposed partnership adjustment shall not be mailed later than the date determined under section 6235 (determined without regard to paragraphs (2) and (3) of subsection (a) thereof).",
     "Except to the extent that the partnership elects to waive the application of this subparagraph, any notice of a final partnership adjustment shall not be mailed earlier than 270 days after the date on which the notice of the proposed partnership adjustment is mailed.",
     "For the period of limitations on making adjustments, see section 6235.",
     "If the Secretary mails a notice of a final partnership adjustment to any partnership for any partnership taxable year and the partnership files a petition under section 6234 with respect to such notice, in the absence of a showing of fraud, malfeasance, or misrepresentation of a material fact, the Secretary shall not mail another such notice to such partnership with respect to such taxable year.",
     "The Secretary may, with the consent of the partnership, rescind any notice of a partnership adjustment mailed to such partnership. Any notice so rescinded shall not be treated as a notice of a partnership adjustment for purposes of this subchapter, and the taxpayer shall have no right to bring a proceeding under section 6234 with respect to such notice."]
  -- US:6234
  | .petitionCourt =>
    ["Within 90 days after the date on which a notice of a final partnership adjustment is mailed under section 6231 with respect to any partnership taxable year, the partnership may file a petition for a readjustment for such taxable year with—",
     "the Tax Court,",
     "the district court of the United States for the district in which the partnership’s principal place of business is located, or",
     "the Court of Federal Claims.",
     "A readjustment petition under this section may be filed in a district court of the United States or the Court of Federal Claims only if the partnership filing the petition deposits with the Secretary, on or before the date the petition is filed, the amount of (as of the date of the filing of the petition) the imputed underpayment, penalties, additions to tax, and additional amounts with respect to such imputed underpayment if the partnership adjustment was made as provided by the notice of final partnership adjustment. The court may by order provide that the jurisdictional requirements of this paragraph are satisfied where there has been a good faith attempt to satisfy such requirement and any shortfall of the amount required to be deposited is timely corrected.",
     "Any amount deposited under paragraph (1), while deposited, shall not be treated as a payment of tax for purposes of this title (other than chapter 67).",
     "A court with which a petition is filed in accordance with this section shall have jurisdiction to determine all partnership-related items for the partnership taxable year to which the notice of final partnership adjustment relates, the proper allocation of such items among the partners, and the applicability of any penalty, addition to tax, or additional amount for which the partnership may be liable under this subchapter.",
     "Any determination by a court under this section shall have the force and effect of a decision of the Tax Court or a final judgment or decree of the district court or the Court of Federal Claims, as the case may be, and shall be reviewable as such. The date of any such determination shall be treated as being the date of the court’s order entering the decision.",
     "If an action brought under this section is dismissed other than by reason of a rescission under section 6231(c), 1 1 See References in Text note below. the decision of the court dismissing the action shall be considered as its decision that the notice of final partnership adjustment is correct, and an appropriate order shall be entered in the records of the court."]
  -- US:6235
  | .auditLastDay =>
    ["Except as otherwise provided in this section or section 905(c), no adjustment under this subchapter for any partnership taxable year may be made after the later of—",
     "the date which is 3 years after the latest of—",
     "the date on which the partnership return for such taxable year was filed,",
     "the return due date for the taxable year, or",
     "the date on which the partnership filed an administrative adjustment request with respect to such year under section 6227, or",
     "in the case of any modification of an imputed underpayment under section 6225(c), the date that is 270 days (plus the number of days of any extension consented to by the Secretary under paragraph (7) thereof) after the date on which everything required to be submitted to the Secretary pursuant to such section is so submitted, or",
     "in the case of any notice of a proposed partnership adjustment under section 6231(a)(2), the date that is 330 days (plus the number of days of any extension consented to by the Secretary under section 6225(c)(7)) after the date of such notice.",
     "The period described in subsection (a) (including an extension period under this subsection) may be extended by an agreement entered into by the Secretary and the partnership before the expiration of such period.",
     "In the case of a false or fraudulent partnership return with intent to evade tax, the adjustment may be made at any time.",
     "If any partnership omits from gross income an amount properly includible therein and such amount is described in subparagraph (A) or (C) of section 6501(e)(1), subsection (a) shall be applied by substituting “6 years” for “3 years”.",
     "In the case of a failure by a partnership to file a return for any taxable year, the adjustment may be made at any time.",
     "For purposes of this section, a return executed by the Secretary under subsection (b) of section 6020 on behalf of the partnership shall not be treated as a return of the partnership.",
     "In the case of a partnership that is required to report any information described in section 6501(c)(8), the time for making any adjustment under this subchapter with respect to any tax return, event, or period to which such information relates shall not expire before the date that is determined under section 6501(c)(8).",
     "If a partnership fails to include on any return or statement any information with respect to a listed transaction as described in section 6501(c)(10), the time for making any adjustment under this subchapter with respect to such transaction shall not expire before the date that is determined under section 6501(c)(10)."]
  -- US:6663
  | .civilFraud =>
    ["If any part of any underpayment of tax required to be shown on a return is due to fraud, there shall be added to the tax an amount equal to 75 percent of the portion of the underpayment which is attributable to fraud.",
     "If the Secretary establishes that any portion of an underpayment is attributable to fraud, the entire underpayment shall be treated as attributable to fraud, except with respect to any portion of the underpayment which the taxpayer establishes (by a preponderance of the evidence) is not attributable to fraud.",
     "In the case of a joint return, this section shall not apply with respect to a spouse unless some part of the underpayment is due to the fraud of such spouse."]
  -- US:6665
  | .collectPenalty =>
    ["Except as otherwise provided in this title—",
     "the additions to the tax, additional amounts, and penalties provided by this chapter shall be paid upon notice and demand and shall be assessed, collected, and paid in the same manner as taxes; and",
     "any reference in this title to “tax” imposed by this title shall be deemed also to refer to the additions to the tax, additional amounts, and penalties provided by this chapter.",
     "For purposes of subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes), subsection (a) shall not apply to any addition to tax under section 6651, 6654, or 6655; except that it shall apply—",
     "in the case of an addition described in section 6651, to that portion of such addition which is attributable to a deficiency in tax described in section 6211; or",
     "to an addition described in section 6654 or 6655, if no return is filed for the taxable year."]
  -- CA:18648.5@RTC18648.5.199761156
  | .benefitStatement =>
    ["(a) Section 6115 of the Internal Revenue Code, relating to disclosure related to quid pro quo contributions, shall apply, except as otherwise provided.",
     "(b) The requirements of subdivision (a) shall be treated as being satisfied upon a showing that the requirements in Section 6115 of the Internal Revenue Code have been met with respect to that contribution for federal purposes.",
     "(c) The provisions of this section shall apply to quid pro quo contributions made on or after January 1, 1997."]
  -- CA:19182.5@RTC19182.5.199761161
  | .missingDonorStatement =>
    ["(a) A penalty shall be imposed for failing to meet the requirements of Section 18648.5 and the penalty amount shall be determined in accordance with Section 6714 of the Internal Revenue Code.",
     "(b) No penalty shall be imposed under paragraph (1) upon a showing that the requirements in Section 6115 of the Internal Revenue Code have been met with respect to that contribution for federal purposes.",
     "(c) The provisions of this section shall apply to quid pro quo contributions made on or after January 1, 1997."]
  -- US:6225
  | .payInAdjustmentYear =>
    ["In the case of any adjustments by the Secretary to any partnership-related items with respect to any reviewed year of a partnership—",
     "if such adjustments result in an imputed underpayment, the partnership shall pay an amount equal to such imputed underpayment in the adjustment year as provided in section 6232, and",
     "if such adjustments do not result in an imputed underpayment, such adjustments shall be taken into account by the partnership in the adjustment year.",
     "For purposes of this subchapter—",
     "Except as otherwise provided in this section, any imputed underpayment with respect to any reviewed year shall be determined by the Secretary by—",
     "appropriately netting all partnership adjustments with respect to such reviewed year, and",
     "applying the highest rate of tax in effect for the reviewed year under section 1 or 11.",
     "In the case of any adjustment which reallocates the distributive share of any item from one partner to another, such adjustment shall be taken into account by disregarding so much of such adjustment as results in a decrease in the amount of the imputed underpayment.",
     "For purposes of paragraph (1)(A), partnership adjustments for any reviewed year shall first be separately determined (and netted as appropriate) within each category of items that are required to be taken into account separately under section 702(a) or other provision of this title.",
     "If any adjustment would (but for this paragraph)—",
     "result in a decrease in the amount of the imputed underpayment, and",
     "could be subject to any additional limitation under the provisions of this title (or not allowed, in whole or in part, against ordinary income) if such adjustment were taken into account by any person,",
     "such adjustment shall not be taken into account under paragraph (1)(A) except to the extent otherwise provided by the Secretary.",
     "The Secretary shall establish procedures under which the imputed underpayment amount may be modified consistent with the requirements of this subsection.",
     "Such procedures shall provide that if—",
     "one or more partners file returns for the taxable year of the partners which includes the end of the reviewed year of the partnership (and for any taxable year with respect to which any tax attribute is affected by reason of any adjustment referred to in clause (ii)),",
     "such returns take into account all adjustments under subsection (a) properly allocable to such partners (and the effect of such adjustments on any tax attributes), and",
     "payment of any tax due is included with such returns,",
     "then the imputed underpayment amount shall be determined without regard to the portion of the adjustments so taken into account.",
     "Such procedures shall provide that, with respect to any partner referred to in subparagraph (A), the requirements of subparagraph (A) shall be treated as satisfied with respect to adjustments properly allocable to such partner if, in lieu of filing the returns described in such subparagraph—",
     "the amounts described in subparagraph (A)(iii) are paid by the partner,",
     "the partner agrees to take into account, in the form and manner prescribed by the Secretary, the adjustments to the tax attributes of such partner referred to in subparagraph (A)(ii), and",
     "such partner provides, in the form and manner specified by the Secretary (including, if the Secretary so specifies, in the same form as on an amended return), such information as the Secretary may require to carry out this subparagraph.",
     "In the case of any adjustment which reallocates the distributive share of any item from one partner to another, this paragraph shall apply with respect to any such partner only if the requirements of subparagraph (A) or (B) are satisfied with respect to all partners affected by such adjustment.",
     "In the case of adjustments referred to in subparagraph (A)(ii), sections 6501 and 6511 shall not apply with respect to any return filed for purposes of subparagraph (A)(i) or any amount paid under subparagraph (A)(iii) or (B)(i).",
     "The adjustments to the tax attributes of any partner provided for in subparagraph (A)(ii) or (B)(ii) shall be binding with respect to the taxable year of the partner which includes the end of the reviewed year of the partnership and any taxable years for which any tax attribute is affected by such adjustment. Any failure to so treat any such tax attribute shall be treated for purposes of this title in the same manner as a failure to treat a partnership-related item in a manner which is consistent with the treatment of such item on the partnership return within the meaning of section 6222.",
     "In the case of any partnership any partner of which is a partnership, subparagraph (A) or (B) may apply with respect to any partner (hereafter in this subparagraph referred to as the “relevant partner”) in the chain of ownership of such partnerships if—",
     "such information as the Secretary may require is furnished to the Secretary for purposes of carrying out this paragraph with respect to such partnerships (including any information the Secretary may require with respect to any chain of ownership of the relevant partner), and",
     "to such extent as the Secretary may require, each partnership in the chain of ownership between the relevant partner and the audited partnership satisfies the requirements of subparagraph (A) or (B).",
     "For purposes of clause (i), an S corporation and its shareholders shall be treated in the same manner as a partnership and its partners.",
     "An administrative adjustment request under section 6227 and a partnership adjustment tracking report under section 6226(b)(4)(A) shall not be treated as a return for purposes of this paragraph.",
     "Such procedures shall provide for determining the imputed underpayment without regard to the portion of the adjustment that the partnership demonstrates is allocable to a partner that would not owe tax by reason of its status as a tax-exempt entity (as defined in section 168(h)(2)).",
     "Such procedures shall provide for taking into account a rate of tax lower than the rate of tax described in subsection (b)(1)(A) with respect to any portion of the adjustment that the partnership demonstrates is allocable to a partner which—",
     "is a C corporation, or",
     "in the case of a capital gain or qualified dividend, is an individual.",
     "In no event shall the lower rate determined under the preceding sentence be less than the highest rate in effect with respect to the income and taxpayer described in clause (i) or clause (ii), as the case may be. For purposes of clause (ii), an S corporation shall be treated as an individual.",
     "Except as provided in clause (ii), the portion of the imputed underpayment to which the lower rate applies with respect to a partner under subparagraph (A) shall be determined by reference to the partners’ distributive share of items to which the imputed underpayment relates.",
     "If the imputed underpayment is attributable to the adjustment of more than 1 item, and any partner’s distributive share of such items is not the same with respect to all such items, then the portion of the imputed underpayment to which the lower rate applies with respect to a partner under subparagraph (A) shall be determined by reference to the amount which would have been the partner’s distributive share of net gain or loss if the partnership had sold all of its assets at their fair market value as of the close of the reviewed year of the partnership.",
     "In the case of a publicly traded partnership (as defined in section 469(k)(2)), such procedures shall provide—",
     "for determining the imputed underpayment without regard to the portion of the adjustment that the partnership demonstrates is attributable to a net decrease in a specified passive activity loss which is allocable to a specified partner, and",
     "for the partnership to take such net decrease into account as an adjustment in the adjustment year with respect to the specified partners to which such net decrease relates.",
     "For purposes of this paragraph, the term “specified passive activity loss” means, with respect to any specified partner of such publicly traded partnership, the lesser of—",
     "the passive activity loss of such partner which is separately determined with respect to such partnership under section 469(k) with respect to such partner’s taxable year in which or with which the reviewed year of such partnership ends, or",
     "such passive activity loss so determined with respect to such partner’s taxable year in which or with which the adjustment year of such partnership ends.",
     "For purposes of this paragraph, the term “specified partner” means any person if such person—",
     "is a partner of the publicly traded partnership referred to in subparagraph (A),",
     "is described in section 469(a)(2), and",
     "has a specified passive activity loss with respect to such publicly traded partnership,",
     "with respect to each taxable year of such person which is during the period beginning with the taxable year of such person in which or with which the reviewed year of such publicly traded partnership ends and ending with the taxable year of such person in which or with which the adjustment year of such publicly traded partnership ends.",
     "The Secretary may by regulations or guidance provide for additional procedures to modify imputed underpayment amounts on the basis of such other factors as the Secretary determines are necessary or appropriate to carry out the purposes of this subsection.",
     "Anything required to be filed or submitted under this subsection shall be submitted to the Secretary not later than the close of the 270-day period beginning on the date on which the notice of a proposed partnership adjustment is mailed under section 6231 unless such period is extended with the consent of the Secretary.",
     "Any modification of the imputed underpayment amount under this subsection shall be made only upon approval of such modification by the Secretary.",
     "The Secretary shall establish procedures under which the adjustments described in subsection (a)(2) may be modified in such manner as the Secretary determines appropriate.",
     "For purposes of this subchapter—",
     "The term “reviewed year” means the partnership taxable year to which the item being adjusted relates.",
     "The term “adjustment year” means the partnership taxable year in which—",
     "in the case of an adjustment pursuant to the decision of a court in a proceeding brought under section 6234, such decision becomes final,",
     "in the case of an administrative adjustment request under section 6227, such administrative adjustment request is made, or",
     "in any other case, notice of the final partnership adjustment is mailed under section 6231."]
  -- US:6662
  | .ordinaryIRS =>
    ["If this section applies to any portion of an underpayment of tax required to be shown on a return, there shall be added to the tax an amount equal to 20 percent of the portion of the underpayment to which this section applies.",
     "This section shall apply to the portion of any underpayment which is attributable to 1 or more of the following:",
     "Negligence or disregard of rules or regulations.",
     "Any substantial understatement of income tax.",
     "Any substantial valuation misstatement under chapter 1.",
     "Any substantial overstatement of pension liabilities.",
     "Any substantial estate or gift tax valuation understatement.",
     "Any disallowance of claimed tax benefits by reason of a transaction lacking economic substance (within the meaning of section 7701( o )) or failing to meet the requirements of any similar rule of law.",
     "Any undisclosed foreign financial asset understatement.",
     "Any inconsistent estate basis.",
     "Any overstatement of the deduction provided in section 170(p).",
     "Any disallowance of a deduction by reason of section 170(h)(7).",
     "This section shall not apply to any portion of an underpayment on which a penalty is imposed under section 6663. Except as provided in paragraph (1) or (2)(B) of section 6662A(e), this section shall not apply to the portion of any underpayment which is attributable to a reportable transaction understatement on which a penalty is imposed under section 6662A.",
     "For purposes of this section, the term “negligence” includes any failure to make a reasonable attempt to comply with the provisions of this title, and the term “disregard” includes any careless, reckless, or intentional disregard.",
     "For purposes of this section, there is a substantial understatement of income tax for any taxable year if the amount of the understatement for the taxable year exceeds the greater of—",
     "10 percent of the tax required to be shown on the return for the taxable year, or",
     "$5,000.",
     "In the case of a corporation other than an S corporation or a personal holding company (as defined in section 542), there is a substantial understatement of income tax for any taxable year if the amount of the understatement for the taxable year exceeds the lesser of—",
     "10 percent of the tax required to be shown on the return for the taxable year (or, if greater, $10,000), or",
     "$10,000,000.",
     "In the case of any taxpayer who claims any deduction allowed under section 199A for the taxable year, subparagraph (A) shall be applied by substituting “5 percent” for “10 percent”.",
     "For purposes of paragraph (1), the term “understatement” means the excess of—",
     "the amount of the tax required to be shown on the return for the taxable year, over",
     "the amount of the tax imposed which is shown on the return, reduced by any rebate (within the meaning of section 6211(b)(2)).",
     "The excess under the preceding sentence shall be determined without regard to items to which section 6662A applies.",
     "The amount of the understatement under subparagraph (A) shall be reduced by that portion of the understatement which is attributable to—",
     "the tax treatment of any item by the taxpayer if there is or was substantial authority for such treatment, or",
     "any item if—",
     "the relevant facts affecting the item’s tax treatment are adequately disclosed in the return or in a statement attached to the return, and",
     "there is a reasonable basis for the tax treatment of such item by the taxpayer.",
     "For purposes of clause (ii)(II), in no event shall a corporation be treated as having a reasonable basis for its tax treatment of an item attributable to a multiple-party financing transaction if such treatment does not clearly reflect the income of the corporation.",
     "Subparagraph (B) shall not apply to any item attributable to a tax shelter.",
     "For purposes of clause (i), the term “tax shelter” means—",
     "a partnership or other entity,",
     "any investment plan or arrangement, or",
     "any other plan or arrangement,",
     "if a significant purpose of such partnership, entity, plan, or arrangement is the avoidance or evasion of Federal income tax.",
     "The Secretary may prescribe a list of positions which the Secretary believes do not meet 1 or more of the standards specified in paragraph (2)(B)(i), section 6664(d)(3), and section 6694(a)(1). Such list (and any revisions thereof) shall be published in the Federal Register or the Internal Revenue Bulletin.",
     "For purposes of this section, there is a substantial valuation misstatement under chapter 1 if—",
     "the value of any property (or the adjusted basis of any property) claimed on any return of tax imposed by chapter 1 is 150 percent or more of the amount determined to be the correct amount of such valuation or adjusted basis (as the case may be), or",
     "the price for any property or services (or for the use of property) claimed on any such return in connection with any transaction between persons described in section 482 is 200 percent or more (or 50 percent or less) of the amount determined under section 482 to be the correct amount of such price, or",
     "the net section 482 transfer price adjustment for the taxable year exceeds the lesser of $5,000,000 or 10 percent of the taxpayer’s gross receipts.",
     "No penalty shall be imposed by reason of subsection (b)(3) unless the portion of the underpayment for the taxable year attributable to substantial valuation misstatements under chapter 1 exceeds $5,000 ($10,000 in the case of a corporation other than an S corporation or a personal holding company (as defined in section 542)).",
     "For purposes of this subsection—",
     "The term “net section 482 transfer price adjustment” means, with respect to any taxable year, the net increase in taxable income for the taxable year (determined without regard to any amount carried to such taxable year from another taxable year) resulting from adjustments under section 482 in the price for any property or services (or for the use of property).",
     "For purposes of determining whether the threshold requirements of paragraph (1)(B)(ii) are met, the following shall be excluded:",
     "Any portion of the net increase in taxable income referred to in subparagraph (A) which is attributable to any redetermination of a price if—",
     "it is established that the taxpayer determined such price in accordance with a specific pricing method set forth in the regulations prescribed under section 482 and that the taxpayer’s use of such method was reasonable,",
     "the taxpayer has documentation (which was in existence as of the time of filing the return) which sets forth the determination of such price in accordance with such a method and which establishes that the use of such method was reasonable, and",
     "the taxpayer provides such documentation to the Secretary within 30 days of a request for such documentation.",
     "Any portion of the net increase in taxable income referred to in subparagraph (A) which is attributable to a redetermination of price where such price was not determined in accordance with such a specific pricing method if—",
     "the taxpayer establishes that none of such pricing methods was likely to result in a price that would clearly reflect income, the taxpayer used another pricing method to determine such price, and such other pricing method was likely to result in a price that would clearly reflect income,",
     "the taxpayer has documentation (which was in existence as of the time of filing the return) which sets forth the determination of such price in accordance with such other method and which establishes that the requirements of subclause (I) were satisfied, and",
     "the taxpayer provides such documentation to the Secretary within 30 days of request for such documentation.",
     "Any portion of such net increase which is attributable to any transaction solely between foreign corporations unless, in the case of any such corporations, the treatment of such transaction affects the determination of income from sources within the United States or taxable income effectively connected with the conduct of a trade or business within the United States.",
     "If the regular tax (as defined in section 55(c)) imposed by chapter 1 on the taxpayer is determined by reference to an amount other than taxable income, such amount shall be treated as the taxable income of such taxpayer for purposes of this paragraph.",
     "For purposes of section 6664(c) the taxpayer shall not be treated as having reasonable cause for any portion of an underpayment attributable to a net section 482 transfer price adjustment unless such taxpayer meets the requirements of clause (i), (ii), or (iii) of subparagraph (B) with respect to such portion.",
     "For purposes of this section, there is a substantial overstatement of pension liabilities if the actuarial determination of the liabilities taken into account for purposes of computing the deduction under paragraph (1) or (2) of section 404(a) is 200 percent or more of the amount determined to be the correct amount of such liabilities.",
     "No penalty shall be imposed by reason of subsection (b)(4) unless the portion of the underpayment for the taxable year attributable to substantial overstatements of pension liabilities exceeds $1,000.",
     "For purposes of this section, there is a substantial estate or gift tax valuation understatement if the value of any property claimed on any return of tax imposed by subtitle B is 65 percent or less of the amount determined to be the correct amount of such valuation.",
     "No penalty shall be imposed by reason of subsection (b)(5) unless the portion of the underpayment attributable to substantial estate or gift tax valuation understatements for the taxable period (or, in the case of the tax imposed by chapter 11, with respect to the estate of the decedent) exceeds $5,000.",
     "To the extent that a portion of the underpayment to which this section applies is attributable to one or more gross valuation misstatements, subsection (a) shall be applied with respect to such portion by substituting “40 percent” for “20 percent”.",
     "The term “gross valuation misstatements” means—",
     "any substantial valuation misstatement under chapter 1 as determined under subsection (e) by substituting—",
     "in paragraph (1)(A), “200 percent” for “150 percent”,",
     "in paragraph (1)(B)(i)—",
     "“400 percent” for “200 percent”, and",
     "“25 percent” for “50 percent”, and",
     "in paragraph (1)(B)(ii)—",
     "“$20,000,000” for “$5,000,000”, and",
     "“20 percent” for “10 percent”.",
     "any substantial overstatement of pension liabilities as determined under subsection (f) by substituting “400 percent” for “200 percent”,",
     "any substantial estate or gift tax valuation understatement as determined under subsection (g) by substituting “40 percent” for “65 percent”, and",
     "any disallowance of a deduction described in subsection (b)(10).",
     "In the case of any portion of an underpayment which is attributable to one or more nondisclosed noneconomic substance transactions, subsection (a) shall be applied with respect to such portion by substituting “40 percent” for “20 percent”.",
     "For purposes of this subsection, the term “nondisclosed noneconomic substance transaction” means any portion of a transaction described in subsection (b)(6) with respect to which the relevant facts affecting the tax treatment are not adequately disclosed in the return nor in a statement attached to the return.",
     "In no event shall any amendment or supplement to a return of tax be taken into account for purposes of this subsection if the amendment or supplement is filed after the earlier of the date the taxpayer is first contacted by the Secretary regarding the examination of the return or such other date as is specified by the Secretary.",
     "For purposes of this section, the term “undisclosed foreign financial asset understatement” means, for any taxable year, the portion of the understatement for such taxable year which is attributable to any transaction involving an undisclosed foreign financial asset.",
     "For purposes of this subsection, the term “undisclosed foreign financial asset” means, with respect to any taxable year, any asset with respect to which information was required to be provided under section 6038, 6038B, 6038D, 6046A, or 6048 for such taxable year but was not provided by the taxpayer as required under the provisions of those sections.",
     "In the case of any portion of an underpayment which is attributable to any undisclosed foreign financial asset understatement, subsection (a) shall be applied with respect to such portion by substituting “40 percent” for “20 percent”.",
     "For purposes of this section, the term “inconsistent estate basis” means any portion of an underpayment attributable to the failure to comply with section 1014(f).",
     "In the case of any portion of an underpayment which is attributable to one or more overstatements of the deduction provided in section 170(p), subsection (a) shall be applied with respect to such portion by substituting “50 percent” for “20 percent”.",
     "In the case of a taxpayer for which there is a disallowance of an applicable energy credit for any taxable year, for purposes of determining whether there is a substantial understatement of income tax for such taxable year, subsection (d)(1) shall be applied—",
     "in subparagraphs (A) and (B), by substituting “1 percent” for “10 percent” each place it appears, and",
     "without regard to subparagraph (C).",
     "For purposes of this subsection, the term “disallowance of an applicable energy credit” means the disallowance of a credit under section 45X, 45Y, or 48E by reason of overstating the material assistance cost ratio (as determined under section 7701(a)(52)) with respect to any qualified facility, energy storage technology, or facility which produces eligible components."]
  -- CA:19164@RTC19164.20243429
  | .ordinaryFTB =>
    ["(a) (1) (A) An accuracy-related penalty shall be imposed under this part and shall be determined in accordance with Section 6662 of the Internal Revenue Code, relating to imposition of accuracy-related penalty on underpayments, except as otherwise provided.",
     "(B) (i) Except for understatements relating to reportable transactions to which Section 19164.5 applies, in the case of any proposed deficiency assessment issued after the last date of the amnesty period specified in Chapter 9.1 (commencing with Section 19730) for any taxable year beginning prior to January 1, 2003, the penalty specified in Section 6662(a) of the Internal Revenue Code shall be computed by substituting “40 percent” for “20 percent.”",
     "(ii) Clause (i) shall not apply to any taxable year of a taxpayer beginning prior to January 1, 2003, if, as of the start date of the amnesty program period specified in Section 19731, the taxpayer is then under audit by the Franchise Tax Board, or the taxpayer has filed a protest under Section 19041, or the taxpayer has filed an appeal under Section 19045, or the taxpayer is engaged in settlement negotiations under Section 19442, or the taxpayer has a pending judicial proceeding in any court of this state or in any federal court relating to the tax liability of the taxpayer for that taxable year.",
     "(2) With respect to corporations, this subdivision shall apply to all of the following:",
     "(A) All taxable years beginning on or after January 1, 1990.",
     "(B) Any other taxable year for which an assessment is made after July 16, 1991.",
     "(C) For purposes of this section, references in Section 6662(e) of the Internal Revenue Code and the regulations thereunder, relating to treatment of an affiliated group that files a consolidated federal return, are modified to apply to those entities required to be included in a combined report under Section 25101 or 25110. For these purposes, entities included in a combined report pursuant to paragraph (4) or (6) of subdivision (a) of Section 25110 shall be considered only to the extent required to be included in the combined report.",
     "(3) Section 6662(d)(1)(B) of the Internal Revenue Code is modified to provide that in the case of a corporation, other than an “S” corporation, there is a substantial understatement of tax for any taxable year if the amount of the understatement for the taxable year exceeds the lesser of:",
     "(A) Ten percent of the tax required to be shown on the return for the taxable year (or, if greater, two thousand five hundred dollars ($2,500)).",
     "(B) Five million dollars ($5,000,000).",
     "(4) Section 6662(d)(2)(A) of the Internal Revenue Code is modified to additionally provide that the excess determined under Section 6662(d)(2)(A) of the Internal Revenue Code shall be determined without regard to items to which Section 19164.5 applies and without regard to items with respect to which a penalty is imposed by Section 19774.",
     "(5) The provisions of Sections 6662(e)(1) and 6662(h)(2) of the Internal Revenue Code shall apply to returns filed on or after January 1, 2010.",
     "(b) The amendments made by Section 605(a)(2) of Public Law 117-328 adding Sections 6662(b)(10) and 6662(h)(2)(D) to, and amending Section 6664(c)(2) of, the Internal Revenue Code, relating to application of accuracy-related penalties, shall apply to returns filed on or after January 1, 2024.",
     "(c) For purposes of Section 6662(d) of the Internal Revenue Code, Section 6664 of the Internal Revenue Code, Section 6694(a)(1) of the Internal Revenue Code, and this part, the Franchise Tax Board may prescribe a list of positions for which the Franchise Tax Board believes there is not substantial authority or there is no reasonable belief that the tax treatment is more likely than not the proper tax treatment. That list (and any revisions thereof) shall be published through the use of Franchise Tax Board Notices or other published positions. In addition, the “listed transactions” identified and published pursuant to the preceding sentence shall be published on the internet website of the Franchise Tax Board.",
     "(d) A fraud penalty shall be imposed under this part and shall be determined in accordance with Section 6663 of the Internal Revenue Code, relating to imposition of fraud penalty, except as otherwise provided.",
     "(e) (1) Section 6664 of the Internal Revenue Code, relating to definitions and special rules, shall apply, except as otherwise provided.",
     "(2) Section 6664(c)(3) of the Internal Revenue Code shall apply to returns filed on or after January 1, 2010.",
     "(3) Section 6664(c)(4) of the Internal Revenue Code shall apply to appraisals prepared with respect to returns or submissions filed on or after January 1, 2010.",
     "(f) Except for purposes of subdivision (e) of Section 19774, Section 6662(b)(6) of the Internal Revenue Code shall not apply.",
     "(g) Except for purposes of subdivision (e) of Section 19774, Section 6662(i) of the Internal Revenue Code, relating to increase in penalty in case of nondisclosed noneconomic substance transactions, shall not apply.",
     "(h) Section 6665 of the Internal Revenue Code, relating to applicable rules, shall apply, except as otherwise provided.",
     "(i) The amendments made to this section by Chapter 14 of the Statutes of 2011 shall apply to notices mailed on or after January 1, 2012."]
  -- CA:19164.1@RTC19164.1.20014101
  | .teacherCreditPeriod =>
    ["(a) Any understatement determined pursuant to subdivision (a) of Section 19164 (relating to the accuracy-related penalty) may not include amounts that are attributable to the credit allowed under Section 17052.2 (relating to the teacher retention tax credit).",
     "(b) This section applies only to tax credits claimed under Section 17052.2 for taxable years beginning on or after January 1, 2000, and before January 1, 2001."]
  -- CA:18633.5@RTC18633.5.20163483
  | .return568 =>
    ["(a) Every limited liability company that is classified as a partnership for California tax purposes that is doing business in this state, organized in this state, or registered with the Secretary of State shall file its return on or before the 15th day of the third month following the close of its taxable year, stating specifically the items of gross income and the deductions allowed by Part 10 (commencing with Section 17001). The return shall include the names, addresses, and taxpayer identification numbers of the persons, whether residents or nonresidents, who would be entitled to share in the net income if distributed and the amount of the distributive share of each person. The return shall contain or be verified by a written declaration that it is made under penalty of perjury, signed by one of the limited liability company members. In the case of a limited liability company not doing business in this state, and subject to the tax imposed by subdivision (b) of Section 17941, the Franchise Tax Board shall, for returns required to be filed on or after January 1, 1998, prescribe the manner and extent to which the information identified in this subdivision shall be included with the return required by this subdivision.",
     "(b) Each limited liability company required to file a return under subdivision (a) for any limited liability company taxable year shall, on or before the day on which the return for that taxable year was required to be filed, furnish to each person who holds an interest in that limited liability company at any time during that taxable year a copy of that information required to be shown on that return as may be required by forms and instructions prescribed by the Franchise Tax Board.",
     "(c) Any person who holds an interest in a limited liability company as a nominee for another person shall do both of the following:",
     "(1) Furnish to the limited liability company, in the manner prescribed by the Franchise Tax Board, the name, address, and taxpayer identification number of that person, and any other information for that taxable year as the Franchise Tax Board may prescribe by forms and instructions.",
     "(2) Furnish to that other person, in the manner prescribed by the Franchise Tax Board, the information provided by that limited liability company under subdivision (b).",
     "(d) The provisions of Section 6031(d) of the Internal Revenue Code, relating to the separate statement of items of unrelated business taxable income, shall apply.",
     "(e) (1) A limited liability company shall file with its return required under subdivision (a), in the form required by the Franchise Tax Board, the agreement of each nonresident member to file a return pursuant to Section 18501, to make timely payment of all taxes imposed on the member by this state with respect to the income of the limited liability company, and to be subject to personal jurisdiction in this state for purposes of the collection of income taxes, together with related interest and penalties, imposed on the member by this state with respect to the income of the limited liability company. If the limited liability company fails to timely file the agreements on behalf of each of its nonresident members, then the limited liability company shall, at the time set forth in subdivision (f), pay to this state on behalf of each nonresident member of whom an agreement has not been timely filed an amount equal to the highest marginal tax rate in effect under Section 17041, in the case of members that are individuals, estates, or trusts, and Section 23151, in the case of members that are corporations, multiplied by the amount of the member’s distributive share of the income source to the state reflected on the limited liability company’s return for the taxable period, reduced by the amount of tax previously withheld and paid by the limited liability company pursuant to Section 18662 and the regulations thereunder with respect to each nonresident member. A limited liability company shall be entitled to recover the payment made from the member on whose behalf the payment was made.",
     "(2) If a limited liability company fails to attach the agreement or to timely pay the payment required by paragraph (1), the payment shall be considered the tax of the limited liability company for purposes of the penalty prescribed by Section 19132 and interest prescribed by Section 19101 for failure to timely pay the tax. Payment of the penalty and interest imposed on the limited liability company for failure to timely pay the amount required by this subdivision shall extinguish the liability of a nonresident member for the penalty and interest for failure to make timely payment of all taxes imposed on that member by this state with respect to the income of the limited liability company.",
     "(3) No penalty or interest shall be imposed on the limited liability company under paragraph (2) if the nonresident member timely files and pays all taxes imposed on the member by this state with respect to the income of the limited liability company.",
     "(f) Any agreement of a nonresident member required to be filed pursuant to subdivision (e) shall be filed at either of the following times:",
     "(1) The time the annual return is required to be filed pursuant to this section for the first taxable period for which the limited liability company became subject to tax pursuant to Chapter 10.6 (commencing with Section 17941).",
     "(2) The time the annual return is required to be filed pursuant to this section for any taxable period in which the limited liability company had a nonresident member on whose behalf an agreement described in subdivision (e) has not been previously filed.",
     "(g) Any amount paid by the limited liability company to this state pursuant to paragraph (1) of subdivision (e) shall be considered to be a payment by the member on account of the income tax imposed by this state on the member for the taxable period.",
     "(h) Every limited liability company that is classified as a corporation for California tax purposes shall be subject to the requirement to file a tax return under the provisions of Part 10.2 (commencing with Section 18401) and the applicable taxes imposed by Part 11 (commencing with Section 23001).",
     "(i) (1) Every limited liability company doing business in this state, organized in this state, or registered with the Secretary of State, that is disregarded pursuant to Section 23038 shall file a return that includes information necessary to verify its liability under Sections 17941 and 17942, provides its sole owner’s name and taxpayer identification number, includes the consent of the owner to California tax jurisdiction, and includes other information necessary for the administration of this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001).",
     "(2) If the owner’s consent required under paragraph (1) is not included, the limited liability company shall pay on behalf of its owner an amount consistent with, and treated the same as, the amount to be paid under subdivision (e) by a limited liability company on behalf of a nonresident member for whom an agreement required by subdivision (e) is not attached to the return of the limited liability company.",
     "(3) (A) Except as provided in subparagraph (B), the return required under paragraph (1) shall be filed on or before the 15th day of the fourth month after the close of the taxable year of the owner subject to tax under Part 10 (commencing with Section 17001) or Chapter 2 (commencing with Section 23101) of Part 11.",
     "(B) In the event that the owner is an “S corporation,” a partnership, or a limited liability company classified as a partnership for California tax purposes, the return required under paragraph (1) shall be filed on or before the 15th day of the third month after the close of the taxable year.",
     "(4) For limited liability companies disregarded pursuant to Section 23038, “taxable year of the owner” shall be substituted for “taxable year” in Sections 17941 and 17942.",
     "(j) The amendments made by Chapter 264 of the Statutes of 2005 apply to taxable years beginning on or after January 1, 2005.",
     "(k) The amendments made to this section by the act adding this subdivision shall apply to returns for taxable years beginning on or after January 1, 2016."]
  -- US:6226
  | .pushToPartners =>
    ["If the partnership—",
     "not later than 45 days after the date of the notice of final partnership adjustment, elects the application of this section with respect to an imputed underpayment, and",
     "at such time and in such manner as the Secretary may provide, furnishes to each partner of the partnership for the reviewed year and to the Secretary a statement of the partner’s share of any adjustment to a partnership-related item (as determined in the notice of final partnership adjustment),",
     "section 6225 shall not apply with respect to such underpayment (and no assessment of tax, levy, or proceeding in any court for the collection of such underpayment shall be made against such partnership) and each such partner shall take such adjustment into account as provided in subsection (b). The election under paragraph (1) shall be made in such manner as the Secretary may provide and, once made, shall be revocable only with the consent of the Secretary.",
     "Except as provided in paragraph (4), each partner’s tax imposed by chapter 1 for the taxable year which includes the date the statement was furnished under subsection (a) shall be adjusted by the aggregate of the correction amounts determined under paragraph (2) for the taxable years referred to therein.",
     "The correction amounts determined under this paragraph are—",
     "in the case of the taxable year of the partner which includes the end of the reviewed year, the amount by which the tax imposed under chapter 1 would increase or decrease if the partner’s share of the adjustments described in subsection (a) were taken into account for such taxable year, and",
     "in the case of any taxable year after the taxable year referred to in subparagraph (A) and before the taxable year referred to in paragraph (1), the amount by which the tax imposed under chapter 1 would increase or decrease by reason of the adjustment to tax attributes under paragraph (3).",
     "Any tax attribute which would have been affected if the adjustments described in subsection (a) were taken into account for the taxable year referred to in paragraph (2)(A) shall—",
     "in the case of any taxable year referred to in paragraph (2)(B), be appropriately adjusted for purposes of applying such paragraph, and",
     "in the case of any subsequent taxable year, be appropriately adjusted.",
     "If a partner which receives a statement under subsection (a)(2) is a partnership or an S corporation, such partner shall, with respect to the partner’s share of the adjustment—",
     "file with the Secretary a partnership adjustment tracking report which includes such information as the Secretary may require, and",
     "furnish statements under rules similar to the rules of subsection (a)(2), or",
     "if no such statements are furnished, compute and pay an imputed underpayment under rules similar to the rules of section 6225 (other than paragraphs (2), (7), and (9) of subsection (c) thereof).",
     "For purposes of subparagraph (A), with respect to a partner’s share of the adjustment, the partnership adjustment tracking report shall be filed, and the imputed underpayment shall be paid or statements shall be furnished, not later than the due date for the return for the adjustment year of the audited partnership.",
     "In the case of a partnership which has elected the application of section 6221(b) with respect to the taxable year of the partnership which includes the end of the reviewed year of the audited partnership, this paragraph shall apply notwithstanding such election.",
     "For purposes of this paragraph, the term “audited partnership” means, with respect to any partner described in subparagraph (A), the partnership in the chain of ownership originally electing the application of this section.",
     "The Secretary shall prescribe such rules as may be necessary with respect to trusts which receive a statement under subsection (a)(2).",
     "Notwithstanding subsections (a) and (b), any penalties, additions to tax, or additional amount shall be determined as provided under section 6221 and the partners of the partnership for the reviewed year shall be liable for any such penalty, addition to tax, or additional amount.",
     "In the case of an imputed underpayment with respect to which the application of this section is elected, or which is described in subsection (b)(4)(A)(ii)(I), interest shall be determined—",
     "at the partner level,",
     "from the due date of the return for the taxable year to which the increase is attributable (determined by taking into account any increases attributable to a change in tax attributes for a taxable year under subsection (b)(2)), and",
     "at the underpayment rate under section 6621(a)(2), determined by substituting “5 percentage points” for “3 percentage points” in subparagraph (B) thereof.",
     "For the time period within which a partnership may file a petition for a readjustment, see section 6234(a)."]
  -- US:6227
  | .requestAdjustment =>
    ["A partnership may file a request for an administrative adjustment in the amount of one or more partnership-related items for any partnership taxable year.",
     "Any such adjustment under subsection (a) shall be determined and taken into account for the partnership taxable year in which the administrative adjustment request is filed—",
     "by the partnership under rules similar to the rules of section 6225 (other than paragraphs (2), (7), and (9) of subsection (c) thereof) for the partnership taxable year in which the administrative adjustment request is filed, or",
     "by the partnership and partners under rules similar to the rules of section 6226 (determined without regard to the substitution described in subsection (c)(2)(C) thereof).",
     "In the case of an adjustment that would not result in an imputed underpayment, paragraph (1) shall not apply and paragraph (2) shall apply with appropriate adjustments.",
     "A partnership may not file such a request more than 3 years after the later of—",
     "the date on which the partnership return for such year is filed, or",
     "the last day for filing the partnership return for such year (determined without regard to extensions).",
     "In no event may a partnership file such a request after a notice of an administrative proceeding with respect to the taxable year is mailed under section 6231.",
     "The Secretary shall issue regulations or other guidance which provide for the proper coordination of this section and section 905(c)."]
  -- US:22
  | .ageOrDisability =>
    ["In the case of a qualified individual, there shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to 15 percent of such individual’s section 22 amount for such taxable year.",
     "For purposes of this section, the term “qualified individual” means any individual—",
     "who has attained age 65 before the close of the taxable year, or",
     "who retired on disability before the close of the taxable year and who, when he retired, was permanently and totally disabled.",
     "For purposes of subsection (a)—",
     "An individual’s section 22 amount for the taxable year shall be the applicable initial amount determined under paragraph (2), reduced as provided in paragraph (3) and in subsection (d).",
     "Except as provided in subparagraph (B), the initial amount shall be—",
     "$5,000 in the case of a single individual, or a joint return where only one spouse is a qualified individual,",
     "$7,500 in the case of a joint return where both spouses are qualified individuals, or",
     "$3,750 in the case of a married individual filing a separate return.",
     "In the case of a qualified individual who has not attained age 65 before the close of the taxable year, except as provided in clause (ii), the initial amount shall not exceed the disability income for the taxable year.",
     "In the case of a joint return where both spouses are qualified individuals and at least one spouse has not attained age 65 before the close of the taxable year—",
     "if both spouses have not attained age 65 before the close of the taxable year, the initial amount shall not exceed the sum of such spouses’ disability income, or",
     "if one spouse has attained age 65 before the close of the taxable year, the initial amount shall not exceed the sum of $5,000 plus the disability income for the taxable year of the spouse who has not attained age 65 before the close of the taxable year.",
     "For purposes of this subparagraph, the term “disability income” means the aggregate amount includable in the gross income of the individual for the taxable year under section 72 or 105(a) to the extent such amount constitutes wages (or payments in lieu of wages) for the period during which the individual is absent from work on account of permanent and total disability.",
     "The reduction under this paragraph is an amount equal to the sum of the amounts received by the individual (or, in the case of a joint return, by either spouse) as a pension or annuity or as a disability benefit—",
     "which is excluded from gross income and payable under—",
     "title II of the Social Security Act,",
     "the Railroad Retirement Act of 1974, or",
     "a law administered by the Department of Veterans Affairs, or",
     "which is excluded from gross income under any provision of law not contained in this title.",
     "No reduction shall be made under clause (i)(III) for any amount described in section 104(a)(4).",
     "For purposes of subparagraph (A), any amount treated as a social security benefit under section 86(d)(3) shall be treated as a disability benefit received under title II of the Social Security Act.",
     "If the adjusted gross income of the taxpayer exceeds—",
     "$7,500 in the case of a single individual,",
     "$10,000 in the case of a joint return, or",
     "$5,000 in the case of a married individual filing a separate return,",
     "the section 22 amount shall be reduced by one-half of the excess of the adjusted gross income over $7,500, $10,000, or $5,000, as the case may be.",
     "For purposes of this section—",
     "Except in the case of a husband and wife who live apart at all times during the taxable year, if the taxpayer is married at the close of the taxable year, the credit provided by this section shall be allowed only if the taxpayer and his spouse file a joint return for the taxable year.",
     "Marital status shall be determined under section 7703.",
     "An individual is permanently and totally disabled if he is unable to engage in any substantial gainful activity by reason of any medically determinable physical or mental impairment which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. An individual shall not be considered to be permanently and totally disabled unless he furnishes proof of the existence thereof in such form and manner, and at such times, as the Secretary may require.",
     "No credit shall be allowed under this section to any nonresident alien."]
  -- US:6707A
  | .missing8886 =>
    ["Any person who fails to include on any return or statement any information with respect to a reportable transaction which is required under section 6011 to be included with such return or statement shall pay a penalty in the amount determined under subsection (b).",
     "Except as otherwise provided in this subsection, the amount of the penalty under subsection (a) with respect to any reportable transaction shall be 75 percent of the decrease in tax shown on the return as a result of such transaction (or which would have resulted from such transaction if such transaction were respected for Federal tax purposes).",
     "The amount of the penalty under subsection (a) with respect to any reportable transaction shall not exceed—",
     "in the case of a listed transaction, $200,000 ($100,000 in the case of a natural person), or",
     "in the case of any other reportable transaction, $50,000 ($10,000 in the case of a natural person).",
     "The amount of the penalty under subsection (a) with respect to any transaction shall not be less than $10,000 ($5,000 in the case of a natural person).",
     "For purposes of this section:",
     "The term “reportable transaction” means any transaction with respect to which information is required to be included with a return or statement because, as determined under regulations prescribed under section 6011, such transaction is of a type which the Secretary determines as having a potential for tax avoidance or evasion.",
     "The term “listed transaction” means a reportable transaction which is the same as, or substantially similar to, a transaction specifically identified by the Secretary as a tax avoidance transaction for purposes of section 6011.",
     "The Commissioner of Internal Revenue may rescind all or any portion of any penalty imposed by this section with respect to any violation if—",
     "the violation is with respect to a reportable transaction other than a listed transaction, and",
     "rescinding the penalty would promote compliance with the requirements of this title and effective tax administration.",
     "Notwithstanding any other provision of law, any determination under this subsection may not be reviewed in any judicial proceeding.",
     "If a penalty is rescinded under paragraph (1), the Commissioner shall place in the file in the Office of the Commissioner the opinion of the Commissioner with respect to the determination, including—",
     "a statement of the facts and circumstances relating to the violation,",
     "the reasons for the rescission, and",
     "the amount of the penalty rescinded.",
     "In the case of a person—",
     "which is required to file periodic reports under section 13 or 15(d) of the Securities Exchange Act of 1934 or is required to be consolidated with another person for purposes of such reports, and",
     "which—",
     "is required to pay a penalty under this section with respect to a listed transaction,",
     "is required to pay a penalty under section 6662A with respect to any reportable transaction at a rate prescribed under section 6662A(c), or",
     "is required to pay a penalty under section 6662(h) with respect to any reportable transaction and would (but for section 6662A(e)(2)(B)) have been subject to penalty under section 6662A at a rate prescribed under section 6662A(c),",
     "the requirement to pay such penalty shall be disclosed in such reports filed by such person for such periods as the Secretary shall specify. Failure to make a disclosure in accordance with the preceding sentence shall be treated as a failure to which the penalty under subsection (b)(2) applies.",
     "The penalty imposed by this section shall be in addition to any other penalty imposed by this title."]
  -- CA:19772@RTC19772.201686288
  | .missingFTB =>
    ["(a) Section 6707A of the Internal Revenue Code, relating to penalty for failure to include reportable transaction information with a return, shall apply, except as otherwise provided.",
     "(b) (1) Section 6707A(b)(1) of the Internal Revenue Code, relating to amount of penalty, is modified by substituting the phrase “or which would have resulted from such transaction if such transaction were respected for state tax purposes” for the phrase “or which would have resulted from such transaction if such transaction were respected for Federal tax purposes.”",
     "(2) The penalty amounts in Section 6707A(b)(2)(A) of the Internal Revenue Code are modified by substituting “$30,000 ($15,000” for “$200,000 ($100,000.”",
     "(3) The penalty amounts in Section 6707A(b)(2)(B) of the Internal Revenue Code are modified by substituting “$15,000 ($5,000” for “$50,000 ($10,000.”",
     "(4) The penalty amounts in Section 6707A(b)(3) of the Internal Revenue Code, relating to minimum penalty, are modified by substituting “$2,500 ($1,250” for “$10,000 ($5,000.”",
     "(c) (1) Section 6707A(c)(1) of the Internal Revenue Code, relating to reportable transaction, is modified to include reportable transactions within the meaning of paragraph (3) of subdivision (a) of Section 18407.",
     "(2) Section 6707A(c)(2) of the Internal Revenue Code, relating to listed transaction, is modified to include listed transactions within the meaning of paragraph (4) of subdivision (a) of Section 18407.",
     "(d) The penalty under this section only applies to taxpayers with taxable income greater than two hundred thousand dollars ($200,000).",
     "(e) Section 6707A(e) of the Internal Revenue Code, relating to a penalty reported to the Securities and Exchange Commission, does not apply.",
     "(f) Section 6707A(d) of the Internal Revenue Code, relating to authority to rescind penalty, does not apply, and in lieu thereof, the following apply:",
     "(1) The Chief Counsel of the Franchise Tax Board may rescind all or any portion of any penalty imposed by this section with respect to any violation if all of the following apply:",
     "(A) The violation is with respect to a reportable transaction other than a listed transaction.",
     "(B) The person on whom the penalty is imposed has a history of complying with the requirements of this part and Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(C) It is shown that the violation is due to an unintentional mistake of fact.",
     "(D) Imposing the penalty would be against equity and good conscience.",
     "(E) Rescinding the penalty would promote compliance with the requirements of this part and Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) and effective tax administration.",
     "(2) The exercise of authority under paragraph (1) shall be at the sole discretion of the Chief Counsel of the Franchise Tax Board and may not be delegated.",
     "(3) Notwithstanding any other law or rule of law, any determination under this subdivision may not be reviewed in any administrative or judicial proceeding.",
     "(g) Article 3 (commencing with Section 19031) of Chapter 4, relating to deficiency assessments, does not apply with respect to the assessment or collection of any penalty imposed under this section.",
     "(h) The penalty imposed by this section is in addition to any penalty imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part.",
     "(i) The amendments made to this section by Section 25 of Chapter 359 of the Statutes of 2015 apply to penalties assessed on or after January 1, 2016."]
  -- US:6698
  | .partnershipMonths =>
    ["In addition to the penalty imposed by section 7203 (relating to willful failure to file return, supply information, or pay tax), if any partnership required to file a return under section 6031, or a partnership adjustment tracking report under section 6226(b)(4)(A), for any taxable year—",
     "fails to file such return, or such report, at the time prescribed therefor (determined with regard to any extension of time for filing), or",
     "files a return or a report which fails to show the information required under section 6031 or 6226(b)(4)(A), respectively,",
     "such partnership shall be liable for a penalty determined under subsection (b) for each month (or fraction thereof) during which such failure continues (but not to exceed 12 months), unless it is shown that such failure is due to reasonable cause.",
     "For purposes of subsection (a), the amount determined under this subsection for any month is the product of—",
     "$195, multiplied by",
     "the number of persons who were partners in the partnership during any part of the taxable year.",
     "The penalty imposed by subsection (a) shall be assessed against the partnership.",
     "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply in respect of the assessment or collection of any penalty imposed by subsection (a).",
     "In the case of any return required to be filed in a calendar year beginning after 2014, the $195 dollar amount under subsection (b)(1) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2013” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any amount adjusted under paragraph (1) is not a multiple of $5, such amount shall be rounded to the next lowest multiple of $5."]
  -- US:6699
  | .shareholderMonths =>
    ["In addition to the penalty imposed by section 7203 (relating to willful failure to file return, supply information, or pay tax), if any S corporation required to file a return under section 6037 for any taxable year—",
     "fails to file such return at the time prescribed therefor (determined with regard to any extension of time for filing), or",
     "files a return which fails to show the information required under section 6037,",
     "such S corporation shall be liable for a penalty determined under subsection (b) for each month (or fraction thereof) during which such failure continues (but not to exceed 12 months), unless it is shown that such failure is due to reasonable cause.",
     "For purposes of subsection (a), the amount determined under this subsection for any month is the product of—",
     "$195, multiplied by",
     "the number of persons who were shareholders in the S corporation during any part of the taxable year.",
     "The penalty imposed by subsection (a) shall be assessed against the S corporation.",
     "Subchapter B of chapter 63 (relating to deficiency procedures for income, estate, gift, and certain excise taxes) shall not apply in respect of the assessment or collection of any penalty imposed by subsection (a).",
     "In the case of any return required to be filed in a calendar year beginning after 2014, the $195 dollar amount under subsection (b)(1) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for the calendar year determined by substituting “calendar year 2013” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any amount adjusted under paragraph (1) is not a multiple of $5, such amount shall be rounded to the next lowest multiple of $5."]
  -- CA:19172@RTC19172.20101448
  | .statePartnerMonths =>
    ["(a) In addition to the penalty imposed by Section 19706 (relating to willful failure to file return, supply information, or pay tax), if any partnership required to file a return under Section 18633 or 18633.5 for any taxable year does either of the following:",
     "(1) Fails to file the return at the time prescribed therefor (determined with regard to any extension of time for filing).",
     "(2) Files a return which fails to show the information required under Section 18633 or 18633.5, that partnership shall be liable for a penalty determined under subdivision (b) for each month (or fraction thereof) during which that failure continues (but not to exceed 12 months), unless it is shown that the failure is due to reasonable cause.",
     "(b) For purposes of subdivision (a), the amount determined under this subdivision for any month is the product of the following:",
     "(1) Eighteen dollars ($18), multiplied by",
     "(2) The number of persons who were partners in the partnership during any part of the taxable year.",
     "(c) The penalty imposed by subdivision (a) shall be assessed against the partnership.",
     "(d) Article 3 (commencing with Section 19031) of this chapter (relating to deficiency assessments) shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a).",
     "(e) The amendments made to this section by the act adding this subdivision shall apply to returns required to be filed after the effective date of the act adding this subdivision."]
  -- CA:19172.5@RTC19172.5.20101449
  | .stateHolderMonths =>
    ["(a) In addition to the penalty imposed by Section 19706, if any “S” corporation required to file a return under Section 18601 for any taxable year fails to file the return at the time prescribed therefor (determined with regard to any extension of time for filing), or files a return that fails to show the information required under Section 18601, then that “S” corporation shall be liable for a penalty determined under subdivision (b) for each month (or fraction thereof) during which that failure continues (but not to exceed 12 months), unless that failure is due to reasonable cause.",
     "(b) (1) For purposes of subdivision (a), the amount determined under this subdivision for any month is the product of the following:",
     "(2) Eighteen dollars ($18), multiplied by the number of persons who were shareholders in the “S” corporation during any part of the taxable year.",
     "(c) The penalty imposed by subdivision (a) shall be assessed against the “S” corporation.",
     "(d) Article 3 (commencing with Section 19031), relating to deficiency assessments, shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a).",
     "(e) This section shall apply to returns required to be filed after the effective date of the act adding this section."]
  -- US:6031
  | .statements6031 =>
    ["Every partnership (as defined in section 761(a)) shall make a return for each taxable year, stating specifically the items of its gross income and the deductions allowable by subtitle A, and such other information, for the purpose of carrying out the provisions of subtitle A as the Secretary may by forms and regulations prescribe, and shall include in the return the names and addresses of the individuals who would be entitled to share in the taxable income if distributed and the amount of the distributive share of each individual.",
     "Each partnership required to file a return under subsection (a) for any partnership taxable year shall (on or before the day on which the return for such taxable year was required to be filed) furnish to each person who is a partner or who holds an interest in such partnership as a nominee for another person at any time during such taxable year a copy of such information required to be shown on such return as may be required by regulations. Information required to be furnished by the partnership under this subsection may not be amended after the due date of the return under subsection (a) to which such information relates, except—",
     "in the case of a partnership which has elected the application of section 6221(b) for the taxable year,",
     "as provided in the procedures under section 6225(c),",
     "with respect to statements under section 6226, or",
     "as otherwise provided by the Secretary.",
     "Any person who holds an interest in a partnership as a nominee for another person—",
     "shall furnish to the partnership, in the manner prescribed by the Secretary, the name and address of such other person, and any other information for such taxable year as the Secretary may by form and regulation prescribe, and",
     "shall furnish in the manner prescribed by the Secretary such other person the information provided by such partnership under subsection (b).",
     "In the case of any partnership regularly carrying on a trade or business (within the meaning of section 512(c)(1)), the information required under subsection (b) to be furnished to its partners shall include such information as is necessary to enable each partner to compute its distributive share of partnership income or loss from such trade or business in accordance with section 512(a)(1), but without regard to the modifications described in paragraphs (8) through (15) of section 512(b).",
     "Except as provided in paragraph (2), the preceding provisions of this section shall not apply to a foreign partnership.",
     "Except as provided in regulations prescribed by the Secretary, this section shall apply to a foreign partnership for any taxable year if for such year, such partnership has—",
     "gross income derived from sources within the United States, or",
     "gross income which is effectively connected with the conduct of a trade or business within the United States.",
     "The Secretary may provide simplified filing procedures for foreign partnerships to which this section applies.",
     "In the case of any electing investment partnership (as defined in section 743(e)(6)), 1 1 See References in Text note below. the information required under subsection (b) to be furnished to any partner to whom section 743(e)(2) applies shall include such information as is necessary to enable the partner to compute the amount of losses disallowed under section 743(e)."]
  -- CA:18633@RTC18633.20163482
  | .distribute565 =>
    ["(a) (1) Every partnership, on or before the 15th day of the third month following the close of its taxable year, shall make a return for that taxable year, stating specifically the items of gross income and the deductions allowed by Part 10 (commencing with Section 17001). Except as otherwise provided in Section 18621.5, the return shall include the names, addresses, and taxpayer identification numbers of the persons, whether residents or nonresidents, who would be entitled to share in the net income if distributed and the amount of the distributive share of each person. The return shall contain or be verified by a written declaration that it is made under penalty of perjury, signed by one of the partners.",
     "(2) In addition to returns required by paragraph (1), every limited partnership subject to the tax imposed by subdivision (b) of Section 17935, on or before the 15th day of the third month following the close of its taxable year, shall make a return for that taxable year, containing the information identified in paragraph (1). In the case of a limited partnership not doing business in this state, the Franchise Tax Board shall prescribe the manner and extent to which the information identified in paragraph (1) shall be included with the return required by this paragraph.",
     "(b) Each partnership required to file a return under subdivision (a) for any taxable year shall (on or before the day on which the return for that taxable year was required to be filed) furnish to each person who is a partner or who holds an interest in that partnership as a nominee for another person at any time during that taxable year a copy of the information required to be shown on that return as may be required by regulations.",
     "(c) Any person who holds an interest in a partnership as a nominee for another person shall do both of the following:",
     "(1) Furnish to the partnership, in the manner prescribed by the Franchise Tax Board, the name, address, and taxpayer identification number of that other person, and any other information for that taxable year as the Franchise Tax Board may by form and regulation prescribe.",
     "(2) Furnish to that other person, in the manner prescribed by the Franchise Tax Board, the information provided by that partnership under subdivision (b).",
     "(d) The provisions of Section 6031(d) of the Internal Revenue Code, relating to the separate statement of items of unrelated business taxable income, shall apply.",
     "(e) The provisions of Section 6031(f) of the Internal Revenue Code, relating to electing investment partnerships, shall apply, except as otherwise provided.",
     "(f) The amendments made to this section by the act adding this subdivision shall apply to returns for taxable years beginning on or after January 1, 2016."]
  -- US:6221
  | .centralized =>
    ["Any adjustment to a partnership-related item shall be determined, and any tax attributable thereto shall be assessed and collected, and the applicability of any penalty, addition to tax, or additional amount which relates to an adjustment to any such item shall be determined, at the partnership level, except to the extent otherwise provided in this subchapter.",
     "This subchapter shall not apply with respect to any partnership for any taxable year if—",
     "the partnership elects the application of this subsection for such taxable year,",
     "for such taxable year the partnership is required to furnish 100 or fewer statements under section 6031(b) with respect to its partners,",
     "each of the partners of such partnership is an individual, a C corporation, any foreign entity that would be treated as a C corporation were it domestic, an S corporation, or an estate of a deceased partner,",
     "the election—",
     "is made with a timely filed return for such taxable year, and",
     "includes (in the manner prescribed by the Secretary) a disclosure of the name and taxpayer identification number of each partner of such partnership, and",
     "the partnership notifies each such partner of such election in the manner prescribed by the Secretary.",
     "In the case of a partner that is an S corporation—",
     "the partnership shall only be treated as meeting the requirements of paragraph (1)(C) with respect to such partner if such partnership includes (in the manner prescribed by the Secretary) a disclosure of the name and taxpayer identification number of each person with respect to whom such S corporation is required to furnish a statement under section 6037(b) for the taxable year of the S corporation ending with or within the partnership taxable year for which the application of this subsection is elected, and",
     "the statements such S corporation is required to so furnish shall be treated as statements furnished by the partnership for purposes of paragraph (1)(B).",
     "For purposes of paragraph (1)(D)(ii), the Secretary may provide for alternative identification of any foreign partners.",
     "The Secretary may by regulation or other guidance prescribe rules similar to the rules of subparagraph (A) with respect to any partners not described in such subparagraph or paragraph (1)(C)."]
  -- US:6222
  | .partnerK1 =>
    ["A partner shall, on the partner’s return, treat any partnership-related item in a manner which is consistent with the treatment of such item on the partnership return.",
     "Any underpayment of tax by a partner by reason of failing to comply with the requirements of subsection (a) shall be assessed and collected in the same manner as if such underpayment were on account of a mathematical or clerical error appearing on the partner’s return. Paragraph (2) of section 6213(b) shall not apply to any assessment of an underpayment referred to in the preceding sentence.",
     "In the case of any item referred to in subsection (a), if—",
     "the partnership has filed a return but the partner’s treatment on the partner’s return is (or may be) inconsistent with the treatment of the item on the partnership return, or",
     "the partnership has not filed a return, and",
     "the partner files with the Secretary a statement identifying the inconsistency,",
     "subsections (a) and (b) shall not apply to such item.",
     "A partner shall be treated as having complied with subparagraph (B) of paragraph (1) with respect to an item if the partner—",
     "demonstrates to the satisfaction of the Secretary that the treatment of the item on the partner’s return is consistent with the treatment of the item on the statement furnished to the partner by the partnership, and",
     "elects to have this paragraph apply with respect to that item.",
     "Any final decision with respect to an inconsistent position identified under subsection (c) in a proceeding to which the partnership is not a party shall not be binding on the partnership.",
     "For addition to tax in the case of a partner’s disregard of the requirements of this section, see part II of subchapter A of chapter 68."]
  -- US:6223
  | .soleVoice =>
    ["Each partnership shall designate (in the manner prescribed by the Secretary) a partner (or other person) with a substantial presence in the United States as the partnership representative who shall have the sole authority to act on behalf of the partnership under this subchapter. In any case in which such a designation is not in effect, the Secretary may select any person as the partnership representative.",
     "A partnership and all partners of such partnership shall be bound—",
     "by actions taken under this subchapter by the partnership, and",
     "by any final decision in a proceeding brought under this subchapter with respect to the partnership."]
  -- US:6662A
  | .reportableShortUS =>
    ["If a taxpayer has a reportable transaction understatement for any taxable year, there shall be added to the tax an amount equal to 20 percent of the amount of such understatement.",
     "For purposes of this section—",
     "The term “reportable transaction understatement” means the sum of—",
     "the product of—",
     "the amount of the increase (if any) in taxable income which results from a difference between the proper tax treatment of an item to which this section applies and the taxpayer’s treatment of such item (as shown on the taxpayer’s return of tax), and",
     "the highest rate of tax imposed by section 1 (section 11 in the case of a taxpayer which is a corporation), and",
     "the amount of the decrease (if any) in the aggregate amount of credits determined under subtitle A which results from a difference between the taxpayer’s treatment of an item to which this section applies (as shown on the taxpayer’s return of tax) and the proper tax treatment of such item.",
     "For purposes of subparagraph (A), any reduction of the excess of deductions allowed for the taxable year over gross income for such year, and any reduction in the amount of capital losses which would (without regard to section 1211) be allowed for such year, shall be treated as an increase in taxable income.",
     "This section shall apply to any item which is attributable to—",
     "any listed transaction, and",
     "any reportable transaction (other than a listed transaction) if a significant purpose of such transaction is the avoidance or evasion of Federal income tax.",
     "Subsection (a) shall be applied by substituting “30 percent” for “20 percent” with respect to the portion of any reportable transaction understatement with respect to which the requirement of section 6664(d)(3)(A) is not met.",
     "For purposes of this section, the terms “reportable transaction” and “listed transaction” have the respective meanings given to such terms by section 6707A(c).",
     "In the case of an understatement (as defined in section 6662(d)(2))—",
     "the amount of such understatement (determined without regard to this paragraph) shall be increased by the aggregate amount of reportable transaction understatements for purposes of determining whether such understatement is a substantial understatement under section 6662(d)(1), and",
     "the addition to tax under section 6662(a) shall apply only to the excess of the amount of the substantial understatement (if any) after the application of subparagraph (A) over the aggregate amount of reportable transaction understatements.",
     "This section shall not apply to any portion of an understatement on which a penalty is imposed under section 6663.",
     "This section shall not apply to any portion of an understatement on which a penalty is imposed under section 6662 if the rate of the penalty is determined under subsections (h) or (i) of section 6662.",
     "Except as provided in regulations, in no event shall any tax treatment included with an amendment or supplement to a return of tax be taken into account in determining the amount of any reportable transaction understatement if the amendment or supplement is filed after the earlier of the date the taxpayer is first contacted by the Secretary regarding the examination of the return or such other date as is specified by the Secretary."]
  -- CA:19164.5@RTC19164.5.200569147.2
  | .reportableShortCA =>
    ["(a) A reportable transaction accuracy-related penalty shall be imposed under this part and shall be determined in accordance with Section 6662A of the Internal Revenue Code, relating to the imposition of an accuracy-related penalty on understatements with respect to reportable transactions, except as otherwise provided.",
     "(b) (1) The reportable transaction understatement, as determined under Section 6662A(b) of the Internal Revenue Code, is modified to not include amounts to which the penalty of Section 19774 is imposed.",
     "(2) Section 6662A(b)(1)(A)(ii) of the Internal Revenue Code is modified to substitute the phrase “Sections 17041, 23151, 23181, or 23501” for “section 1 (section 11 in the case of a taxpayer which is a corporation).”",
     "(3) Section 6662A(b)(1)(B) of the Internal Revenue Code is modified to substitute the phrase “Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)” for “subtitle A.”",
     "(4) Section 6662A(b)(2)(B) of the Internal Revenue Code is modified to substitute the phrase “income or franchise tax” for “Federal income tax.”",
     "(5) Section 6662A(e)(1) of the Internal Revenue Code is modified to additionally provide that the amount of the understatement is increased by noneconomic transaction understatements, as defined in Section 19774.",
     "(c) Section 6662A(e)(2) of the Internal Revenue Code is modified to additionally provide that Section 6662A of the Internal Revenue Code does not apply to amounts to which a penalty is imposed under Section 19774.",
     "(d) The provisions of subdivision (f) of Section 19772, relating to the rescission of the penalty by the Chief Counsel, shall apply to any penalty imposed by this section."]
  -- CA:19774@RTC19774.20111423
  | .lacksSubstance =>
    ["(a) If a taxpayer has a noneconomic substance transaction understatement for any taxable year, there shall be added to the tax an amount equal to 40 percent of the amount of that understatement.",
     "(b) (1) Subdivision (a) shall be applied by substituting “20 percent” for “40 percent” with respect to the portion of any noneconomic substance transaction understatement with respect to which the relevant facts affecting the tax treatment of the item are adequately disclosed in the return or a statement attached to the return.",
     "(2) For taxable years beginning before January 1, 2003, “adequately disclosed” includes the disclosure of the tax shelter identification number on the taxpayer’s return as required by subdivision (c) of Section 18628, as applicable for the year in which the transaction was entered into.",
     "(c) For purposes of this section:",
     "(1) The term “noneconomic substance transaction understatement” means any amount which would be an understatement under Section 6662A(b) of the Internal Revenue Code, as modified by subdivision (b) of Section 19164.5 if Section 6662A(b) of the Internal Revenue Code were applied by taking into account items attributable to noneconomic substance transactions rather than items to which Section 6662A(b) applies.",
     "(2) A “noneconomic substance transaction” includes:",
     "(A) The disallowance of any loss, deduction or credit, or addition to income attributable to a determination that the disallowance or addition is attributable to a transaction or arrangement that lacks economic substance including a transaction or arrangement in which an entity is disregarded as lacking economic substance. A transaction shall be treated as lacking economic substance if the taxpayer does not have a valid nontax California business purpose for entering into the transaction.",
     "(B) Any disallowance of claimed tax benefits by reason of a transaction lacking economic substance, within the meaning of Section 7701(o) of the Internal Revenue Code, relating to clarification of economic substance doctrine, as added by Section 1409(a) of the Health Care and Education Reconciliation Act of 2010 (Public Law 111-152), except as otherwise provided.",
     "(i) For purposes of this subparagraph, the phrase “apart from state income tax effects” shall be substituted for the phrase “apart from Federal income tax effects” in each place it appears in Section 7701(o)(1) of the Internal Revenue Code.",
     "(ii) For purposes of this subparagraph, the phrase “any federal or local income tax effect which is related to a state income tax effect shall be treated in the same manner as a state income tax effect” is substituted for the phrase “any State or local income tax effect which is related to a Federal income tax effect shall be treated in the same manner as a Federal income tax effect” in Section 7701(o)(3) of the Internal Revenue Code.",
     "(d) (1) If the notice of proposed assessment of additional tax has been sent with respect to a penalty to which this section applies, only the Chief Counsel of the Franchise Tax Board may compromise all or any portion of that penalty.",
     "(2) The exercise of authority under paragraph (1) shall be at the sole discretion of the Chief Counsel of the Franchise Tax Board and may not be delegated.",
     "(3) Notwithstanding any other law or rule of law, any determination under this subdivision may not be reviewed in any administrative or judicial proceeding.",
     "(e) Notwithstanding anything to the contrary in this section, if a penalty has been assessed for federal income tax purposes pursuant to Section 6662(b)(6) of the Internal Revenue Code, as added by Section 1409(b) of the Health Care and Education Reconciliation Act of 2010 (Public Law 111-152), on an underpayment attributable to the disallowance of claimed tax benefits by reason of a transaction lacking economic substance, then a penalty shall be imposed under this section for that portion of an understatement attributable to that transaction, and shall not be abated unless the taxpayer can establish that the imposition of the federal penalty under Section 6662 of the Internal Revenue Code for an underpayment attributable to that transaction was clearly erroneous.",
     "(f) The amendments made to this section by the act adding this subdivision shall apply to notices mailed on or after the effective date of the act adding this subdivision."]
  -- US:6664
  | .reasonableDefense =>
    ["For purposes of this part, the term “underpayment” means the amount by which any tax imposed by this title exceeds the excess of—",
     "the sum of—",
     "the amount shown as the tax by the taxpayer on his return, plus",
     "amounts not so shown previously assessed (or collected without assessment), over",
     "the amount of rebates made.",
     "For purposes of paragraph (2), the term “rebate” means so much of an abatement, credit, refund, or other repayment, as was made on the ground that the tax imposed was less than the excess of the amount specified in paragraph (1) over the rebates previously made. A rule similar to the rule of section 6211(b)(4) shall apply for purposes of this subsection.",
     "The penalties provided in this part shall apply only in cases where a return of tax is filed (other than a return prepared by the Secretary under the authority of section 6020(b)).",
     "No penalty shall be imposed under section 6662 or 6663 with respect to any portion of an underpayment if it is shown that there was a reasonable cause for such portion and that the taxpayer acted in good faith with respect to such portion.",
     "Paragraph (1) shall not apply to any portion of an underpayment which is attributable to one or more transactions described in section 6662(b)(6) or to any disallowance of a deduction described in section 6662(b)(10).",
     "In the case of any underpayment attributable to a substantial or gross valuation overstatement under chapter 1 with respect to charitable deduction property, paragraph (1) shall not apply. The preceding sentence shall not apply to a substantial valuation overstatement under chapter 1 if—",
     "the claimed value of the property was based on a qualified appraisal made by a qualified appraiser, and",
     "in addition to obtaining such appraisal, the taxpayer made a good faith investigation of the value of the contributed property.",
     "For purposes of this subsection—",
     "The term “charitable deduction property” means any property contributed by the taxpayer in a contribution for which a deduction was claimed under section 170. For purposes of paragraph (3), such term shall not include any securities for which (as of the date of the contribution) market quotations are readily available on an established securities market.",
     "The term “qualified appraisal” has the meaning given such term by section 170(f)(11)(E)(i).",
     "The term “qualified appraiser” has the meaning given such term by section 170(f)(11)(E)(ii).",
     "No penalty shall be imposed under section 6662A with respect to any portion of a reportable transaction understatement if it is shown that there was a reasonable cause for such portion and that the taxpayer acted in good faith with respect to such portion.",
     "Paragraph (1) shall not apply to any portion of a reportable transaction understatement which is attributable to one or more transactions described in section 6662(b)(6).",
     "Paragraph (1) shall not apply to any reportable transaction understatement unless—",
     "the relevant facts affecting the tax treatment of the item are adequately disclosed in accordance with the regulations prescribed under section 6011,",
     "there is or was substantial authority for such treatment, and",
     "the taxpayer reasonably believed that such treatment was more likely than not the proper treatment.",
     "A taxpayer failing to adequately disclose in accordance with section 6011 shall be treated as meeting the requirements of subparagraph (A) if the penalty for such failure was rescinded under section 6707A(d).",
     "For purposes of paragraph (3)(C)—",
     "A taxpayer shall be treated as having a reasonable belief with respect to the tax treatment of an item only if such belief—",
     "is based on the facts and law that exist at the time the return of tax which includes such tax treatment is filed, and",
     "relates solely to the taxpayer’s chances of success on the merits of such treatment and does not take into account the possibility that a return will not be audited, such treatment will not be raised on audit, or such treatment will be resolved through settlement if it is raised.",
     "An opinion of a tax advisor may not be relied upon to establish the reasonable belief of a taxpayer if—",
     "the tax advisor is described in clause (ii), or",
     "the opinion is described in clause (iii).",
     "A tax advisor is described in this clause if the tax advisor—",
     "is a material advisor (within the meaning of section 6111(b)(1)) and participates in the organization, management, promotion, or sale of the transaction or is related (within the meaning of section 267(b) or 707(b)(1)) to any person who so participates,",
     "is compensated directly or indirectly by a material advisor with respect to the transaction,",
     "has a fee arrangement with respect to the transaction which is contingent on all or part of the intended tax benefits from the transaction being sustained, or",
     "as determined under regulations prescribed by the Secretary, has a disqualifying financial interest with respect to the transaction.",
     "For purposes of clause (i), an opinion is disqualified if the opinion—",
     "is based on unreasonable factual or legal assumptions (including assumptions as to future events),",
     "unreasonably relies on representations, statements, findings, or agreements of the taxpayer or any other person,",
     "does not identify and consider all relevant facts, or",
     "fails to meet any other requirement as the Secretary may prescribe."]
  -- US:30C
  | .refillPort =>
    ["There shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to 30 percent (6 percent in the case of property of a character subject to depreciation) of the cost of any qualified alternative fuel vehicle refueling property placed in service by the taxpayer during the taxable year.",
     "The credit allowed under subsection (a) with respect to any single item of qualified alternative fuel vehicle refueling property placed in service by the taxpayer during the taxable year shall not exceed—",
     "$100,000 in the case of any such item of property of a character subject to an allowance for depreciation, and",
     "$1,000 in any other case.",
     "For purposes of this section—",
     "The term “qualified alternative fuel vehicle refueling property” has the same meaning as the term “qualified clean-fuel vehicle refueling property” would have under section 179A if—",
     "paragraph (1) of section 179A(d) did not apply to property installed on property which is used as the principal residence (within the meaning of section 121) of the taxpayer, and",
     "only the following were treated as clean-burning fuels for purposes of section 179A(d):",
     "Any fuel at least 85 percent of the volume of which consists of one or more of the following: ethanol, natural gas, compressed natural gas, liquified natural gas, liquefied petroleum gas, or hydrogen.",
     "Any mixture—",
     "which consists of two or more of the following: biodiesel (as defined in section 40A(d)(1)), diesel fuel (as defined in section 4083(a)(3)), or kerosene, and",
     "at least 20 percent of the volume of which consists of biodiesel (as so defined) determined without regard to any kerosene in such mixture.",
     "Electricity.",
     "Any transportation fuel (as defined in section 45Z(d)(5)).",
     "Property shall not fail to be treated as qualified alternative fuel vehicle refueling property solely because such property—",
     "is capable of charging the battery of a motor vehicle propelled by electricity, and",
     "allows discharging electricity from such battery to an electric load external to such motor vehicle.",
     "Property shall not be treated as qualified alternative fuel vehicle refueling property unless such property is placed in service in an eligible census tract.",
     "For purposes of this paragraph, the term “eligible census tract” means any population census tract which—",
     "is described in section 45D(e), or",
     "is not an urban area.",
     "For purposes of clause (i)(II), the term “urban area” means a census tract (as defined by the Bureau of the Census) which, according to the most recent decennial census, has been designated as an urban area by the Secretary of Commerce.",
     "So much of the credit which would be allowed under subsection (a) for any taxable year (determined without regard to this subsection) that is attributable to property of a character subject to an allowance for depreciation shall be treated as a credit listed in section 38(b) for such taxable year (and not allowed under subsection (a)).",
     "The credit allowed under subsection (a) (after the application of paragraph (1)) for any taxable year shall not exceed the excess (if any) of—",
     "the regular tax liability (as defined in section 26(b)) reduced by the sum of the credits allowable under subpart A and section 27, over",
     "the tentative minimum tax for the taxable year.",
     "For purposes of this section—",
     "For purposes of this subtitle, the basis of any property for which a credit is allowable under subsection (a) shall be reduced by the amount of such credit so allowed (determined without regard to subsection (d)).",
     "In the case of any qualified alternative fuel vehicle refueling property the use of which is described in paragraph (3) or (4) of section 50(b) and which is not subject to a lease, the person who sold such property to the person or entity using such property shall be treated as the taxpayer that placed such property in service, but only if such person clearly discloses to such person or entity in a document the amount of any credit allowable under subsection (a) with respect to such property (determined without regard to subsection (d)). For purposes of subsection (d), property to which this paragraph applies shall be treated as of a character subject to an allowance for depreciation.",
     "No credit shall be allowable under subsection (a) with respect to any property referred to in section 50(b)(1) or with respect to the portion of the cost of any property taken into account under section 179.",
     "No credit shall be allowed under subsection (a) for any property if the taxpayer elects not to have this section apply to such property.",
     "Rules similar to the rules of section 179A(e)(4) shall apply.",
     "For purposes of this section, any reference to section 179A shall be treated as a reference to such section as in effect immediately before its repeal.",
     "For purposes of this section—",
     "The term “qualified alternative fuel vehicle refueling property” includes any property described in subsection (c) for the recharging of a motor vehicle described in paragraph (2), but only if such property—",
     "meets the requirements of subsection (a)(2), 1 1 So in original. There is no subsec. (a)(2) in this section. and",
     "is of a character subject to depreciation.",
     "A motor vehicle is described in this paragraph if the motor vehicle—",
     "is manufactured primarily for use on public streets, roads, or highways (not including a vehicle operated exclusively on a rail or rails),",
     "has 2 or 3 wheels, and",
     "is propelled by electricity.",
     "In the case of any qualified alternative fuel vehicle refueling project which satisfies the requirements of subparagraph (C), the amount of the credit determined under subsection (a) for any qualified alternative fuel vehicle refueling property of a character subject to an allowance for depreciation which is part of such project shall be equal to such amount (determined without regard to this sentence) multiplied by 5.",
     "For purposes of this subsection, the term “qualified alternative fuel vehicle refueling project” means a project consisting of one or more properties that are part of a single project.",
     "A project meets the requirements of this subparagraph if it is one of the following:",
     "A project the construction of which begins prior to the date that is 60 days after the Secretary publishes guidance with respect to the requirements of paragraphs (2)(A) and (3).",
     "A project which satisfies the requirements of paragraphs (2)(A) and (3).",
     "The requirements described in this subparagraph with respect to any qualified alternative fuel vehicle refueling project are that the taxpayer shall ensure that any laborers and mechanics employed by the taxpayer or any contractor or subcontractor in the construction of any qualified alternative fuel vehicle refueling property which is part of such project shall be paid wages at rates not less than the prevailing rates for construction, alteration, or repair of a similar character in the locality in which such project is located as most recently determined by the Secretary of Labor, in accordance with subchapter IV of chapter 31 of title 40, United States Code.",
     "Rules similar to the rules of section 45(b)(7)(B) shall apply.",
     "Rules similar to the rules of section 45(b)(8) shall apply.",
     "The Secretary shall issue such regulations or other guidance as the Secretary determines necessary to carry out the purposes of this subsection, including regulations or other guidance which provides for requirements for recordkeeping or information reporting for purposes of administering the requirements of this subsection.",
     "The Secretary shall prescribe such regulations as necessary to carry out the provisions of this section.",
     "This section shall not apply to any property placed in service after June 30, 2026 ."]
  -- CA:18405@RTC18405.2004193185
  | .newProgram =>
    ["(a) In the case of a new statutory provision in Part 7.5 (commencing with Section 13201), Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), or the addition of a new part, the Franchise Tax Board itself is authorized to grant relief as set forth in subdivision (b) from the requirements of the new statutory provision in a manner as provided in subdivision (c).",
     "(b) The relief provided in subdivision (a) may be granted only for the first taxable year for which the new statutory provision is operative and only when substantial unintentional noncompliance with the new provision has occurred by a class of affected taxpayers. The relief is limited to waiving penalties or perfecting elections and may be granted only to taxpayers who timely paid taxes and other required amounts shown on the return consistent with the election and who timely filed their return (with regard to extension).",
     "(c) The relief granted in this section shall, upon the recommendation of the Executive Officer of the Franchise Tax Board, be made by resolution of the Franchise Tax Board that sets forth the conditions, time, and manner as the Franchise Tax Board determines are necessary. The resolution shall be adopted only by an affirmative vote of each of the three members of the Franchise Tax Board.",
     "(d) For purposes of this section:",
     "(1) “New statutory provision” means a complete, newly established tax program, tax credit, exemption, deduction, exclusion, penalty, or reporting or payment requirement and does not mean amendments made to existing tax provisions that make minor modifications or technical changes.",
     "(2) “Perfecting elections” includes correcting omissions or errors only when substantial evidence is present with the filed return that the taxpayer intended to make the election and does not include making an election where one was not previously attempted to be made.",
     "(3) “Substantial unintentional noncompliance,” for purposes of Part 11 (commencing with Section 23001), includes any case in which the taxpayer filed a water’s-edge contract with a timely filed original return and timely paid all taxes and other required amounts shown on the return consistent with the water’s-edge election, but where the taxpayer’s election is or might be invalidated by reason of the act or omission of an affiliated corporation that is not the parent or a subsidiary of the taxpayer. In that case, notwithstanding anything to the contrary in this section, relief shall be deemed granted to validate the taxpayer’s water’s-edge election, conditioned only upon an agreement by the affiliated corporation to either (A) file a water’s-edge contract and pay all taxes and other required amounts consistent with that election, or (B) waive any right, with respect to any taxable year for which the corporation did not make a water’s-edge election on its own timely filed return, to determine its income derived from or attributable to sources within this state pursuant to that election, whichever measure produces the greater amount of tax.",
     "(e) This section shall apply to any Franchise Tax Board resolution adopted after the effective date of this section with respect to any taxable year that is subject to an open statute of limitations on the date of the resolution."]
  -- CA:18405.1@RTC18405.1.20036335
  | .cureWatersEdge =>
    ["(a) Notwithstanding Section 18405, the Franchise Tax Board may, in its discretion, permit elections made under Section 25111 to be perfected during the period of limitations prescribed under Sections 19057 and 19306 for the applicable taxable year. The statute of limitations of all taxpayers in a water’s-edge group whose taxable year falls, in whole or in part, within the period of the election shall remain open to receive adjustments, under claim or deficiency, consistent with that perfection of the election.",
     "(b) Subdivision (a) does not apply to the 1988 taxable year of any taxpayer whose water’s-edge election has been perfected pursuant to Section 18405."]
  -- US:3505
  | .wageLenderUS =>
    ["For purposes of sections 3102, 3202, 3402, and 3403, if a lender, surety, or other person, who is not an employer under such sections with respect to an employee or group of employees, pays wages directly to such an employee or group of employees, employed by one or more employers, or to an agent on behalf of such employee or employees, such lender, surety, or other person shall be liable in his own person and estate to the United States in a sum equal to the taxes (together with interest) required to be deducted and withheld from such wages by such employer.",
     "If a lender, surety, or other person supplies funds to or for the account of an employer for the specific purpose of paying wages of the employees of such employer, with actual notice or knowledge (within the meaning of section 6323(i)(1)) that such employer does not intend to or will not be able to make timely payment or deposit of the amounts of tax required by this subtitle to be deducted and withheld by such employer from such wages, such lender, surety, or other person shall be liable in his own person and estate to the United States in a sum equal to the taxes (together with interest) which are not paid over to the United States by such employer with respect to such wages. However, the liability of such lender, surety, or other person shall be limited to an amount equal to 25 percent of the amount so supplied to or for the account of such employer for such purpose.",
     "Any amounts paid to the United States pursuant to this section shall be credited against the liability of the employer."]
  -- CA:18677@RTC18677.19933126
  | .wageLenderCA =>
    ["(a) For purposes of this article, if a lender, surety, or other person, who is not an employer under those sections with respect to an employee or group of employees, pays wages directly to such an employee or group of employees, employed by one or more employers, or to an agent on behalf of the employee or employees, the lender, surety, or other person shall be liable in his or her own person and estate to this state in a sum equal to the taxes (together with interest) required to be deducted and withheld from the wages by the employer.",
     "(b) If a lender, surety, or other person supplies funds to or for the account of an employer for the specific purpose of paying wages of the employees of the employer, with actual notice or knowledge that the employer does not intend to or will not be able to make timely payment or deposit of the amounts of tax required by this part to be deducted and withheld by the employer from those wages, the lender, surety, or other person shall be liable in his or her own person and estate to the State of California in a sum equal to the taxes (together with interest) which are not paid over to this state by the employer with respect to the wages. However, the liability of the lender, surety, or other person shall be limited to an amount equal to 25 percent of the amount so supplied to or for the account of the employer for that purpose.",
     "(c) Any amounts paid to this state pursuant to this section shall be credited against the liability of the employer."]
  -- CA:18669@RTC18669.19933126
  | .successorOfPayer =>
    ["(a) Whenever any payer required to deduct and withhold tax under this article sells, transfers, dissolves, withdraws, terminates, or otherwise disposes of the business or a substantial portion of its assets, the successors (including assigns, purchasers, heirs, distributees, beneficiaries, or other persons acquiring either a substantial portion of the assets or the business) shall withhold in trust a sufficient part of the purchase price or set aside in trust money or property to cover the amount of the taxes required to be withheld and any interest or penalties with respect thereto which are due or unpaid by the payer. The money, property or portion of the purchase price shall be held in trust until a certificate is issued by the Franchise Tax Board stating that no amount of such tax, interest, or penalties are due or unpaid from the payer.",
     "(b) Upon written request by the successor, the Franchise Tax Board shall, within 60 days, issue a certificate or a statement showing the amount of tax, interest, and penalties due from the payer. Except as provided in subdivision (c), failure to issue a certificate or statement within the 60-day period shall be deemed equivalent to the issuance of a certificate stating that no tax, interest, or penalties are due. If the Franchise Tax Board issues a statement showing that taxes, interest, and penalties are claimed to be due, the amount stated therein (not in excess of the fair market value of the assets or business acquired) shall be paid by the successor to the Franchise Tax Board within (1) 30 days after the statement is mailed or delivered to the successor, or (2) on the day the business or assets are acquired, whichever occurs last. If a request for a certificate is not made by the successor, the amount of tax, interest, or penalties due or unpaid by the payer shall be paid by the successor to the Franchise Tax Board on the day the business or assets are acquired. If a successor fails to pay the amount required by this section by the time prescribed in this subdivision, a penalty of 10 percent of the amount payable shall be levied.",
     "(c) The issuance of a certificate stating that no taxes, interest, and penalties are due, or the failure to issue the certificate or statement within the period of 60 days shall not release the payer from liability on account of any taxes, interest, and penalties then or thereafter determined to be due from him or her, but shall release the successor from any further liability on account of any such taxes, interest, and penalties. Payment by the successor pursuant to subdivision (b) shall not release the payer from liability except to the extent of the amount paid by the successor.",
     "(d) Any successor that fails to withhold money or other property or fails to pay the amount or value of the property withheld as provided in this section shall be personally liable for the payment of the taxes, interest, and penalties due from the payer up to but not exceeding the fair market value of the assets or business acquired. The Franchise Tax Board shall have all of the remedies for collection against any successor that acquires the business or substantially all the assets thereof of a payer as provided by this part against any payer liable for taxes, interest, and penalties. The time within which the obligation may be enforced against the successor acquiring the business or substantially all the assets thereof of a payer shall commence from (1) the date the successor acquires the assets or business, (2) the date an assessment against the successor payer becomes final, or (3) 31 days after the statement is mailed or delivered to the successor if a certificate is requested by the successor as provided in subdivision (b), whichever of the three events is later."]
  -- US:25B
  | .retirementSavings =>
    ["In the case of an eligible individual, there shall be allowed as a credit against the tax imposed by this subtitle for the taxable year an amount equal to the applicable percentage of so much of the qualified retirement savings contributions of the eligible individual for the taxable year as do not exceed $2,000.",
     "For purposes of this section—",
     "In the case of a joint return, the applicable percentage is—",
     "if the adjusted gross income of the taxpayer is not over $30,000, 50 percent,",
     "if the adjusted gross income of the taxpayer is over $30,000 but not over $32,500, 20 percent,",
     "if the adjusted gross income of the taxpayer is over $32,500 but not over $50,000, 10 percent, and",
     "if the adjusted gross income of the taxpayer is over $50,000, zero percent.",
     "In the case of—",
     "a head of household, the applicable percentage shall be determined under paragraph (1) except that such paragraph shall be applied by substituting for each dollar amount therein (as adjusted under paragraph (3)) a dollar amount equal to 75 percent of such dollar amount, and",
     "any taxpayer not described in paragraph (1) or subparagraph (A), the applicable percentage shall be determined under paragraph (1) except that such paragraph shall be applied by substituting for each dollar amount therein (as adjusted under paragraph (3)) a dollar amount equal to 50 percent of such dollar amount.",
     "In the case of any taxable year beginning in a calendar year after 2006, each of the dollar amounts in paragraph (1) shall be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2005” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "Any increase determined under the preceding sentence shall be rounded to the nearest multiple of $500.",
     "For purposes of this section—",
     "The term “eligible individual” means any individual if such individual has attained the age of 18 as of the close of the taxable year.",
     "The term “eligible individual” shall not include—",
     "any individual with respect to whom a deduction under section 151 is allowed to another taxpayer for a taxable year beginning in the calendar year in which such individual’s taxable year begins, and",
     "any individual who is a student (as defined in section 152(f)(2)).",
     "For purposes of this section—",
     "The term “qualified retirement savings contributions” means, with respect to any taxable year, the sum of—",
     "the amount of contributions made by the eligible individual during such taxable year to the ABLE account (within the meaning of section 529A) of which such individual is the designated beneficiary, and",
     "in the case of any taxable year beginning before January 1, 2027 —",
     "the amount of the qualified retirement contributions (as defined in section 219(e)) made by the eligible individual,",
     "the amount of—",
     "any elective deferrals (as defined in section 402(g)(3)) of such individual, and",
     "any elective deferral of compensation by such individual under an eligible deferred compensation plan (as defined in section 457(b)) of an eligible employer described in section 457(e)(1)(A), and",
     "the amount of voluntary employee contributions by such individual to any qualified retirement plan (as defined in section 4974(c)).",
     "The qualified retirement savings contributions determined under paragraph (1) shall be reduced (but not below zero) by the aggregate distributions received by the individual during the testing period from any entity of a type to which contributions under paragraph (1) may be made. The preceding sentence shall not apply to the portion of any distribution which is not includible in gross income by reason of a trustee-to-trustee transfer or a rollover distribution.",
     "For purposes of subparagraph (A), the testing period, with respect to a taxable year, is the period which includes—",
     "such taxable year,",
     "the 2 preceding taxable years, and",
     "the period after such taxable year and before the due date (including extensions) for filing the return of tax for such taxable year.",
     "There shall not be taken into account under subparagraph (A)—",
     "any distribution referred to in section 72(p), 401(k)(8), 401(m)(6), 402(g)(2), 404(k), or 408(d)(4), and",
     "any distribution to which section 408A(d)(3) applies.",
     "For purposes of determining distributions received by an individual under subparagraph (A) for any taxable year, any distribution received by the spouse of such individual shall be treated as received by such individual if such individual and spouse file a joint return for such taxable year and for the taxable year during which the spouse receives the distribution.",
     "For purposes of this section, adjusted gross income shall be determined without regard to sections 911, 931, and 933.",
     "Notwithstanding any other provision of law, a qualified retirement savings contribution shall not fail to be included in determining the investment in the contract for purposes of section 72 by reason of the credit under this section."]
  -- US:6241
  | .otherAuditRules =>
    ["For purposes of this subchapter—",
     "The term “partnership” means any partnership required to file a return under section 6031(a).",
     "The term “partnership adjustment” means any adjustment to a partnership-related item.",
     "The term “partnership-related item” means—",
     "any item or amount with respect to the partnership (without regard to whether or not such item or amount appears on the partnership’s return and including an imputed underpayment and any item or amount relating to any transaction with, basis in, or liability of, the partnership) which is relevant (determined without regard to this subchapter) in determining the tax liability of any person under chapter 1, and",
     "any partner’s distributive share of any item or amount described in clause (i).",
     "The term “return due date” means, with respect to the taxable year, the date prescribed for filing the partnership return for such taxable year (determined without regard to extensions).",
     "No deduction shall be allowed under subtitle A for any payment required to be made by a partnership under this subchapter.",
     "For purposes of section 6234, a principal place of business located outside the United States shall be treated as located in the District of Columbia.",
     "The running of any period of limitations provided in this subchapter on making a partnership adjustment (or provided by section 6501 or 6502 on the assessment or collection of any imputed underpayment determined under this subchapter) shall, in a case under title 11 of the United States Code, be suspended during the period during which the Secretary is prohibited by reason of such case from making the adjustment (or assessment or collection) and—",
     "for adjustment or assessment, 60 days thereafter, and",
     "for collection, 6 months thereafter.",
     "A rule similar to the rule of section 6213(f)(2) shall apply for purposes of section 6232(b).",
     "The running of the period specified in section 6234 shall, in a case under title 11 of the United States Code, be suspended during the period during which the partnership is prohibited by reason of such case from filing a petition under section 6234 and for 60 days thereafter.",
     "If a partnership ceases to exist before a partnership adjustment under this subchapter takes effect, such adjustment shall be taken into account by the former partners of such partnership under regulations prescribed by the Secretary.",
     "If a partnership return is filed by an entity for a taxable year but it is determined that the entity is not a partnership (or that there is no entity) for such year, then, to the extent provided in regulations, the provisions of this subchapter are hereby extended in respect of such year to such entity and its items and to persons holding an interest in such entity.",
     "This subchapter shall not apply with respect to any tax imposed (including any amount required to be deducted or withheld) under chapter 2, 2A, 3, or 4, except that any partnership adjustment determined under this subchapter for purposes of chapter 1 shall be taken into account for purposes of determining any such tax to the extent that such adjustment is relevant to such determination.",
     "In the case of any tax imposed (including any amount required to be deducted or withheld) under chapter 3 or 4, which is determined with respect to an adjustment described in subparagraph (A), such tax—",
     "shall be so determined with respect to the reviewed year, and",
     "shall be so imposed (or so required to be deducted or withheld) with respect to the adjustment year.",
     "For special rule with respect to limitation on assessment of taxes under chapter 2 or 2A which are attributable to any partnership adjustment, see section 6501(c)(12).",
     "Notwithstanding section 6011(e), the Secretary may require that anything required to be filed or submitted under section 6225(c), or to be furnished to or filed with the Secretary under section 6226, be so filed, submitted, or furnished by magnetic media or in other machine-readable form.",
     "In the case of partnership-related items which involve special enforcement matters, the Secretary may prescribe regulations pursuant to which—",
     "this subchapter (or any portion thereof) does not apply to such items, and",
     "such items are subject to such special rules (including rules related to assessment and collection) as the Secretary determines to be necessary for the effective and efficient enforcement of this title.",
     "For purposes of subparagraph (A), the term “special enforcement matters” means—",
     "failure to comply with the requirements of section 6226(b)(4)(A)(ii),",
     "assessments under section 6851 (relating to termination assessments of income tax) or section 6861 (relating to jeopardy assessments of income, estate, gift, and certain excise taxes),",
     "criminal investigations,",
     "indirect methods of proof of income,",
     "foreign partners or partnerships, and",
     "other matters that the Secretary determines by regulation present special enforcement considerations.",
     "Except as otherwise provided by the Secretary, in the case of any controlled foreign corporation (as defined in section 957 or 953(c)(1)) which is a partner of a partnership, each United States shareholder (as defined in section 951(b) or 953(c)(1)) with respect to such controlled foreign corporation shall be treated for purposes of this subchapter as a partner of such partnership. For purposes of the preceding sentence, any distributive share of any such United States shareholder with respect to such partnership shall, except as otherwise provided by the Secretary, be equal to such United States shareholder’s pro rata share with respect to such controlled foreign corporation (determined under rules similar to the rules of section 951(a)(2)).",
     "For purposes of subparagraph (A), in the case of a passive foreign investment company (as defined in section 1297), each taxpayer that makes an election under section 1295 with respect to such company shall be treated in the same manner as United States shareholders under subparagraph (A), except that such taxpayer’s pro rata share with respect to the passive foreign investment company shall be determined under rules similar to the rules of section 1293(b).",
     "The Secretary shall issue such regulations or other guidance as is necessary or appropriate to carry out the purposes of this paragraph, including regulations which apply the rules of subparagraph (A) in similar circumstances or with respect to similarly situated persons."]
  -- CA:18661@RTC18661.2009162
  | .payeeIdentification =>
    ["When necessary to make effective the provisions of this article or Article 4 (commencing with Section 18631), the name, address, social security number, or other taxpayer identification number of the recipient of income shall be furnished upon demand of the person paying the income."]
  -- CA:18663@RTC18663.2009151
  | .wageTable =>
    ["(a) (1) The Franchise Tax Board shall annually (or more often if necessary) prepare and make available to the Employment Development Department, wage withholding tables that shall be used by every employer making payment of any wages to a resident employee for services performed either within or without this state; or to a nonresident employee for services performed in this state, to deduct and withhold from those wages for each payroll period, a tax computed in a manner as to produce, so far as practicable, with due regard to the credits for personal exemptions allowable under Section 17054, a sum that is substantially equivalent to the amount of tax reasonably estimated to be due under Part 10 (commencing with Section 17001) resulting from the inclusion in the gross income of the employee the wages which were subject to withholding.",
     "(2) For wages paid on or after November 1, 2009, wage withholding tables prepared by the Franchise Tax Board pursuant to this subdivision shall produce, so far as practicable, with due regard to the credits for personal exemptions allowable under Section 17054, a sum that will significantly prevent underwithholding by using an amount equal to 10 percent more than the sum described in paragraph (1).",
     "(b) (1) (A) For supplemental wages paid on or after January 1, 1992, the rate of withholding that may be applied to supplemental wages in lieu of the wage withholding tables specified in subdivision (a) shall be 6 percent.",
     "(B) For supplemental wages paid on or after November 1, 2009, the rate of withholding shall be 6.6 percent.",
     "(2) For purposes of this subdivision, “supplemental wages” includes, but is not limited to, bonus payments, overtime payments, commissions, sales awards, back pay including retroactive wage increases, and reimbursements for nondeductible moving expenses that are paid for the same or a different period, or without regard to a particular period.",
     "(c) (1) For stock options and bonus payments that constitute wages paid on or after January 1, 2002, the rate of withholding that may be applied to those stock options and bonus payments in lieu of the wage withholding tables specified in subdivision (a) shall, notwithstanding subdivision (b), be 9.3 percent.",
     "(2) For stock options and bonus payments that constitute wages paid on or after November 1, 2009, the rate of withholding shall be 10.23 percent."]
  -- CA:18664@RTC18664.2009163
  | .backupPayment =>
    ["(a) (1) Section 3406 of the Internal Revenue Code, relating to the backup withholding, shall apply, except as otherwise provided.",
     "(2) For purposes of this section, the term “reportable payment,” as defined in Section 3406(b) of the Internal Revenue Code, shall include payments of items of income as defined in Section 18662, and any regulations thereunder, with respect to rents, prizes and winnings, compensation for services, including bonuses, and other fixed or determinable annual or periodic gains, profits, and income.",
     "(3) This section shall not apply to either of the following:",
     "(A) Payment of interest and dividends.",
     "(B) Any release of loan funds made by a financial institution in the normal course of business.",
     "(4) For the purposes of subparagraph (B) of paragraph (3), “financial institution” means any of the following:",
     "(A) A depository institution, as defined in Section 1813(c) of Title 12 of the United States Code.",
     "(B) An institution-affiliated party, as defined in Section 1813(u) of Title 12 of the United States Code.",
     "(C) Any federal credit union or state credit union, as defined in Section 1752 of Title 12 of the United States Code, including an institution-affiliated party of a credit union, as defined in Section 1786(r) of Title 12 of the United States Code.",
     "(b) The amount of tax to be withheld shall be computed by applying a rate of 7 percent to the reportable payment.",
     "(c) Where withholding under both this section and other provisions of this article would otherwise be required, withholding shall only be required under this section.",
     "(d) Any payer required to withhold tax pursuant to this section shall notify the payee of such withholding at a time and in a manner as may be prescribed in forms and instructions by the Franchise Tax Board.",
     "(e) This section shall apply to payments made on or after January 1, 2010."]
  -- CA:18665@RTC18665.20011911
  | .calendarChange =>
    ["Unless otherwise specifically provided, the provisions of any law effecting changes in withholding shall apply to withholding in the calendar year succeeding the year the provision was chaptered, or in the calendar year the provision is operative, whichever is later."]
  -- CA:18667@RTC18667.19933126
  | .certificateReview =>
    ["The Franchise Tax Board may require employers to submit copies of income tax withholding exemption certificates. If the Franchise Tax Board determines that a certificate is invalid for state income tax purposes, the Franchise Tax Board shall notify the employer and the affected employee of its determination. An employee who disagrees with the Franchise Tax Board’s determination may request review of the determination by filing a written petition in the form and within the time prescribed by the Franchise Tax Board. After review, the Franchise Tax Board shall give written notification of its decision to both the employer and the employee."]
  -- CA:18675@RTC18675.19933126
  | .refundRouting =>
    ["Any person from whom a tax is collected by withholding under this article or under Section 13020 of the Unemployment Insurance Code is entitled to the remedies set forth in Articles 1 (commencing with Section 19301) and 3 (commencing with Section 19381) of Chapter 6. Any refund of the tax under Chapter 6 (commencing with Section 19301) shall be made to the withholding agent instead of directly to the taxpayer, if requested in writing by the withholding agent at the time the amounts refundable were transmitted to the Franchise Tax Board."]
  -- CA:18676@RTC18676.19933126
  | .serveState =>
    ["Whenever, under any provision of this article, service is authorized upon the state of any notice to withhold, unless expressly exempted from the provisions of this section, the service to be effective must, in addition to any other requirements, be made on the state agency owing the obligation prior to the time the agency presents the claim for payment thereof to the Controller."]
  -- US:6050A
  | .boatIRS =>
    ["The operator of a boat on which one or more individuals, during a calendar year, perform services described in section 3121(b)(20) shall submit to the Secretary (at such time, and in such manner and form, as the Secretary shall by regulations prescribe) information respecting—",
     "the identity of each individual performing such services;",
     "the percentage of each such individual’s share of the catches of fish or other forms of aquatic animal life, and the percentage of the operator’s share of such catches;",
     "if such individual receives his share in kind, the type and weight of such share, together with such other information as the Secretary may prescribe by regulations reasonably necessary to determine the value of such share;",
     "if such individual receives a share of the proceeds of such catches, the amount so received; and",
     "any cash remuneration described in section 3121(b)(20)(A).",
     "Every person required to make a return under subsection (a) shall furnish to each person whose name is required to be set forth in such return a written statement showing the information relating to such person required to be contained in such return. The written statement required under the preceding sentence shall be furnished to the person on or before January 31 of the year following the calendar year for which the return under subsection (a) was required to be made."]
  -- CA:18644@RTC18644.19933126
  | .boatFTB =>
    ["(a) The operator of a boat on which one or more individuals, during a calendar year, perform services described in subdivision (o) of Section 13009 of the Unemployment Insurance Code shall submit to the Franchise Tax Board (at the time, and in the manner and form, as the Franchise Tax Board shall by regulations prescribe) information respecting all of the following:",
     "(1) The identity of each individual performing those services.",
     "(2) The percentage of each individual’s share of the catches of fish or other forms of aquatic animal life, and the percentage of the operator’s share of those catches.",
     "(3) If that individual receives his or her share in kind, the type and weight of that share, together with the other information as the Franchise Tax Board may prescribe by regulations reasonably necessary to determine the value of those shares.",
     "(4) If that individual receives a share of the proceeds of those catches, the amount so received.",
     "(b) Every person required to make a return under subdivision (a) shall furnish to each person whose name is required to be set forth in that return a written statement showing the information relating to that person contained in that return. The written statement required under the preceding sentence shall be furnished to the person on or before January 31 of the year following the calendar year for which the return under subdivision (a) was required to be made."]
  -- US:6044
  | .coopIRS =>
    ["Except as otherwise provided in this section, every cooperative to which part I of subchapter T of chapter 1 applies, which makes payments of amounts described in subsection (b) aggregating $10 or more to any person during any calendar year, shall make a return according to the forms or regulations prescribed by the Secretary, setting forth the aggregate amount of such payments and the name and address of the person to whom paid.",
     "Every such cooperative which makes payments of amounts described in subsection (b) aggregating less than $10 to any person during any calendar year shall, when required by the Secretary, make a return setting forth the aggregate amount of such payments and the name and address of the person to whom paid.",
     "Except as otherwise provided in this section, the amounts subject to reporting under subsection (a) are—",
     "the amount of any patronage dividend (as defined in section 1388(a)) which is paid in money, qualified written notices of allocation (as defined in section 1388(c)), or other property (except nonqualified written notices of allocation as defined in section 1388(d)),",
     "any amount described in section 1382(c)(2)(A) (relating to certain nonpatronage distributions) which is paid in money, qualified written notices of allocation, or other property (except nonqualified written notices of allocation) by an organization exempt from tax under section 521 (relating to exemption of farmers’ cooperatives from tax),",
     "any amount described in section 1382(b)(2) (relating to redemption of nonqualified written notices of allocation) and, in the case of an organization described in section 1381(a)(1), any amount described in section 1382(c)(2)(B) (relating to redemption of nonqualified written notices of allocation paid with respect to earnings derived from sources other than patronage), and",
     "the amount of any per-unit retain allocation (as defined in section 1388(f)) which is paid in qualified per-unit retain certificates (as defined in section 1388(h)), and",
     "any amount described in section 1382(b)(4) (relating to redemption of nonqualified per-unit retain certificates).",
     "The provisions of subsection (a) shall not apply, to the extent provided in regulations prescribed by the Secretary, to any payment—",
     "by a foreign corporation, or",
     "to a foreign corporation, a nonresident alien, or a partnership not engaged in trade or business in the United States and composed in whole or in part of nonresident aliens.",
     "A cooperative which the Secretary determines is primarily engaged in selling at retail goods or services of a type that are generally for personal, living, or family use shall, upon application to the Secretary, be granted exemption from the reporting requirements imposed by subsection (a). Application for exemption under this subsection shall be made in accordance with regulations prescribed by the Secretary.",
     "For purposes of this section, in determining the amount of any payment—",
     "property (other than a qualified written notice of allocation or a qualified per-unit retain certificate) shall be taken into account at its fair market value, and",
     "a qualified written notice of allocation or a qualified per-unit retain certificate shall be taken into account at its stated dollar amount.",
     "Every cooperative required to make a return under subsection (a) shall furnish to each person whose name is required to be set forth in such return a written statement showing—",
     "the name, address, and phone number of the information contact of the cooperative required to make such return, and",
     "the aggregate amount of payments to the person required to be shown on the return.",
     "The written statement required under the preceding sentence shall be furnished (either in person or in a statement mailing by first-class mail which includes adequate notice that the statement is enclosed) to the person on or before January 31 of the year following the calendar year for which the return under subsection (a) was required to be made and shall be in such form as the Secretary may prescribe by regulations."]
  -- CA:18640@RTC18640.19976002
  | .coopFTB =>
    ["(a) Any corporation allocating amounts as patronage dividends, rebates, or refunds (whether in cash, merchandise, capital stock, revolving fund certificates, retain certificates, certificates of indebtedness, letters of advice, or in some other manner that discloses to each patron the amount of the dividend, refund, or rebate) shall render a correct return that shall contain or be verified by a written declaration that it is made under the penalty of perjury, stating both of the following:",
     "(1) The name and address of each patron to whom it has made those allocations amounting to one hundred dollars ($100) or more during the calendar year.",
     "(2) The amount of those allocations to each patron.",
     "If required by the Franchise Tax Board, any corporation described in this subdivision shall render a correct return, which shall contain or be verified by a written declaration that it is under penalty of perjury, of all patronage dividends, rebates, or refunds made during the calendar year to its patrons. This section shall not apply in the case of any corporation exempt from tax under Article 1 (commencing with Section 23701) of Chapter 4 of Part 11.",
     "(b) Every cooperative required to make a return under subdivision (a) shall furnish to each person whose name is required to be set forth in that return a written statement showing both of the following:",
     "(1) The name, address, and telephone number of the cooperative required to make that return.",
     "(2) The aggregate amount of the allocations required to be made to the person as shown on that return.",
     "(c) The written statement required under subdivision (b) shall be furnished (either in person or in a separate mailing by first-class mail which includes adequate notice that the statement is enclosed) to the person on or before January 31 of the year following the calendar year for which the return under subdivision (a) was required to be made, and shall be in the form which the Franchise Tax Board may prescribe.",
     "(d) The amendments made by this act adding this subdivision are operative for information returns required to be filed on or after January 1, 1999."]
  -- US:224
  | .tippedOccupation =>
    ["There shall be allowed as a deduction an amount equal to the qualified tips received during the taxable year that are included on statements furnished to the individual pursuant to section 6041(d)(3), 6041A(e)(3), 6050W(f)(2), or 6051(a)(18), or reported by the taxpayer on Form 4137 (or successor).",
     "The amount allowed as a deduction under this section for any taxable year shall not exceed $25,000.",
     "The amount allowable as a deduction under subsection (a) (after application of paragraph (1)) shall be reduced (but not below zero) by $100 for each $1,000 by which the taxpayer’s modified adjusted gross income exceeds $150,000 ($300,000 in the case of a joint return).",
     "For purposes of this paragraph, the term “modified adjusted gross income” means the adjusted gross income of the taxpayer for the taxable year increased by any amount excluded from gross income under section 911, 931, or 933.",
     "In the case of qualified tips received by an individual during any taxable year in the course of a trade or business (other than the trade or business of performing services as an employee) of such individual, such qualified tips shall be taken into account under subsection (a) only to the extent that the gross income for the taxpayer from such trade or business for such taxable year (including such qualified tips) exceeds the sum of the deductions (other than the deduction allowed under this section) allocable to the trade or business in which such qualified tips are received by the individual for such taxable year.",
     "For purposes of this section—",
     "The term “qualified tips” means cash tips received by an individual in an occupation which customarily and regularly received tips on or before December 31, 2024 , as provided by the Secretary.",
     "Such term shall not include any amount received by an individual unless—",
     "such amount is paid voluntarily without any consequence in the event of nonpayment, is not the subject of negotiation, and is determined by the payor,",
     "the trade or business in the course of which the individual receives such amount is not a specified service trade or business (as defined in section 199A(d)(2)), and",
     "such other requirements as may be established by the Secretary in regulations or other guidance are satisfied.",
     "For purposes of subparagraph (B), in the case of an individual receiving tips in the trade or business of performing services as an employee, such individual shall be treated as receiving tips in the course of a trade or business which is a specified service trade or business if the trade or business of the employer is a specified service trade or business.",
     "For purposes of paragraph (1), the term “cash tips” includes tips received from customers that are paid in cash or charged and, in the case of an employee, tips received under any tip-sharing arrangement.",
     "No deduction shall be allowed under this section unless the taxpayer includes on the return of tax for the taxable year such individual’s social security number.",
     "For purposes of paragraph (1), the term “social security number” shall have the meaning given such term in section 24(h)(7).",
     "If the taxpayer is a married individual (within the meaning of section 7703), this section shall apply only if the taxpayer and the taxpayer’s spouse file a joint return for the taxable year.",
     "The Secretary shall prescribe such regulations or other guidance as may be necessary to prevent reclassification of income as qualified tips, including regulations or other guidance to prevent abuse of the deduction allowed by this section.",
     "No deduction shall be allowed under this section for any taxable year beginning after December 31, 2028 ."]
  -- US:225
  | .premiumWork =>
    ["There shall be allowed as a deduction an amount equal to the qualified overtime compensation received during the taxable year and included on statements furnished to the individual pursuant to section 6041(d)(4) or 6051(a)(19).",
     "The amount allowed as a deduction under this section for any taxable year shall not exceed $12,500 ($25,000 in the case of a joint return).",
     "The amount allowable as a deduction under subsection (a) (after application of paragraph (1)) shall be reduced (but not below zero) by $100 for each $1,000 by which the taxpayer’s modified adjusted gross income exceeds $150,000 ($300,000 in the case of a joint return).",
     "For purposes of this paragraph, the term “modified adjusted gross income” means the adjusted gross income of the taxpayer for the taxable year increased by any amount excluded from gross income under section 911, 931, or 933.",
     "For purposes of this section, the term “qualified overtime compensation” means overtime compensation paid to an individual required under section 7 of the Fair Labor Standards Act of 1938 that is in excess of the regular rate (as used in such section) at which such individual is employed.",
     "Such term shall not include any qualified tip (as defined in section 224(d)).",
     "No deduction shall be allowed under this section unless the taxpayer includes on the return of tax for the taxable year such individual’s social security number.",
     "For purposes of paragraph (1), the term “social security number” shall have the meaning given such term in section 24(h)(7).",
     "If the taxpayer is a married individual (within the meaning of section 7703), this section shall apply only if the taxpayer and the taxpayer’s spouse file a joint return for the taxable year.",
     "The Secretary shall issue such regulations or other guidance as may be necessary or appropriate to carry out the purposes of this section, including regulations or other guidance to prevent abuse of the deduction allowed by this section.",
     "No deduction shall be allowed under this section for any taxable year beginning after December 31, 2028 ."]
  -- CA:18631.7@RTC18631.7.202523165
  | .checkCashing =>
    ["(a) Any check casher engaged in the trade or business of cashing checks that, in the course of that trade or business, cashes checks other than one-party checks, payroll checks, or government checks totaling more than ten thousand dollars ($10,000) in one transaction or two or more transactions for the same person within the calendar year, shall file an informational return with the Franchise Tax Board with respect to that transaction or transactions.",
     "(b) The return required in subdivision (a) shall be filed no later than 90 days after the end of the calendar year and in the form and manner prescribed by the Franchise Tax Board, and shall, at a minimum, contain both of the following:",
     "(1) The name, address, taxpayer identification number, and any other identifying information of the person presenting the check that the Franchise Tax Board deems necessary.",
     "(2) The amount and date of the transaction or transactions.",
     "(c) For purposes of this section the following definitions apply:",
     "(1) Except as otherwise provided, “check casher” means a check casher as defined under Section 1789.31 of the Civil Code.",
     "(2) “Checks” includes warrants, drafts, money orders, and other commercial paper serving the same purposes, including payroll checks, government checks, and one-party checks.",
     "(3) “Government check” means a check issued by a federal, state, or local governmental entity and treated as a government check pursuant to Section 1789.35 of the Civil Code for fee-setting purposes.",
     "(4) “Payroll check” means a check for wages subject to withholding pursuant to Section 13020 of the Unemployment Insurance Code and treated as a payroll check pursuant to Section 1789.35 of the Civil Code for fee-setting purposes.",
     "(5) “One-party check” means a check drawn upon the maker’s account and presented by the maker.",
     "(d) With respect to a person who fails to file the report required by this section or fails to include all of the information required to be shown on that report, both of the following apply:",
     "(1) Sections 6721 and 6724 of the Internal Revenue Code shall apply, except that the “Franchise Tax Board” is substituted for the “secretary” in each place it appears in those sections.",
     "(2) If the failure was willful, the person, upon conviction, shall be punished by a fine of not more than twenty-five thousand dollars ($25,000) or, in the case of a corporation, not more than one hundred thousand dollars ($100,000), by imprisonment in a county jail for not more than one year, by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment, together with the costs of prosecution."]
  -- CA:18632@RTC18632.19933126
  | .wageCollection =>
    ["Division 6 (commencing with Section 13000) of the Unemployment Insurance Code sets forth provisions administered by the Employment Development Department relating to the reporting, collection, refunding to the employer, and enforcement of taxes required to be withheld from wages paid by employers."]
  -- CA:18639@RTC18639.2011296276
  | .interestInState =>
    ["(a) (1) In addition to those reports required under paragraph (8) of subdivision (c) of Section 18631, information returns shall be required, at the time and in the form and manner and to the extent that the Franchise Tax Board may prescribe, from both of the following:",
     "(A) Every person who makes payments of exempt-interest dividends, as described in Section 852(b)(5) of the Internal Revenue Code, that are not exempt-interest dividends, as described in Section 17145 of this code, aggregating ten dollars ($10) or more to any person, other than to any person described in paragraph (2), during any calendar year.",
     "(B) Every person who receives payments of interest as a nominee and who makes payments aggregating ten dollars ($10) or more during any calendar year to any other person, other than to any person described in paragraph (2), with respect to the interest so received. For purposes of this paragraph, “interest” is limited to interest on any obligation if the interest is exempt from tax under Section 103(a) of the Internal Revenue Code or if the interest is exempt from tax, without regard to the identity of the holder, under any other provision of Title 26 of the United States Code, but which is not exempt from income tax under Part 10 (commencing with Section 17001).",
     "(2) For purposes of this subdivision, a person shall not be required to make a report pursuant to paragraph (1) if the person receiving the payment is any of the following:",
     "(A) A corporation.",
     "(B) An organization exempt from taxation under Section 23701 or an individual retirement plan.",
     "(C) The United States or any wholly owned agency or instrumentality thereof.",
     "(D) A state, the District of Columbia, a possession of the United States, any political subdivision of any of the foregoing, or any wholly owned agency or instrumentality of any one or more of the foregoing.",
     "(E) A foreign government, a political subdivision of a foreign government, or any wholly owned agency or instrumentality of any one or more of the foregoing.",
     "(F) An international organization or any wholly owned agency or instrumentality thereof.",
     "(G) A foreign central bank of issue.",
     "(H) A dealer in securities or commodities required to register under the laws of the United States or a state, the District of Columbia, or possession of the United States.",
     "(I) A real estate investment trust, as defined in Section 856 of the Internal Revenue Code.",
     "(J) An investment company, as defined in Section 80a-3 of the United States Code, registered at all times during the taxable year under the Investment Company Act of 1940.",
     "(K) A common trust fund, as defined in Section 17671.",
     "(L) Any trust that is exempt from tax under Section 664(c) of the Internal Revenue Code.",
     "(b) Every person required to make a return under this section shall also furnish a statement to each person whose name is set forth in the return, as required to do so by the Internal Revenue Code."]
  -- CA:18646@RTC18646.19933126
  | .agencyContracts =>
    ["(a) The head of every state agency (as defined by Section 11000 of the Government Code) entering into any contract shall make a return (at the time and in the form the Franchise Tax Board may by regulation prescribe) setting forth all of the following:",
     "(1) The name, address, type of business entity, and taxpayer identification number of each person with which that agency entered into a contract during the calendar year.",
     "(2) Any other information the Franchise Tax Board may require.",
     "(b) The Franchise Tax Board may provide that this section also shall apply to any of the following:",
     "(1) Licenses granted by state agencies.",
     "(2) Subcontracts under contracts to which subdivision (a) applies.",
     "(c) This section shall not apply to contracts or licenses in any class which are below a minimum amount or value which may be determined by the Franchise Tax Board for that class."]
  -- CA:18649@RTC18649.19933126
  | .originalIssue =>
    ["A copy of the information furnished pursuant to Section 1275(c)(2) of the Internal Revenue Code shall be provided to the Franchise Tax Board by any issuer subject to tax under this part at the time and in the manner required by the Franchise Tax Board."]
  -- US:6034
  | .federalTrustDetail =>
    ["Every trust described in section 4947(a)(2) shall furnish such information with respect to the taxable year as the Secretary may by forms or regulations require.",
     "Every trust not required to file a return under subsection (a) but claiming a deduction under section 642(c) for the taxable year shall furnish such information with respect to such taxable year as the Secretary may by forms or regulations prescribe, including—",
     "the amount of the deduction taken under section 642(c) within such year,",
     "the amount paid out within such year which represents amounts for which deductions under section 642(c) have been taken in prior years,",
     "the amount for which such deductions have been taken in prior years but which has not been paid out at the beginning of such year,",
     "the amount paid out of principal in the current and prior years for the purposes described in section 642(c),",
     "the total income of the trust within such year and the expenses attributable thereto, and",
     "a balance sheet showing the assets, liabilities, and net worth of the trust as of the beginning of such year.",
     "Paragraph (1) shall not apply to a trust for any taxable year if—",
     "all the net income for such year, determined under the applicable principles of the law of trusts, is required to be distributed currently to the beneficiaries, or",
     "the trust is described in section 4947(a)(1)."]
  -- CA:18635@RTC18635.19933126
  | .stateTrustDetail =>
    ["Every trust claiming a charitable, religious, scientific, literary, or educational deduction under Section 642(c) of the Internal Revenue Code for the taxable year shall furnish information with respect to the taxable year, at the time and in the manner as the Franchise Tax Board may by regulations prescribe, setting forth all of the following:",
     "(a) The amount of the charitable, religious, scientific, literary, or educational deduction taken under Section 642(c) of the Internal Revenue Code within that year (showing separately the amount of the deduction which was paid out and the amount which was permanently set aside for charitable, religious, scientific, literary, or educational purposes during that year).",
     "(b) The amount paid out within that year which represents amounts for which charitable, religious, scientific, literary, or educational deductions under Section 642(c) of the Internal Revenue Code have been taken in prior years.",
     "(c) The amount for which charitable, religious, scientific, literary, or educational deductions have been taken in prior years but which has not been paid out at the beginning of that year.",
     "(d) The amount paid out of principal in the current and prior years for charitable, religious, scientific, literary, or educational purposes.",
     "(e) The total income of the trust within that year and the expenses attributable thereto.",
     "(f) A balance sheet showing the assets, liabilities, and net worth of the trust as of the beginning of that year.",
     "This section shall not apply in the case of a taxable year if all the taxable income for that year, determined under the applicable principles of the law of trusts, is required to be distributed currently to the beneficiaries."]
  -- US:6034A
  | .federalOwnerDetail =>
    ["The fiduciary of any estate or trust required to file a return under section 6012(a) for any taxable year shall, on or before the date on which such return was required to be filed, furnish to each beneficiary (or nominee thereof)—",
     "who receives a distribution from such estate or trust with respect to such taxable year, or",
     "to whom any item with respect to such taxable year is allocated,",
     "a statement containing such information required to be shown on such return as the Secretary may prescribe.",
     "Any person who holds an interest in an estate or trust as a nominee for another person—",
     "shall furnish to the estate or trust, in the manner prescribed by the Secretary, the name and address of such other person, and any other information for the taxable year as the Secretary may by form and regulations prescribe, and",
     "shall furnish in the manner prescribed by the Secretary to such other person the information provided by the estate or trust under subsection (a).",
     "A beneficiary of any estate or trust to which subsection (a) applies shall, on such beneficiary’s return, treat any reported item in a manner which is consistent with the treatment of such item on the applicable entity’s return.",
     "In the case of any reported item, if—",
     "the applicable entity has filed a return but the beneficiary’s treatment on such beneficiary’s return is (or may be) inconsistent with the treatment of the item on the applicable entity’s return, or",
     "the applicable entity has not filed a return, and",
     "the beneficiary files with the Secretary a statement identifying the inconsistency,",
     "paragraph (1) shall not apply to such item.",
     "A beneficiary shall be treated as having complied with clause (ii) of subparagraph (A) with respect to a reported item if the beneficiary—",
     "demonstrates to the satisfaction of the Secretary that the treatment of the reported item on the beneficiary’s return is consistent with the treatment of the item on the statement furnished under subsection (a) to the beneficiary by the applicable entity, and",
     "elects to have this paragraph apply with respect to that item.",
     "In any case—",
     "described in subparagraph (A)(i)(I) of paragraph (2), and",
     "in which the beneficiary does not comply with subparagraph (A)(ii) of paragraph (2),",
     "any adjustment required to make the treatment of the items by such beneficiary consistent with the treatment of the items on the applicable entity’s return shall be treated as arising out of mathematical or clerical errors and assessed according to section 6213(b)(1). Paragraph (2) of section 6213(b) shall not apply to any assessment referred to in the preceding sentence.",
     "For purposes of this subsection—",
     "The term “reported item” means any item for which information is required to be furnished under subsection (a).",
     "The term “applicable entity” means the estate or trust of which the taxpayer is the beneficiary.",
     "For addition to tax in the case of a beneficiary’s negligence in connection with, or disregard of, the requirements of this section, see part II of subchapter A of chapter 68."]
  -- CA:18635.5@RTC18635.5.200086315
  | .stateOwnerDetail =>
    ["(a) Section 6034A of the Internal Revenue Code, relating to information to beneficiaries of estates and trusts, shall apply, except as otherwise provided.",
     "(b) Section 6034A(a) is modified to refer to Section 18505 in lieu of Section 6012(a) of the Internal Revenue Code.",
     "(c) Section 6034A(c)(3) is modified to refer to Section 19051 in lieu of Section 6213(b)(1) of the Internal Revenue Code.",
     "(d) Section 6034A(c)(5) is modified to refer to Article 7 of Chapter 4 of this part in lieu of Part II of Subchapter A of Chapter 68 of the Internal Revenue Code."]
  -- US:6708
  | .lateListIRS =>
    ["If any person who is required to maintain a list under section 6112(a) fails to make such list available upon written request to the Secretary in accordance with section 6112(b) within 20 business days after the date of such request, such person shall pay a penalty of $10,000 for each day of such failure after such 20th day.",
     "No penalty shall be imposed by paragraph (1) with respect to the failure on any day if such failure is due to reasonable cause.",
     "The penalty imposed by this section shall be in addition to any other penalty provided by law."]
  -- CA:19173@RTC19173.200569147.4
  | .lateListFTB =>
    ["(a) A penalty shall be imposed under this part for failure to maintain lists of advisees with respect to reportable transactions and shall be determined in accordance with Section 6708 of the Internal Revenue Code, except as otherwise provided.",
     "(b) If a material advisor fails to meet the requirements of subdivision (d) of Section 18648 with respect to a listed transaction, as defined in Section 6707A(c)(2) of the Internal Revenue Code, an additional penalty shall be imposed equal to the greater of:",
     "(1) One hundred thousand dollars ($100,000).",
     "(2) Fifty percent of the gross income that the material advisor derived from that activity.",
     "(c) A penalty imposed under this section does not apply if it is shown that the additional information required under paragraph (1) of subdivision (d) of Section 18648 was not identified in a Franchise Tax Board notice issued prior to the date the transaction or shelter was entered into.",
     "(d) The penalty imposed by subdivision (a) shall be assessed against the person required to maintain or provide a list under Section 18648. The penalty may be assessed at any time during the period ending eight years after the failure has occurred.",
     "(e) (1) The Chief Counsel of the Franchise Tax Board may rescind all or any portion of any penalty imposed by this section with respect to a list required to be maintained or provided under Section 18648, if all of the following apply:",
     "(A) The violation is with respect to a reportable transaction, other than a listed transaction, as defined in Section 6707A(c)(2) of the Internal Revenue Code.",
     "(B) The person on whom the penalty is imposed has a history of complying with the requirements of this part and Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(C) It is shown that the violation is due to an unintentional mistake of fact.",
     "(D) Imposing the penalty would be against equity and good conscience.",
     "(E) Rescinding the penalty would promote compliance with the requirements of this part and Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) and effective tax administration.",
     "(2) The exercise of authority under paragraph (1) shall be at the sole discretion of the Chief Counsel of the Franchise Tax Board and may not be delegated.",
     "(3) Notwithstanding any other law or rule of law, any determination under this subdivision may not be reviewed in any administrative or judicial proceeding.",
     "(f) Article 3 (commencing with Section 19031) of this chapter (relating to deficiency assessments) shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a).",
     "(g) The penalty imposed by this section is in addition to any penalty imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part."]
  -- CA:18670@RTC18670.20053492
  | .personalProperty =>
    ["(a) The Franchise Tax Board may by notice, served personally or by first-class mail, require any employer, person, officer or department of the state, political subdivision or agency of the state, including the Regents of the University of California, a city organized under a freeholders’ charter, or a political body not a subdivision or agency of the state, having in their possession, or under their control, any credits or other personal property or other things of value, belonging to a taxpayer or to an employer or person who has failed to withhold and transmit amounts due pursuant to this article, to withhold, from the credits or other personal property or other things of value, the amount of any tax, interest, or penalties due from the taxpayer or the amount of any liability incurred by that employer or person for failure to withhold and transmit amounts due from a taxpayer under this part and to transmit the amount withheld to the Franchise Tax Board at the times that it may designate. However, in the case of a depository institution, as defined in Section 19(b) of the Federal Reserve Act (12 U.S.C.A. Sec. 461(b)(1)(A)), amounts due from a taxpayer under this part shall be transmitted to the Franchise Tax Board not less than 10 business days from receipt of the notice. To be effective, the notice shall state the amount due from the taxpayer and shall be delivered or mailed to the branch or office reported in information returns filed with the Franchise Tax Board, or the branch or office where the credits or other property is held, unless another branch or office is designated by the employer, person, officer or department of the state, political subdivision or agency of the state, including the Regents of the University of California, a city organized under a freeholders’ charter or a political body not a subdivision or agency of the state.",
     "(b) (1) At least 45 days before sending a notice to withhold to the address indicated on the information return, the Franchise Tax Board shall request a depository institution to do either of the following:",
     "(A) Verify that the address on its information return is its designated address for receiving notices to withhold.",
     "(B) Provide the Franchise Tax Board with a designated address for receiving notices to withhold.",
     "(2) Once the depository institution has specified a designated address pursuant to paragraph (1), the Franchise Tax Board shall send all notices to that address unless the depository institution provides notification of another address. The Franchise Tax Board shall send all notices to withhold to a new designated address 30 days after notification.",
     "(3) Failure to verify or provide a designated address within 30 days of receiving the request shall be deemed verification of the address on the information return as the depository institution’s designated address.",
     "(c) (1) Notwithstanding Section 8112 of the Commercial Code and Section 700.130 of the Code of Civil Procedure, when the Franchise Tax Board, pursuant to this section or Section 18670.5, issues a levy upon, or requires by notice, any person, financial institution, or securities intermediary, as applicable, to withhold all, or a portion of, a financial asset for the purpose of collecting a delinquent tax liability, the person, financial institution, or securities intermediary, as defined in Section 8102 of the Commercial Code, that maintains, administers, or manages that asset on behalf of the taxpayer, or has the legal authority to accept instructions from the taxpayer as to the disposition of that asset, shall liquidate the financial asset in a commercially reasonable manner within 90 days of the issuance of the order to withhold. Within five days of liquidation, the person, financial institution, or securities intermediary, as applicable, shall remit to the Franchise Tax Board the proceeds of the liquidation, less any reasonable commissions or fees, or both, which are charged in the normal course of business.",
     "(2) If the value of the financial assets to be liquidated exceeds the tax liability, the taxpayer may, within 60 days after the service of the order to withhold upon the person, financial institution, or securities intermediary, instruct the person, financial institution, or securities intermediary as to which financial assets are to be sold to satisfy the tax liability. If the taxpayer does not provide instructions for liquidation, the person, financial institution, or securities intermediary shall liquidate the financial assets in a commercially reasonable manner and in an amount sufficient to cover the tax liability, and any reasonable commissions or fees, or both, which are charged in the normal course of business, beginning with the financial assets purchased most recently.",
     "(3) For purposes of this section, a financial asset shall include, but not be limited to, an uncertificated security, certificated security, or security entitlement as defined in Section 8102 of the Commercial Code, a security as defined in Section 8103 of the Commercial Code, or a securities account as defined in Section 8501 of the Commercial Code.",
     "(d) Any corporation or person failing to withhold the amounts due from any taxpayer and transmit them to the Franchise Tax Board after service of the notice shall be liable for those amounts. However, in the case of a depository institution, if a notice to withhold is mailed to the branch where the account is located or principal banking office, the depository institution shall be liable for a failure to withhold only to the extent that the accounts can be identified in information normally maintained at that location in the ordinary course of business."]
  -- CA:18670.5@RTC18670.5.19952221
  | .electronicBank =>
    ["(a) The Franchise Tax Board may by notice, served by magnetic media, electronic transmission, or other electronic technology, require any depository institution, as defined in Section 19 (b) of the Federal Reserve Act (12 U.S.C.A. Sec. 461(b)(1)(A)), that the Franchise Tax Board, in its sole discretion, has reason to believe may have in its possession, or under its control, any credits or other personal property or other things of value, belonging to a taxpayer, to withhold, from the credits or other personal property or other things of value, the amount of any tax, interest, or penalties due from the taxpayer and transmit that amount withheld to the Franchise Tax Board at the times that it may designate, but not less than 10 business days from receipt of the notice. The notice shall state the amount due from the taxpayer and shall be delivered or transmitted to the branch or office reported in the information returns filed with the Franchise Tax Board, or the branch or office where the credits or other property is held, or other address designated by that depository institution for purposes of the Franchise Tax Board serving notice by magnetic media, electronic transmission, or other electronic technology.",
     "(b) Any depository institution failing to withhold the amount due from the taxpayer and to transmit that amount to the Franchise Tax Board after the Franchise Tax Board provides notice to the depository institution as authorized by subdivision (a) shall be liable for those amounts only to the extent that the depository institution can identify the account by magnetic media, electronic transmission, or other electronic technology.",
     "(c) For purposes of this section, the term “address” shall include telephone or modem number, facsimile number, or any other number designated by the depository institution to receive data by electronic means."]
  -- CA:18671@RTC18671.20202971
  | .successivePayments =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the Franchise Tax Board, may, by notice, served personally, by first-class mail, or by electronic transmission or other electronic technology, require any person, officer, department of the state, or political subdivision or agency of the state including the Regents of the University of California, a city organized under a freeholder’s charter, or a political body not a subdivision or agency of the state, to withhold the amount of any tax, interest, or penalties due from a taxpayer, or the amount due from an employer or person who has failed to withhold and transmit amounts due pursuant to this article, from any payments due the taxpayer, employer, or person and from any payments becoming due the taxpayer, employer, or person after receipt of the notice. The amounts withheld shall be transmitted to the Franchise Tax Board at those times as it may designate.",
     "(b) The effect of a levy made pursuant to subdivision (a) shall be continuous from the date the notice is received until the amount due stated on the notice has been withheld, until the notice has been withdrawn, or until one year after the date the notice is received, whichever occurs first.",
     "(c) The amount required to be withheld pursuant to a notice issued under subdivision (a) is the lesser of the amount due stated on the notice, or either of the following:",
     "(1) If the taxpayer, employer, or person is not a natural person, 100 percent of the amount of each payment due or becoming due the taxpayer, employer, or person during the period the levy is in effect as provided in subdivision (b).",
     "(2) If the taxpayer, employer, or person is a natural person, 25 percent of the amount of each payment due or becoming due the taxpayer, employer, or person during the period the levy is in effect as provided in subdivision (b).",
     "(d) Any notice or document required to be served or provided in connection with the notice to withhold described in subdivision (a) may be served personally, by first-class mail, or by electronic transmission or other electronic technology.",
     "(e) Upon consent, the Franchise Tax Board may provide service by electronic transmission or other electronic technology under this section.",
     "(f) For purposes of this section, the term “payments” does not include earnings as defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
     "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural resource rights.",
     "(2) Payments or credits due or becoming due as a result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
     "(3) Any other payments or credits due or becoming due periodically as a result of an enforceable obligation to the taxpayer, employer, or person.",
     "(g) The amendments made to this section by the act adding this subdivision shall apply to notices served or provided on or after the effective date of the act."]
  -- CA:18672@RTC18672.19933126
  | .unremittedAmount =>
    ["Any employer or person failing to withhold the amount due from any taxpayer and to transmit the same to the Franchise Tax Board after service of a notice pursuant to Section 18670 or 18671 is liable for those amounts."]
  -- CA:18673@RTC18673.19999318
  | .missingEmployer =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part II of the Code of Civil Procedure, if the Franchise Tax Board determines upon receiving information from the taxpayer that his or her employer withheld earnings for taxes pursuant to Article 4 (commencing with Section 19251) of Chapter 5 and failed to remit the withheld earnings to the Franchise Tax Board, the employer shall be liable for the amount not remitted. The Franchise Tax Board’s determination shall be based on payroll documents or other substantiating evidence furnished by the taxpayer.",
     "(b) Upon its determination, the Franchise Tax Board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the Franchise Tax Board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
     "(c) If the employer fails to remit the amount withheld to the Franchise Tax Board upon notice, that amount for which the employer is liable shall be assessed, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
     "(d) When the assessment against the employer is final and due and payable, the taxpayer’s account shall be immediately credited with an amount equal to that assessed amount as though it were a payment received by the Franchise Tax Board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
     "(e) Collection against the taxpayer is stayed for both the following amount and period:",
     "(1) An amount equal to the amount determined by the Franchise Tax Board under subdivision (a).",
     "(2) The earlier of the time the credit is applied to the taxpayer’s account pursuant to subdivision (d) or the assessment against the employer is withdrawn or revised and the taxpayer is notified by the Franchise Tax Board thereof.",
     "(f) If under this section an amount that was withheld and not remitted to the Franchise Tax Board is final and due and payable by the employer and credited to the taxpayer’s account, this remedy shall be the exclusive remedy for the taxpayer to recover that amount from the employer.",
     "(g) This section shall not apply to debts, obligations, or other amounts for which an earnings withholding order or assignment is issued by the Franchise Tax Board pursuant to Article 5, 5.5, or 6 of Chapter 5 or Section 10878.",
     "(h) This section shall apply to determinations made by the Franchise Tax Board on or after the effective date of the act adding this section."]
  -- CA:18674@RTC18674.19933126
  | .agentRemittance =>
    ["(a) Any employer or person required to withhold and transmit any amount pursuant to this article shall comply with the requirement without resort to any legal or equitable action in a court of law or equity. Any employer or person paying to the Franchise Tax Board any amount required by it to be withheld is not liable therefor to the person from whom withheld unless the amount withheld is refunded to the withholding agent. However, if a depository institution, as defined in 12 U.S.C. Sec. 461(b)(1)(A) withholds and pays to the Franchise Tax Board pursuant to this article any moneys held in a deposit account in which the delinquent taxpayer and another person or persons have an interest, or in an account held in the name of a third party or parties in which the delinquent taxpayer is ultimately determined to have no interest, the depository institution paying those moneys to the Franchise Tax Board is not liable therefor to any of the persons who have an interest in the account, unless the amount withheld is refunded to the withholding agent.",
     "(b) In the case of a deposit account or accounts for which this notice to withhold applies, the depository institution shall send a notice by first-class mail to each person named on the account or accounts included in the notice from the Franchise Tax Board, provided that a current address for each person is available to the institution. This notice shall inform each person as to the reason for the hold placed on the account or accounts, the amount subject to being withheld, and the date by which this amount is to be remitted to the Franchise Tax Board. An institution may assess the account or accounts of each person receiving this notice a reasonable service charge not to exceed three dollars ($3).",
     "(c) Any employer or person required under this article to withhold payments from a taxpayer may file an action in interpleader when a bona fide dispute has arisen as to priority of lien between the tax levied under this part and that of a federal taxing agency."]
end TaxLaw.HouseholdCreditsLaw
