import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Law
open Lean

inductive Code where
  | grantJurisdictionUS7442
  | sitAtUS7445
  | evidenceRulesUS7453
  | hearingNoticeUS7458
  | publishedProofUS7462
  | administrativeAuthorityUS7470
  | spendingUS7472
  | recordChargeUS7474
  | changeSecretaryUS7484
  | concessionCA19702
  | omittedReturnCA19703
  | limitationCACA19704
  | staffUS8004
  | paidUS8005
  | exclusiveCoalUS9708
  | disregardUS9722
  | committeeCA19546
  | juriesCA19548_4
  | governmentCostsCA19562
  | statisticsCA19563
  | otherCollectionsCA19566
  | individualRecordsCA19570
  | eachFundUS6032
  | assignmentUS6038E
  | oilRecordsUS6117
  | othersUS6723
  | certificationCA19141
  | priceComparisonsUS9819
  | regulateUS9833
  | taxesAssessedOrAssessableCA12005
  | transitionalCA12202_1
  | managedOperativeCA12242
  | retaliatoryAssessCA12288
  | businessEndCA12495
  | territorialJurisdictionCA12833
  | suspensionProofCA12834
  | believedIllegalCA12952
  | antiInjunctionCA13101
  | drawFundCA13152
  | nonadmittedNameCA13201
  | suspendedCA100_05
  | residualBenefitCA97_361
  | passthroughCA98_2
  | earlierChangeCA99_2
  | collectedCA61035
  | personalDebtCA13530
  | remittanceCA13533
  | collectAsTaxCA13552
  | copyBondCA13556
  | interstateSuitCA13683
  | uniformConstructionCA13810_2
  | uniformCompromiseCA13810_3
  | uniformDomicileCA13820_11
  | titleInterstateCA13820_12
  | federalEvidenceCA13830_7
  | controllerCA14101
  | employingCA14102
  | ruleMakingCA14103
  | requestedLawCA14104
  | hearingsCA14201
  | titleLawCA16700
  | beneficiaryCA16753
  | officeCA16900
  | gstEmployeesCA16901
  | gstRegulationCA16902
  | selfAppearCA16905
  | clearedCA16950
  | successorCA482_1
  | inquiryCA484
  | insurerEvidenceCA487
  | giftCeilingUS2524
  | defaultCertificateCA23305d
  | partsCA19501
  | officesCA19502
  | boardStaffCA19505
  | temporaryCA19507
  | travelExpensesCA19508
  | faithfulStaffCA19509
  | staffOathCA19511
  | claimsToEDDCA19519
  | boardRewardCA19525
  | retentionCA19530
  | marriedLineCA19583
  | mailedFormsCA19584
  | reimburseCA19592
  | transmitCA19601
  | warrantsCA19603
  | independentCA19801
  | excludeCA23808
  | barredOrgCA24357_5
  | retainedLifeRuleCA17567
  | livestockCA24661_5
  | retainedForFirmCA24670
  | compactCA25138
  | actNameCA25139
  | publicBankCA23701aa
  | instrumentalityIncomeCA23711_5
  | noFundingTaxCA17509
  | outreach86CA189
  | payeeCA19005
  | consequencesCA19010
  | identifyMilitaryCA205_6
  | oldVehicleCA17256
  | alaskaCA24355_3
  | rentToOwnCA24355_4
  | disasterCA17279_6
  | no844CA18037_5
  | caDealerMarkCA24905_5
  | company844CA24950_5
  | noPublicLaw126CA24990_1
  | olderRevisionCA24344_7
  | educationCoordinationCA17201_7
  | debtObligationCA24363
  | surplusCA24406_6
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .grantJurisdictionUS7442 => "US:7442"
  | .sitAtUS7445 => "US:7445"
  | .evidenceRulesUS7453 => "US:7453"
  | .hearingNoticeUS7458 => "US:7458"
  | .publishedProofUS7462 => "US:7462"
  | .administrativeAuthorityUS7470 => "US:7470"
  | .spendingUS7472 => "US:7472"
  | .recordChargeUS7474 => "US:7474"
  | .changeSecretaryUS7484 => "US:7484"
  | .concessionCA19702 => "19702"
  | .omittedReturnCA19703 => "19703"
  | .limitationCACA19704 => "19704"
  | .staffUS8004 => "US:8004"
  | .paidUS8005 => "US:8005"
  | .exclusiveCoalUS9708 => "US:9708"
  | .disregardUS9722 => "US:9722"
  | .committeeCA19546 => "19546"
  | .juriesCA19548_4 => "19548.4"
  | .governmentCostsCA19562 => "19562"
  | .statisticsCA19563 => "19563"
  | .otherCollectionsCA19566 => "19566"
  | .individualRecordsCA19570 => "19570"
  | .eachFundUS6032 => "US:6032"
  | .assignmentUS6038E => "US:6038E"
  | .oilRecordsUS6117 => "US:6117"
  | .othersUS6723 => "US:6723"
  | .certificationCA19141 => "19141"
  | .priceComparisonsUS9819 => "US:9819"
  | .regulateUS9833 => "US:9833"
  | .taxesAssessedOrAssessableCA12005 => "12005"
  | .transitionalCA12202_1 => "12202.1"
  | .managedOperativeCA12242 => "12242"
  | .retaliatoryAssessCA12288 => "12288"
  | .businessEndCA12495 => "12495"
  | .territorialJurisdictionCA12833 => "12833"
  | .suspensionProofCA12834 => "12834"
  | .believedIllegalCA12952 => "12952"
  | .antiInjunctionCA13101 => "13101"
  | .drawFundCA13152 => "13152"
  | .nonadmittedNameCA13201 => "13201"
  | .suspendedCA100_05 => "100.05"
  | .residualBenefitCA97_361 => "97.361"
  | .passthroughCA98_2 => "98.2"
  | .earlierChangeCA99_2 => "99.2"
  | .collectedCA61035 => "61035"
  | .personalDebtCA13530 => "13530"
  | .remittanceCA13533 => "13533"
  | .collectAsTaxCA13552 => "13552"
  | .copyBondCA13556 => "13556"
  | .interstateSuitCA13683 => "13683"
  | .uniformConstructionCA13810_2 => "13810.2"
  | .uniformCompromiseCA13810_3 => "13810.3"
  | .uniformDomicileCA13820_11 => "13820.11"
  | .titleInterstateCA13820_12 => "13820.12"
  | .federalEvidenceCA13830_7 => "13830.7"
  | .controllerCA14101 => "14101"
  | .employingCA14102 => "14102"
  | .ruleMakingCA14103 => "14103"
  | .requestedLawCA14104 => "14104"
  | .hearingsCA14201 => "14201"
  | .titleLawCA16700 => "16700"
  | .beneficiaryCA16753 => "16753"
  | .officeCA16900 => "16900"
  | .gstEmployeesCA16901 => "16901"
  | .gstRegulationCA16902 => "16902"
  | .selfAppearCA16905 => "16905"
  | .clearedCA16950 => "16950"
  | .successorCA482_1 => "482.1"
  | .inquiryCA484 => "484"
  | .insurerEvidenceCA487 => "487"
  | .giftCeilingUS2524 => "US:2524"
  | .defaultCertificateCA23305d => "23305d"
  | .partsCA19501 => "19501"
  | .officesCA19502 => "19502"
  | .boardStaffCA19505 => "19505"
  | .temporaryCA19507 => "19507"
  | .travelExpensesCA19508 => "19508"
  | .faithfulStaffCA19509 => "19509"
  | .staffOathCA19511 => "19511"
  | .claimsToEDDCA19519 => "19519"
  | .boardRewardCA19525 => "19525"
  | .retentionCA19530 => "19530"
  | .marriedLineCA19583 => "19583"
  | .mailedFormsCA19584 => "19584"
  | .reimburseCA19592 => "19592"
  | .transmitCA19601 => "19601"
  | .warrantsCA19603 => "19603"
  | .independentCA19801 => "19801"
  | .excludeCA23808 => "23808"
  | .barredOrgCA24357_5 => "24357.5"
  | .retainedLifeRuleCA17567 => "17567"
  | .livestockCA24661_5 => "24661.5"
  | .retainedForFirmCA24670 => "24670"
  | .compactCA25138 => "25138"
  | .actNameCA25139 => "25139"
  | .publicBankCA23701aa => "23701aa"
  | .instrumentalityIncomeCA23711_5 => "23711.5"
  | .noFundingTaxCA17509 => "17509"
  | .outreach86CA189 => "189"
  | .payeeCA19005 => "19005"
  | .consequencesCA19010 => "19010"
  | .identifyMilitaryCA205_6 => "205.6"
  | .oldVehicleCA17256 => "17256"
  | .alaskaCA24355_3 => "24355.3"
  | .rentToOwnCA24355_4 => "24355.4"
  | .disasterCA17279_6 => "17279.6"
  | .no844CA18037_5 => "18037.5"
  | .caDealerMarkCA24905_5 => "24905.5"
  | .company844CA24950_5 => "24950.5"
  | .noPublicLaw126CA24990_1 => "24990.1"
  | .olderRevisionCA24344_7 => "24344.7"
  | .educationCoordinationCA17201_7 => "17201.7"
  | .debtObligationCA24363 => "24363"
  | .surplusCA24406_6 => "24406.6"

def Code.words : Code → List String
  -- US:7442
  | .grantJurisdictionUS7442 =>
    ["The Tax Court and its divisions shall have such jurisdiction as is conferred on them by this title, by chapters 1, 2, 3, and 4 of the Internal Revenue Code of 1939, by title II and title III of the Revenue Act of 1926 ( 44 Stat. 10–87 ), or by laws enacted subsequent to February 26, 1926 ."]
  -- US:7445
  | .sitAtUS7445 =>
    ["The principal office of the Tax Court shall be in the District of Columbia, but the Tax Court or any of its divisions may sit at any place within the United States."]
  -- US:7453
  | .evidenceRulesUS7453 =>
    ["Except in the case of proceedings conducted under section 7436(c) or 7463, the proceedings of the Tax Court and its divisions shall be conducted in accordance with such rules of practice and procedure (other than rules of evidence) as the Tax Court may prescribe and in accordance with the Federal Rules of Evidence."]
  -- US:7458
  | .hearingNoticeUS7458 =>
    ["Notice and opportunity to be heard upon any proceeding instituted before the Tax Court shall be given to the taxpayer and the Secretary. If an opportunity to be heard upon the proceeding is given before a division of the Tax Court, neither the taxpayer nor the Secretary shall be entitled to notice and opportunity to be heard before the Tax Court upon review, except upon a specific order of the chief judge. Hearings before the Tax Court and its divisions shall be open to the public, and the testimony, and, if the Tax Court so requires, the argument, shall be stenographically reported. The Tax Court is authorized to contract (by renewal of contract or otherwise) for the reporting of such hearings, and in such contract to fix the terms and conditions under which transcripts will be supplied by the contractor to the Tax Court and to other persons and agencies."]
  -- US:7462
  | .publishedProofUS7462 =>
    ["The Tax Court shall provide for the publication of its reports at the Government Publishing Office in such form and manner as may be best adapted for public information and use, and such authorized publication shall be competent evidence of the reports of the Tax Court therein contained in all courts of the United States and of the several States without any further proof or authentication thereof. Such reports shall be subject to sale in the same manner and upon the same terms as other public documents."]
  -- US:7470
  | .administrativeAuthorityUS7470 =>
    ["Notwithstanding any other provision of law, the Tax Court may exercise, for purposes of management, administration, and expenditure of funds of the Court, the authorities provided for such purposes by any provision of law (including any limitation with respect to such provision of law) applicable to a court of the United States (as that term is defined in section 451 of title 28 , United States Code), except to the extent that such provision of law is inconsistent with a provision of this subchapter."]
  -- US:7472
  | .spendingUS7472 =>
    ["The Tax Court is authorized to make such expenditures (including expenditures for personal services and rent at the seat of Government and elsewhere, and for law books, books of reference, and periodicals), as may be necessary efficiently to execute the functions vested in the Tax Court. Notwithstanding any other provision of law, the Tax Court is authorized to pay on behalf of its judges, age 65 or over, any increase in the cost of Federal Employees’ Group Life Insurance imposed after April 24, 1999 , that is incurred after the date of the enactment of the Pension Protection Act of 2006, including any expenses generated by such payments, as authorized by the chief judge in a manner consistent with such payments authorized by the Judicial Conference of the United States pursuant to section 604(a)(5) of title 28 , United States Code. Except as provided in section 7475, all expenditures of the Tax Court shall be allowed and paid, out of any moneys appropriated for purposes of the Tax Court, upon presentation of itemized vouchers therefor signed by the certifying officer designated by the chief judge."]
  -- US:7474
  | .recordChargeUS7474 =>
    ["The Tax Court is authorized to fix a fee, not in excess of the fee fixed by law to be charged and collected therefor by the clerks of the district courts, for comparing, or for preparing and comparing, a transcript of the record, or for copying any record, entry, or other paper and the comparison and certification thereof."]
  -- US:7484
  | .changeSecretaryUS7484 =>
    ["When the incumbent of the office of Secretary changes, no substitution of the name of his successor shall be required in proceedings pending before any appellate court reviewing the action of the Tax Court."]
  -- CA:19702@RTC19702.199387730.1
  | .concessionCA19702 =>
    ["The prosecutor may, with the consent of the Franchise Tax Board, compromise any penalty for which he or she may bring action under this chapter. The penalties provided by this chapter are additional to all other penalties provided in Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part."]
  -- CA:19703@RTC19703.19933126
  | .omittedReturnCA19703 =>
    ["The certificate of the Franchise Tax Board to the effect that a return has not been filed or that information has not been supplied as required by this part is prima facie evidence that the return has not been filed or that the information has not been supplied."]
  -- CA:19704@RTC19704.19933126
  | .limitationCACA19704 =>
    ["Any action or prosecution under this chapter shall be instituted within six years after commission of the offense."]
  -- US:8004
  | .staffUS8004 =>
    ["Except as otherwise provided by law, the Joint Committee shall have power to appoint and fix the compensation of the Chief of Staff of the Joint Committee and such experts and clerical, stenographic, and other assistants as it deems advisable."]
  -- US:8005
  | .paidUS8005 =>
    ["The expenses of the Joint Committee shall be paid one-half from the contingent fund of the Senate and one-half from the contingent fund of the House of Representatives, upon vouchers signed by the chairman or the vice chairman."]
  -- US:9708
  | .exclusiveCoalUS9708 =>
    ["All liability for contributions to the Combined Fund that arises on and after February 1, 1993 , shall be determined exclusively under this chapter, including all liability for contributions to the 1950 UMWA Benefit Plan and the 1974 UMWA Benefit Plan for coal production on and after February 1, 1993 . However, nothing in this chapter is intended to have any effect on any claims or obligations arising in connection with the 1950 UMWA Benefit Plan and the 1974 UMWA Benefit Plan as of February 1, 1993 , including claims or obligations based on the “evergreen” clause found in the language of the 1950 UMWA Benefit Plan and the 1974 UMWA Benefit Plan. This chapter shall not be construed to affect any rights of subrogation of any 1988 agreement operator with respect to contributions due to the 1950 UMWA Benefit Plan or the 1974 UMWA Benefit Plan as of February 1, 1993 ."]
  -- US:9722
  | .disregardUS9722 =>
    ["If a principal purpose of any transaction is to evade or avoid liability under this chapter, this chapter shall be applied (and such liability shall be imposed) without regard to such transaction."]
  -- CA:19546@RTC19546.19933126
  | .committeeCA19546 =>
    ["Upon request of a committee appointed by either the Assembly or the Senate, or both, any information may be furnished to the committee, but it is a misdemeanor for the committee or any member, clerk, or other officer or employee thereof to disclose in any manner any particulars of the information so furnished except to law enforcement officers for the purpose of aiding the detection or prosecution of crimes committed in violation of this part."]
  -- CA:19548.4@RTC19548.4.20202303
  | .juriesCA19548_4 =>
    ["The Franchise Tax Board shall annually furnish the jury commissioner of each county with a list of resident state tax filers, as defined in Section 197 of the Code of Civil Procedure, for the purpose of expanding jury pools."]
  -- CA:19562@RTC19562.19933126
  | .governmentCostsCA19562 =>
    ["Whenever under this part or any act heretofore or hereafter enacted, the Franchise Tax Board is required or permitted to disclose information, to furnish abstracts, or to permit access to its records, to or by any official, department, bureau, or agency of this state (including its political subdivisions), or any other state, or the United States, it may charge the official, department, bureau, or agency for the reasonable cost of its services."]
  -- CA:19563@RTC19563.199760541
  | .statisticsCA19563 =>
    ["This article does not prohibit the publication of statistics, so classified as to prevent the identification of particular reports or returns and the items thereof, or the publication of the percentage of dividends paid by any corporation that is deductible by the recipient under Part 11 (commencing with Section 23001)."]
  -- CA:19566@RTC19566.1994124210
  | .otherCollectionsCA19566 =>
    ["Any information provided to or secured by the Franchise Tax Board for purposes of administering Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) may be used by Franchise Tax Board for purposes of administering Section 10878 or Article 6 (commencing with Section 19280) of Chapter 5."]
  -- CA:19570@RTC19570.20026942
  | .individualRecordsCA19570 =>
    ["The provisions of Sections 1798.35, 1798.36, 1798.37, and Article 9 (commencing with Section 1798.45) of Chapter 1 of Title 1.8 of the Civil Code shall not be applied, directly or indirectly, to the determination of the existence or possible existence of liability (or the amount thereof) of any person for any tax, penalty, interest, fine, forfeiture, or other imposition or offense to which the provisions of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part apply."]
  -- US:6032
  | .eachFundUS6032 =>
    ["Every bank (as defined in section 581) maintaining a common trust fund shall make a return for each taxable year, stating specifically, with respect to such fund, the items of gross income and the deductions allowed by subtitle A, and shall include in the return the names and addresses of the participants who would be entitled to share in the taxable income if distributed and the amount of the proportionate share of each participant. The return shall be executed in the same manner as a return made by a corporation pursuant to the requirements of sections 6012 and 6062."]
  -- US:6038E
  | .assignmentUS6038E =>
    ["Any foreign producer that elects to make an assignment described in section 5001(c), 5041(c), or 5051(a) shall provide such information, at such time and in such manner, as the Secretary may prescribe in order to make such assignment, including information about the controlled group structure of such foreign producer."]
  -- US:6117
  | .oilRecordsUS6117 =>
    ["For inspection of records, returns, etc., concerning gasoline or lubricating oils, see section 4102."]
  -- US:6723
  | .othersUS6723 =>
    ["In the case of a failure by any person to comply with a specified information reporting requirement on or before the time prescribed therefor, such person shall pay a penalty of $50 for each such failure, but the total amount imposed on such person for all such failures during any calendar year shall not exceed $100,000."]
  -- CA:19141@RTC19141.201241928
  | .certificationCA19141 =>
    ["Upon certification by the Secretary of State pursuant to subdivision (a) of Section 2204 or subdivision (a) of Section 17713.09 of the Corporations Code, the Franchise Tax Board shall assess a penalty of two hundred fifty dollars ($250). Upon certification by the Secretary of State pursuant to subdivision (a) of Section 6810 or subdivision (a) of Section 8810 of the Corporations Code, the Franchise Tax Board shall assess a penalty of fifty dollars ($50). Any penalty assessed under this section shall be a final assessment due and payable at the time of assessment but no interest shall accrue thereon. The assessment shall be collected as other taxes, interest, and penalties are collected by the Franchise Tax Board unless the Secretary of State decertifies the name of the corporation as provided in subdivision (e) or (f) of Section 2204, subdivision (e) of Section 6810, subdivision (e) of Section 8810, or subdivision (e) of Section 17713.08, of the Corporations Code."]
  -- US:9819
  | .priceComparisonsUS9819 =>
    ["A group health plan shall offer price comparison guidance by telephone and make available on the Internet website of the plan or issuer a price comparison tool that (to the extent practicable) allows an individual enrolled under such plan, with respect to such plan year, such geographic region, and participating providers with respect to such plan or coverage, to compare the amount of cost-sharing that the individual would be responsible for paying under such plan with respect to the furnishing of a specific item or service by any such provider."]
  -- US:9833
  | .regulateUS9833 =>
    ["The Secretary, consistent with section 104 of the Health Care Portability and Accountability Act of 1996, may promulgate such regulations as may be necessary or appropriate to carry out the provisions of this chapter. The Secretary may promulgate any interim final rules as the Secretary determines are appropriate to carry out this chapter."]
  -- CA:12005@RTC12005.1974311
  | .taxesAssessedOrAssessableCA12005 =>
    ["“Taxes” means the taxes assessed and levied, or which may be assessed and levied, under the provisions of Section 28 of Article XIII of the State Constitution and of this part."]
  -- CA:12202.1@RTC12202.1.19886
  | .transitionalCA12202_1 =>
    ["Notwithstanding the rate specified by Section 12202, the gross premiums tax rate paid by insurers for any premiums collected between November 8, 1988 and January 1, 1991 shall be adjusted by the Board of Equalization in January of each year so that the gross premium tax revenues collected for each prior calendar year shall be sufficient to compensate for changes in such revenues, if any, including changes in anticipated revenues, arising from this act. In calculating the necessary adjustment, the Board of Equalization shall consider the growth in premiums in the most recent three year period, and the impact of general economic factors including, but not limited to, the inflation and interest rates."]
  -- CA:12242@RTC12242.20133310
  | .managedOperativeCA12242 =>
    ["This article shall be operative on July 1, 2012."]
  -- CA:12288@RTC12288.196144
  | .retaliatoryAssessCA12288 =>
    ["Deficiency assessments for retaliatory taxes may be made in the same manner as is provided by this part for other deficiency assessments."]
  -- CA:12495@RTC12495.20052315
  | .businessEndCA12495 =>
    ["No court shall make and enter a final discharge in bankruptcy or decree of dissolution, nor shall any county clerk or the Secretary of State file a discharge, decree, or any other document by which the term of existence of a corporation or surplus line broker’s business is reduced, or a surplus line broker’s assets are transferred to a new owner until all taxes, interest, penalties, and costs are paid and discharged."]
  -- CA:12833@RTC12833.1941113
  | .territorialJurisdictionCA12833 =>
    ["The county in which occurs any part of the attempted exercise of the powers or any part of the transaction of business has jurisdiction of the offense."]
  -- CA:12834@RTC12834.1973665
  | .suspensionProofCA12834 =>
    ["The certified copies of lists of corporations which have failed to pay the taxes, interest, and penalties imposed upon insurers transmitted by the Controller to county clerks and county recorders for filing or recording in their respective offices, or a copy of these lists certified by the Controller, are receivable in evidence in any court in lieu of the original record of suspension or forfeiture on file with the Controller, and are prima facie evidence of the truth of all statements contained."]
  -- CA:12952@RTC12952.1961740
  | .believedIllegalCA12952 =>
    ["If the commissioner discovers an amount assessed by the board which he believes to have been illegally assessed, he shall notify the board in writing of such fact, together with a statement of any information he may have concerning the correctness of the assessment."]
  -- CA:13101@RTC13101.1961740
  | .antiInjunctionCA13101 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action or proceeding in any court against this State or against any officer of the State to prevent or enjoin the assessment or collection under this part of any tax or any amount of tax required to be collected."]
  -- CA:13152@RTC13152.1961740
  | .drawFundCA13152 =>
    ["The money in the Insurance Tax Fund shall, upon order of the Controller, be drawn therefrom for refunds under this part or be transferred to the General Fund of the State."]
  -- CA:13201@RTC13201.199311423
  | .nonadmittedNameCA13201 =>
    ["This part shall be known and may be cited as the Nonadmitted Insurance Tax Law."]
  -- CA:100.05@RTC100.05.2009131
  | .suspendedCA100_05 =>
    ["Subparagraph (A) of paragraph (1) of subdivision (a) of Section 25.5 of Article XIII of the California Constitution is hereby suspended for the 2009–10 fiscal year."]
  -- CA:97.361@RTC97.361.19985281
  | .residualBenefitCA97_361 =>
    ["Any reduction amount determined for a county pursuant to subdivision (a) of Section 97.36 that is not applied to the benefit of that county in that county’s designated fiscal year, as defined in Section 97.36, may not be so applied in a later fiscal year, regardless of any increase in the amount of revenues allocated in that county to qualifying school entities as a result of the county’s adoption of the alternate procedure for the distribution of property tax levies authorized by Chapter 2 (commencing with Section 4701) of Part 8."]
  -- CA:98.2@RTC98.2.201159
  | .passthroughCA98_2 =>
    ["For the 2011–12 fiscal year, and each fiscal year thereafter, the computations provided for in Sections 98 and 98.1 shall be performed in a manner which recognizes that passthrough payments formerly required under the Community Redevelopment Law (Part 1 (commencing with Section 33000) of Division 24 of the Health and Safety Code) are continuing to be made under the authority of Part 1.85 (commencing with Section 34170) of Division 24 of the Health and Safety Code and those payments shall be recognized in the TEA calculations as though they were made under the Community Redevelopment Law. Additionally, the computations provided for in Sections 98 and 98.1 shall be performed in a manner that recognizes payments to a Redevelopment Property Tax Trust Fund, established pursuant to Section 34170.5 of the Health and Safety Code as if they were payments to a redevelopment agency as provided in subdivision (b) of Section 33670 of the Health and Safety Code."]
  -- CA:99.2@RTC99.2.199411673
  | .earlierChangeCA99_2 =>
    ["No amendment made by any chapter of the Statutes of 1980, or any year thereafter, to Section 99 of the Revenue and Taxation Code shall be construed, except as expressly provided therein, to apply to a jurisdictional change initiated, pursuant to the applicable provisions of law governing those jurisdictional changes, prior to the effective date of the amendment. The provisions of Section 99 of the Revenue and Taxation Code in effect at the time the jurisdictional change is initiated shall govern the procedures for, and exchange of, property tax revenues between local agencies whose service area or service responsibility would be altered by that jurisdictional change, provided that there shall be no duty to impound any property tax revenues."]
  -- CA:61035@RTC61035.20234261
  | .collectedCA61035 =>
    ["Beginning July 1, 2023, and on July 1 annually thereafter, moneys collected from the Individual Shared Responsibility Penalty shall be deposited into the Health Care Affordability Reserve Fund."]
  -- CA:13530@RTC13530.1982153515
  | .personalDebtCA13530 =>
    ["The tax imposed by this part shall be paid by the personal representative to the extent of assets subject to his or her control. Liability for payment of the tax continues until the tax is paid."]
  -- CA:13533@RTC13533.1982153515
  | .remittanceCA13533 =>
    ["The tax imposed by this part shall be paid to the Controller by remittance to the Treasurer."]
  -- CA:13552@RTC13552.20032212
  | .collectAsTaxCA13552 =>
    ["All interest and penalties provided in this chapter shall be treated and collected in the same manner as taxes."]
  -- CA:13556@RTC13556.1982153515
  | .copyBondCA13556 =>
    ["The bond shall be filed in the office of the clerk of the court, and a certified copy shall be immediately transmitted to the Controller."]
  -- CA:13683@RTC13683.1982153515
  | .interstateSuitCA13683 =>
    ["The Controller may bring suits in the courts of other states to collect estate taxes payable under this part. An official of another state which extends a like comity to this state may sue for the collection of similar taxes in the courts of this state. A certificate by the secretary of state of another state, under the great seal of that state, that an official thereof has authority to collect its estate or other transfer taxes is conclusive evidence of the authority of that official in any suit for the collection of those taxes in any court of this state."]
  -- CA:13810.2@RTC13810.2.1982153515
  | .uniformConstructionCA13810_2 =>
    ["This article shall be so interpreted and construed as to effectuate its general purpose to make uniform the law of those states which enact it."]
  -- CA:13810.3@RTC13810.3.1982153515
  | .uniformCompromiseCA13810_3 =>
    ["This article may be cited as the “Uniform Act on Interstate Compromise of Death Taxes.”"]
  -- CA:13820.11@RTC13820.11.1982153515
  | .uniformDomicileCA13820_11 =>
    ["This article shall be so interpreted and construed as to effectuate its general purpose to make uniform the law of those states which enact it."]
  -- CA:13820.12@RTC13820.12.1982153515
  | .titleInterstateCA13820_12 =>
    ["This article may be cited as the “Uniform Act on Interstate Arbitration of Death Taxes.”"]
  -- CA:13830.7@RTC13830.7.1982153515
  | .federalEvidenceCA13830_7 =>
    ["Whenever practicable the board shall apply the rules of evidence then prevailing in the federal courts under the federal rules of civil procedure."]
  -- CA:14101@RTC14101.1982153515
  | .controllerCA14101 =>
    ["This part shall be administered by the Controller."]
  -- CA:14102@RTC14102.1982153515
  | .employingCA14102 =>
    ["The Controller may employ those assistants, including attorneys, as may from time to time be necessary for the proper administration of this part."]
  -- CA:14103@RTC14103.1982153515
  | .ruleMakingCA14103 =>
    ["The Controller may make and enforce rules and regulations relating to the administration and enforcement of this part, and may prescribe the extent, if any, to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:14104@RTC14104.1982153515
  | .requestedLawCA14104 =>
    ["The Controller shall, without charge, distribute a copy of this part to any person who requests it."]
  -- CA:14201@RTC14201.1982153515
  | .hearingsCA14201 =>
    ["The Controller may conduct a hearing at any time or place for the purpose of determining whether a tax is due under this part."]
  -- CA:16700@RTC16700.19771079
  | .titleLawCA16700 =>
    ["This part is known as the “Generation Skipping Transfer Tax Law.”"]
  -- CA:16753@RTC16753.19771079
  | .beneficiaryCA16753 =>
    ["The tax shall be paid to the State Controller by remittance payable to the State Treasurer."]
  -- CA:16900@RTC16900.19834075
  | .officeCA16900 =>
    ["This part is administered by the Controller."]
  -- CA:16901@RTC16901.19771079
  | .gstEmployeesCA16901 =>
    ["The Controller may employ such assistants, including attorneys, as may from time to time be necessary for the proper administration of this part."]
  -- CA:16902@RTC16902.19771079
  | .gstRegulationCA16902 =>
    ["The Controller may make and enforce rules and regulations relating to the administration and enforcement of this part, and may prescribe the extent, if any, to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:16905@RTC16905.19771079
  | .selfAppearCA16905 =>
    ["The Controller on his own motion may appear in behalf of the state in any and all generation skipping transfer tax matters before any court."]
  -- CA:16950@RTC16950.19834076
  | .clearedCA16950 =>
    ["All money due under this part shall be paid to the Controller by remittance payable to the State Treasurer. The amounts received shall be deposited, after clearance of remittance, in the State Treasury to the credit of the Estate Tax Fund."]
  -- CA:482.1@RTC482.1.1981114112
  | .successorCA482_1 =>
    ["If there is a failure to file a change in ownership statement within the time required by subdivision (b) of Section 480, the successor in interest to the decedent’s property shall be subject to the applicable penalty provided in Section 482."]
  -- CA:484@RTC484.1979242
  | .inquiryCA484 =>
    ["With the exception of the penalty provision of Section 463, the provisions of Article 2 (commencing with Section 441) shall be available to the assessor for the purposes of securing change in ownership information required for assessment purposes."]
  -- CA:487@RTC487.19959333
  | .insurerEvidenceCA487 =>
    ["Any life insurance company that completes a real property transaction for which approval was obtained from the Insurance Commissioner pursuant to Section 10506 of the Insurance Code shall, upon completing that transaction, file with the assessor of the county in which the real property is located a certified copy of the application that the insurance company filed with the Insurance Commissioner with respect to the transaction."]
  -- US:2524
  | .giftCeilingUS2524 =>
    ["The deductions provided in sections 2522 and 2523 shall be allowed only to the extent that the gifts therein specified are included in the amount of gifts against which such deductions are applied."]
  -- CA:23305d@RTC23305d.199092616
  | .defaultCertificateCA23305d =>
    ["A certificate of suspension or forfeiture from the Franchise Tax Board setting forth that the suspended or forfeited taxpayer has been notified of its liability for tax or requirement to file a return under this part and that the tax has not been paid or the return has not been filed, shall constitute prima facie evidence of the facts."]
  -- CA:19501@RTC19501.19933126
  | .partsCA19501 =>
    ["The Franchise Tax Board shall administer and enforce Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), Part 11 (commencing with Section 23001), and this part. For this purpose, it may divide the state into a reasonable number of districts, in each of which a branch office or offices may be maintained during all or part of the time as may be necessary."]
  -- CA:19502@RTC19502.19933126
  | .officesCA19502 =>
    ["In the establishment of the districts and offices, the Franchise Tax Board shall give due consideration to the matter of economy of administration and service to the taxpayers."]
  -- CA:19505@RTC19505.19933126
  | .boardStaffCA19505 =>
    ["The Franchise Tax Board may appoint and remove, in the manner provided by law, those officers, agents, branch office income tax deputies, and other employees as it deems necessary. They shall have the duties and powers as the Franchise Tax Board from time to time prescribes."]
  -- CA:19507@RTC19507.19933126
  | .temporaryCA19507 =>
    ["Any temporary appointments of branch office income tax deputies and other branch office employees shall be made from eligible residents of the district in which the branch office is located."]
  -- CA:19508@RTC19508.19933126
  | .travelExpensesCA19508 =>
    ["The salaries of the personnel required by the Franchise Tax Board shall be such as it may prescribe, in the manner provided by law, and the Franchise Tax Board and its personnel shall be allowed reasonable and necessary traveling and other expenses incurred in the performance of their duties."]
  -- CA:19509@RTC19509.19933126
  | .faithfulStaffCA19509 =>
    ["The Franchise Tax Board may require officers, agents, deputies, and other employees designated by it to give bond for the faithful performance of their duties in the sum and with the sureties as it may determine. It shall pay all premiums on the bonds out of moneys appropriated for the administration of this part."]
  -- CA:19511@RTC19511.19933126
  | .staffOathCA19511 =>
    ["The Franchise Tax Board and officers and employees designated by it may administer an oath to any person or take the acknowledgment of any person in respect of any return or report required by this part or the rules and regulations of the Franchise Tax Board."]
  -- CA:19519@RTC19519.19933126
  | .claimsToEDDCA19519 =>
    ["The Franchise Tax Board shall transmit to the Director of Employment Development claims for credit or refund allowed pursuant to Section 17061 of this code and subdivision (a) of Section 1176.5 of the Unemployment Insurance Code."]
  -- CA:19525@RTC19525.19933126
  | .boardRewardCA19525 =>
    ["The Franchise Tax Board, under regulations prescribed by the Franchise Tax Board, may establish a reward program for information resulting in the identification of underreported or unreported income subject to taxes imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001). Any reward may not exceed 10 percent of the taxes collected as a result of the information provided. Any person employed by or under contract with any state or federal tax collection agency shall not be eligible for a reward provided for pursuant to this section."]
  -- CA:19530@RTC19530.19933126
  | .retentionCA19530 =>
    ["The Franchise Tax Board shall preserve reports and tax returns for three years from the due dates thereof and thereafter until it orders them to be destroyed. Information returns and other documents filed pursuant to Article 4 (commencing with Section 18631) or Article 5 (commencing with Section 18661) of Chapter 2 shall be preserved until the Franchise Tax Board orders them to be destroyed."]
  -- CA:19583@RTC19583.19933126
  | .marriedLineCA19583 =>
    ["The Franchise Tax Board shall, in preparing tax forms, include the following statement adjacent to the signature line of any income tax return required to be filed by a married individual: “It is unlawful to forge a spouse’s signature.”"]
  -- CA:19584@RTC19584.20034122
  | .mailedFormsCA19584 =>
    ["The Franchise Tax Board shall include a voter registration card with the Personal Income Tax filing forms that are mailed annually to California taxpayers."]
  -- CA:19592@RTC19592.200422610
  | .reimburseCA19592 =>
    ["All fees received by the Franchise Tax Board under this article shall be treated as reimbursement for the board’s costs."]
  -- CA:19601@RTC19601.19933126
  | .transmitCA19601 =>
    ["The Franchise Tax Board shall transmit promptly to the Treasurer all moneys and remittances received by it under this part. It shall at the same time furnish copies of the schedules covering the transmittals to the Controller."]
  -- CA:19603@RTC19603.19933126
  | .warrantsCA19603 =>
    ["The balance of the moneys in the Personal Income Tax Fund shall, upon order of the Controller, be drawn therefrom for the purpose of making refunds under this part or be transferred to the General Fund. All undelivered refund warrants shall be redeposited in the Personal Income Tax Fund upon receipt by the Controller."]
  -- CA:19801@RTC19801.19933126
  | .independentCA19801 =>
    ["In the determination of any issue of law or fact under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, neither the Franchise Tax Board nor any officer or agency having any administrative duties under this part nor any court is bound by the determination of any other officer or administrative agency of the state."]
  -- CA:23808@RTC23808.19881164
  | .excludeCA23808 =>
    ["Sections 1373 and 1379 of the Internal Revenue Code shall not be applicable."]
  -- CA:24357.5@RTC24357.5.198493829
  | .barredOrgCA24357_5 =>
    ["No deduction shall be allowed under Section 24357 for a contribution to or for the use of an organization or trust described in Section 4948(c)(4) of the Internal Revenue Code."]
  -- CA:17567@RTC17567.202523156
  | .retainedLifeRuleCA17567 =>
    ["The amendments to Section 453B(e) of the Internal Revenue Code as enacted by Section 13512(b)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to the repeal of the small life insurance company deduction, shall not apply."]
  -- CA:24661.5@RTC24661.5.2025231111
  | .livestockCA24661_5 =>
    ["Section 451(g)(3) of the Internal Revenue Code, relating to special election rule, is modified by substituting the phrase “subdivision (b) of Section 24949.1” in lieu of the phrase “section 1033(e)(2)” contained therein."]
  -- CA:24670@RTC24670.2025231113
  | .retainedForFirmCA24670 =>
    ["The amendments to Section 453B(e) of the Internal Revenue Code as enacted by Section 13512(b)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to the repeal of the small life insurance company deduction, shall not apply."]
  -- CA:25138@RTC25138.19741381
  | .compactCA25138 =>
    ["This act shall be so construed as to effectuate its general purpose to make uniform the law of those states which enact it. Enactment of Article IV of the Multistate Tax Compact (as set forth in Section 38006 of the code) pertaining to the allocation and apportionment of income shall be construed as a reenactment of Sections 25120 to 25137, inclusive, without any inference that a change in interpretation is implied by such enactment."]
  -- CA:25139@RTC25139.19662
  | .actNameCA25139 =>
    ["Sections 25120 to 25139, inclusive, may be cited as the Uniform Division of Income for Tax Purposes Act."]
  -- CA:23701aa@RTC23701aa.201944217
  | .publicBankCA23701aa =>
    ["A public bank as defined in Section 57600 of the Government Code. In addition, a public bank is exempt from all other taxes and licenses, state, county, and municipal, imposed upon a public bank, local utility user taxes, sales and use taxes, state energy resources surcharges, state emergency telephone users surcharges, motor vehicle and other vehicle registration license fees, and any other tax or license fee imposed by the state upon vehicles, motor vehicles, or the operation thereof."]
  -- CA:23711.5@RTC23711.5.20034558
  | .instrumentalityIncomeCA23711_5 =>
    ["The Golden State Scholarshare Trust, established pursuant to Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code, is an instrumentality of this state and the income of the Scholarshare trust shall be exempt from taxes imposed under this part. The Scholarshare trust is established and shall be maintained as a qualified state tuition program as defined in Section 529 of the Internal Revenue Code."]
  -- CA:17509@RTC17509.200318512
  | .noFundingTaxCA17509 =>
    ["Sections 413(b)(6) and 413(c)(5) of the Internal Revenue Code, relating to liability for funding tax, do not apply."]
  -- CA:189@RTC189.1986163
  | .outreach86CA189 =>
    ["Each eligible county shall make every reasonable effort to inform eligible property owners of the benefits provided by this chapter."]
  -- CA:19005@RTC19005.19992032
  | .payeeCA19005 =>
    ["The tax, and any interest and penalties, shall be paid to the Franchise Tax Board. Except as provided in Section 19011 with respect to an electronic funds transfer, remittances may be in the form of a check, payable in United States funds to the Franchise Tax Board, at the time and in the manner as the Franchise Tax Board may prescribe or, notwithstanding Title 1.3 (commencing with Section 1747) of Part 4 of Title 3 of the Civil Code, in the form of a credit card or other payment device as defined in Chapter 2.6 (commencing with Section 6160) of the Government Code, at the time and in the manner that the Franchise Tax Board may prescribe. If a check or credit card remittance is not paid by the bank on which it is drawn, the taxpayer tendering the check or credit card remittance remains liable for the payment of the tax, and all interest and penalties, as if the check or credit card remittance had not been tendered."]
  -- CA:19010@RTC19010.19933126
  | .consequencesCA19010 =>
    ["Unless otherwise provided, any provision of this part that relates to the assessment and collection of tax shall also apply to the assessment and collection of estimated tax."]
  -- CA:205.6@RTC205.6.20092043
  | .identifyMilitaryCA205_6 =>
    ["In order to prevent duplications of the disabled veterans’ property tax exemption within the state and improper overlapping with other benefits provided by law, county assessors may supply information from disabled veterans’ property tax exemption claims and county records as is specified by written request of the board necessary to fully identify all disabled veterans’ property tax exemption claims allowed by the assessors. The board may specify that the information include all or a part of the names and social security numbers of claimants and spouses and the identity and location of the dwelling to which the exemption applies. The information may be required in the form of data-processing media or other media and in such format as is compatible with the recordkeeping processes of the counties and the auditing procedures of the state."]
  -- CA:17256@RTC17256.200569132
  | .oldVehicleCA17256 =>
    ["Section 179A of the Internal Revenue Code, relating to deduction for clean-fuel vehicles and certain refueling property, shall not apply."]
  -- CA:24355.3@RTC24355.3.201686293
  | .alaskaCA24355_3 =>
    ["For purposes of computing the depreciation deduction pursuant to Section 24349, the useful life of any Alaska natural gas pipeline, as defined in Section 168(i)(16) of the Internal Revenue Code, shall be seven years."]
  -- CA:24355.4@RTC24355.4.199832280
  | .rentToOwnCA24355_4 =>
    ["For purposes of computing the depreciation deduction under Section 24349, a class life of four years shall be used for any qualified rent-to-own property as defined in Section 168(i)(14) of the Internal Revenue Code."]
  -- CA:17279.6@RTC17279.6.20101429
  | .disasterCA17279_6 =>
    ["Section 198A of the Internal Revenue Code, relating to expensing of qualified disaster expenses, shall not apply."]
  -- CA:18037.5@RTC18037.5.20101437
  | .no844CA18037_5 =>
    ["The amendments made by Section 844 of the Pension Protection Act of 2006 (Public Law 109-280) to Section 1035 of the Internal Revenue Code, shall not apply."]
  -- CA:24905.5@RTC24905.5.2000862199
  | .caDealerMarkCA24905_5 =>
    ["For each taxable year beginning on or after January 1, 1997, the amendments made to Section 988 of the Internal Revenue Code by Section 13223 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to mark to market accounting method for securities dealers, shall apply."]
  -- CA:24950.5@RTC24950.5.20101479
  | .company844CA24950_5 =>
    ["The amendments made by Section 844 of the Pension Protection Act of 2006 (Public Law 109-280) to Section 1035 of the Internal Revenue Code shall not apply."]
  -- CA:24990.1@RTC24990.1.2025231117
  | .noPublicLaw126CA24990_1 =>
    ["The amendments made by Section 126(a) of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 1202(a)(4) of the Internal Revenue Code, relating to 100 percent exclusion for stock acquired during certain periods in 2010 and thereafter, shall not apply."]
  -- CA:24344.7@RTC24344.7.2000862127
  | .olderRevisionCA24344_7 =>
    ["The amendments to Section 163 of the Internal Revenue Code made by Section 13228 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to modification to limitation on deduction for certain interest, shall apply to taxable years beginning on or after January 1, 1996."]
  -- CA:17201.7@RTC17201.7.20215574
  | .educationCoordinationCA17201_7 =>
    ["The amendments made by Section 302(b)(2) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 221(e)(1) of the Internal Revenue Code, relating to coordination with deduction for student loan interest, shall apply."]
  -- CA:24363@RTC24363.2000862150
  | .debtObligationCA24363 =>
    ["For purposes of Sections 24360 to 24363.5, inclusive, the term “bond” means any bond, debenture, note, or certificate or other evidence of indebtedness, but does not include any such obligation which constitutes stock in trade of the taxpayer or any such obligation of a kind which would properly be included in the inventory of the taxpayer if on hand at the close of the taxable year, or any such obligation held by the taxpayer primarily for sale to customers in the ordinary course of its trade or business."]
  -- CA:24406.6@RTC24406.6.200569165
  | .surplusCA24406_6 =>
    ["For purposes of Section 24373.5, and Sections 24404 to 24406.5, inclusive, net earnings shall not be reduced by amounts paid during the year as dividends on capital stock or other proprietary capital interests of the organization to the extent that the articles of incorporation, bylaws of the organization, or other contract with patrons provide that those dividends are in addition to amounts otherwise payable to patrons that are derived from business done for or with patrons during the taxable year."]
end TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Law
