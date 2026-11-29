import TaxLaw.OnePublicFirm
namespace TaxLaw.ConstructionLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | placement
  | see5
  | see37
  | see226
  | see878
  | see885
  | see2046
  | see4084
  | see4227
  | see4405
  | see4414
  | see4484
  | see5003
  | see5045
  | see5068
  | see5182
  | see5216
  | see5244
  | see5403
  | see5512
  | see5558
  | see5663
  | see6117
  | see6207
  | see6216
  | see6422
  | see6533
  | see6612
  | see6864
  | see6904
  | see7012
  | see7103
  | see7124
  | see7328
  | see7410
  | see7487
  | see9834
  | see6040
  | see6327
  | see6344
  | see6504
  | see6515
  | see7437
  | see7465
  | see7613
  | see7655
  | conservation
  | habitat
  | priority
  | companyPriority
  | halves
  | companyHalf
  | taxLevel
  | oldLimit
  | oldCompanyLimit
  | revised
  | revisedCorp
  | deferredP
  | deferredC
  | seventy
  | seventyCorp
  | personNamePart
  | companyNamePart
  | personMeaning
  | companyMeaning
  | companyChapter
  | companyFrame
  | companyRegulate
  | companyInChapter
  | personBoard
  | companyBoard
  | personCounsel
  | companyCounsel
  | personWithhold
  | personArmed
  | personTaxpayer
  | companyLiable
  | personIndividual
  | personFiduciary
  | personPerson
  | personVenture
  | personOrganization
  | personWhichPlace
  | personOffice
  | personHistorical
  | companyHistorical
  | personStates
  | firmStates
  | foreignPlace
  | personClosing
  | companyClosing
  | personPartialYear
  | companyPeriod
  | personPaid
  | companyPaid
  | personFirstDate
  | personEffective
  | companyEffective
  | personPrice
  | personContinued
  | companyContinued
  | personRepeal
  | companyRepeal
  | personOldBasis
  | companyOldBasis
  | personEarlier
  | companyEarlier
  | personCaption
  | companyCaption
  | personSeverable
  | companySeverable
  | personNotify
  | companyNotify
  | personRelated
  | companyRelated
  | earnedYear
  | ancient
  | businessEarlier
  | specifiedC
  | relatedC
  | entities
  | bank
  | banking
  | ordinaryPlus
  | ordinaryMinus
  | sources
  | propertyIncome
  | publicFirm
  | personalFirm
  | corporateFirm
  | budget25
  | companyBudget25
  | personal25
  | corp25
  | priorFirm
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:7806
  | .placement =>
    ["The cross references in this title to other portions of the title, or other provisions of law, where the word “see” is used, are made only for convenience, and shall be given no legal effect.",
     "No inference, implication, or presumption of legislative construction shall be drawn or made by reason of the location or grouping of any particular section or provision or portion of this title, nor shall any table of contents, table of cross references, or similar outline, analysis, or descriptive matter relating to the contents of this title be given any legal effect. The preceding sentence also applies to the sidenotes and ancillary tables contained in the various prints of this Act before its enactment into law."]
  -- US:5
  | .see5 =>
    ["For rates of tax on nonresident aliens, see section 871.",
     "For doubling of tax on citizens of certain foreign countries, see section 891.",
     "For rate of withholding in the case of nonresident aliens, see section 1441.",
     "For alternative minimum tax, see section 55.",
     "For limitation on tax in case of income of members of Armed Forces, astronauts, and victims of certain terrorist attacks on death, see section 692.",
     "For computation of tax where taxpayer restores substantial amount held under claim of right, see section 1341."]
  -- US:37
  | .see37 =>
    ["For credit against the tax imposed by this subtitle for overpayments of tax, see section 6401."]
  -- US:226
  | .see226 =>
    ["For deductions in respect of a decedent, see section 691."]
  -- US:878
  | .see878 =>
    ["For special provisions relating to foreign educational, charitable, and other exempt organizations, see sections 512(a) and 4948."]
  -- US:885
  | .see885 =>
    ["For special provisions relating to foreign corporations carrying on an insurance business within the United States, see section 842.",
     "For rules applicable in determining whether any foreign corporation is engaged in trade or business within the United States, see section 864(b).",
     "For adjustment of tax in case of corporations of certain foreign countries, see section 896.",
     "For allowance of credit against the tax in case of a foreign corporation having income effectively connected with the conduct of a trade or business within the United States, see section 906.",
     "For withholding at source of tax on income of foreign corporations, see section 1442."]
  -- US:2046
  | .see2046 =>
    ["For provisions relating to the effect of a qualified disclaimer for purposes of this chapter, see section 2518."]
  -- US:4084
  | .see4084 =>
    ["For provisions to relieve farmers from excise tax in the case of gasoline used on the farm for farming purposes, see section 6420.",
     "For provisions to relieve purchasers of gasoline from excise tax in the case of gasoline used for certain nonhighway purposes, used by local transit systems, or sold for certain exempt purposes, see section 6421.",
     "For provisions to relieve purchasers from excise tax in the case of taxable fuel not used for taxable purposes, see section 6427."]
  -- US:4227
  | .see4227 =>
    ["For exception for a sale to an Indian tribal government (or its subdivision) for the exclusive use of an Indian tribal government (or its subdivision), see section 7871."]
  -- US:4405
  | .see4405 =>
    ["For penalties and other administrative provisions applicable to this subchapter, see sections 4421 to 4423, inclusive; and subtitle F."]
  -- US:4414
  | .see4414 =>
    ["For penalties and other general and administrative provisions applicable to this subchapter, see sections 4421 to 4423, inclusive; and subtitle F."]
  -- US:4484
  | .see4484 =>
    ["For penalties and administrative provisions applicable to this subchapter, see subtitle F.",
     "For exemption for uses by Indian tribal governments (or their subdivisions), see section 7871."]
  -- US:5003
  | .see5003 =>
    ["For provisions authorizing the withdrawal of distilled spirits free of tax for use by Federal or State agencies, see sections 5214(a)(2) and 5313.",
     "For provisions authorizing the withdrawal of distilled spirits free of tax by nonprofit educational organizations, scientific universities or colleges of learning, laboratories, hospitals, blood banks, sanitariums, and charitable clinics, see section 5214(a)(3).",
     "For provisions authorizing the withdrawal of certain imported distilled spirits from customs custody without payment of tax, see section 5232.",
     "For provisions authorizing the withdrawal of denatured distilled spirits free of tax, see section 5214(a)(1).",
     "For provisions exempting from tax distilled spirits for use in production of vinegar by the vaporizing process, see section 5505(j).",
     "For provisions relating to the withdrawal of wine spirits without payment of tax for use in the production of wine, see section 5373.",
     "For provisions exempting from tax volatile fruit-flavor concentrates, see section 5511.",
     "For provisions authorizing the withdrawal of distilled spirits from bonded premises without payment of tax for export, see section 5214(a)(4).",
     "For provisions authorizing withdrawal of distilled spirits without payment of tax to customs bonded warehouses for export, see section 5214(a)(9).",
     "For provisions relating to withdrawal of distilled spirits without payment of tax as supplies for certain vessels and aircraft, see 19 U.S.C. 1309 .",
     "For provisions authorizing regulations for withdrawal of distilled spirits for use of United States free of tax, see section 7510.",
     "For provisions relating to withdrawal of distilled spirits without payment of tax to foreign-trade zones, see 19 U.S.C. 81c .",
     "For provisions relating to exemption from tax of taxable articles going into the possessions of the United States, see section 7653(b).",
     "For provisions authorizing the withdrawal of distilled spirits without payment of tax for use in certain research, development, or testing, see section 5214(a)(10).",
     "For provisions authorizing the withdrawal of distilled spirits without payment of tax for transfer to manufacturing bonded warehouses for manufacturing for export, see section 5214(a)(6).",
     "For provisions authorizing the withdrawal of articles from the bonded premises of a distilled spirits plant free of tax when contained in an article, see section 5214(a)(11).",
     "For provisions relating to allowance for certain losses in bond, see section 5008(a)."]
  -- US:5045
  | .see5045 =>
    ["For provisions relating to the establishment and operation of wineries, see subchapter F, and for penalties pertaining to wine, see subchapter J."]
  -- US:5068
  | .see5068 =>
    ["For general administrative provisions applicable to the assessment, collection, refund, etc., of taxes, see subtitle F."]
  -- US:5182
  | .see5182 =>
    ["For provisions requiring recordkeeping by wholesale liquor dealers, see section 5121, and by retail liquor dealers, see section 5122."]
  -- US:5216
  | .see5216 =>
    ["For general provisions relating to operations on bonded premises see part I of this subchapter."]
  -- US:5244
  | .see5244 =>
    ["For provisions authorizing the withdrawal from the bonded premises of a distilled spirits plant of denatured distilled spirits, see section 5214(a)(1).",
     "For provisions requiring a permit to procure specially denatured distilled spirits, see section 5271."]
  -- US:5403
  | .see5403 =>
    ["For authority of Secretary to disapprove brewers’ bonds, see section 5551.",
     "For authority of Secretary to require the installation and use of meters, tanks, and other apparatus, see section 5552.",
     "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code."]
  -- US:5512
  | .see5512 =>
    ["For applicability of all provisions of this chapter pertaining to distilled spirits and wines, including those requiring payment of tax, to volatile fruit-flavor concentrates sold, transported, or used in violation of law or regulations, see section 5001(a)(6)."]
  -- US:5558
  | .see5558 =>
    ["For provisions relating to the authority of internal revenue enforcement officers, see section 7608."]
  -- US:5663
  | .see5663 =>
    ["For penalties of common application pertaining to liquors, including wines, see part IV."]
  -- US:6117
  | .see6117 =>
    ["For inspection of records, returns, etc., concerning gasoline or lubricating oils, see section 4102."]
  -- US:6207
  | .see6207 =>
    ["For prohibition of suits to restrain assessment of any tax, see section 7421.",
     "For prohibition of assessment of taxes against insolvent banks, see section 7507.",
     "For assessment where property subject to tax has been sold in a distraint proceeding without the tax having been assessed prior to such sale, see section 6342.",
     "For assessment with respect to taxes required to be paid by chapter 52, see section 5703.",
     "For assessment in case of distilled spirits removed from place where distilled and not deposited in bonded warehouse, see section 5006(c).",
     "For period of limitation upon assessment, see chapter 66."]
  -- US:6216
  | .see6216 =>
    ["For procedures relating to receivership proceedings, see subchapter B of chapter 70.",
     "For procedures relating to jeopardy assessments, see subchapter A of chapter 70.",
     "For procedures relating to claims against transferees and fiduciaries, see chapter 71.",
     "For procedures relating to partnership items, see subchapter C."]
  -- US:6422
  | .see6422 =>
    ["For limitations on credits and refunds, see subchapter B of chapter 66.",
     "For overpayment in case of adjustments to accrued foreign taxes, see section 905(c).",
     "For credit or refund in case of deficiency dividends paid by a personal holding company, see section 547.",
     "For refund, credit, or abatement of amounts disallowed by courts upon review of Tax Court decision, see section 7486.",
     "For refund or redemption of stamps, see chapter 69.",
     "For abatement, credit, or refund in case of jeopardy assessments, see chapter 70.",
     "For restrictions on transfers and assignments of claims against the United States, see section 3727 of title 31 , United States Code.",
     "For set-off of claims against amounts due the United States, see section 3728 of title 31 , United States Code.",
     "For special provisions relating to alcohol and tobacco taxes, see subtitle E.",
     "For credit or refund in case of deficiency dividends paid by a regulated investment company or real estate investment trust, see section 860."]
  -- US:6533
  | .see6533 =>
    ["For period of limitation in respect of civil actions for fines, penalties, and forfeitures, see section 2462 of Title 28 of the United States Code.",
     "For extensions of time by reason of armed service in a combat zone, see section 7508.",
     "For suspension of running of statute until 3 years after termination of hostilities, see section 3287 of Title 18 ."]
  -- US:6612
  | .see6612 =>
    ["For interest on judgments for overpayments, see 28 U.S.C. 2411(a) .",
     "For provisions prohibiting interest on certain adjustments in tax, see section 6413(a).",
     "For other restrictions on interest, see sections 2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)."]
  -- US:6864
  | .see6864 =>
    ["For termination of extensions of time for payment of income tax granted to corporations expecting carrybacks in case of jeopardy, see section 6164(h)."]
  -- US:6904
  | .see6904 =>
    ["For prohibition of suits to restrain enforcement of liability of transferee, or fiduciary, see section 7421(b)."]
  -- US:7012
  | .see7012 =>
    ["For provisions relating to registration in connection with firearms, see sections 5802, 5841, and 5861.",
     "For special rules with respect to registration by persons engaged in receiving wagers, see section 4412.",
     "For provisions relating to registration in relation to the taxes on gasoline and diesel fuel, see section 4101.",
     "For provisions relating to registration by dealers in distilled spirits, wines, and beer, see section 5124.",
     "For penalty for failure to register, see section 7272.",
     "For other penalties for failure to register with respect to wagering, see section 7262."]
  -- US:7103
  | .see7103 =>
    ["For bond where time to pay tax or deficiency has been extended, see section 6165.",
     "For bond to stay collection of a jeopardy assessment, see section 6863.",
     "For bond to stay assessment and collection prior to review of a Tax Court decision, see section 7485.",
     "For a bond to stay collection of a penalty assessed under section 6672, see section 6672(b).",
     "For bond in case of an election to postpone payment of estate tax where the value of a reversionary or remainder interest is included in the gross estate, see section 6165.",
     "For the release of the lien provided for in section 6325 by furnishing the Secretary a bond, see section 6325(a)(2).",
     "For bond to obtain release of perishable goods which have been seized under forfeiture proceeding, see section 7324(3).",
     "For bond to release perishable goods under levy, see section 6336.",
     "For bond executed by claimant of seized goods valued at $100,000 or less, see section 7325(3).",
     "For bond as a condition precedent to the allowance of the credit for accrued foreign taxes, see section 905(c).",
     "For bonds relating to alcohol and tobacco taxes, see generally subtitle E."]
  -- US:7124
  | .see7124 =>
    ["For criminal penalties for concealment of property, false statement, or falsifying and destroying records, in connection with any closing agreement, compromise, or offer of compromise, see section 7206."]
  -- US:7328
  | .see7328 =>
    ["For the issuance of certificates of probable cause relieving officers making seizures of responsibility for damages, see 28 U. S. C. 2465.",
     "For provisions relating to forfeitures generally in connection with alcohol taxes, see chapter 51.",
     "For provisions relating to forfeitures generally in connection with tobacco taxes, see chapter 52.",
     "For provisions relating to forfeitures generally in connection with taxes on certain firearms, see chapter 53."]
  -- US:7410
  | .see7410 =>
    ["For provisions for collecting taxes in general, see chapter 64.",
     "For venue in a civil action for the collection of any tax, see section 1396 of Title 28 of the United States Code.",
     "For venue of a proceeding for the recovery of any fine, penalty, or forfeiture, see section 1395 of Title 28 of the United States Code."]
  -- US:7487
  | .see7487 =>
    ["For nonreviewability of Tax Court decisions in small claims cases, see section 7463(b).",
     "For authority of the Tax Court to fix fees for transcript of records, see section 7474."]
  -- US:9834
  | .see9834 =>
    ["For the imposition of tax on any failure of a group health plan to meet the requirements of this chapter, see section 4980D."]
  -- US:6040
  | .see6040 =>
    ["For the notice required of persons acting in a fiduciary capacity for taxpayers or for transferees, see sections 6212, 6901(g), and 6903.",
     "For application by fiduciary for determination of tax and discharge from personal liability therefor, see section 2204.",
     "For the notice required of taxpayers for redetermination of taxes claimed as credits, see sections 905(c) and 2016.",
     "For exemption certificates required to be furnished to employers by employees, see section 3402(f)(2), (3), (4), and (5).",
     "For receipts, constituting information returns, required to be furnished to employees, see section 6051.",
     "Repealed. Pub. L. 89–44, title III, § 305(b) , June 21, 1965 , 79 Stat. 148 ]",
     "For information required with respect to the redemption of stamps, see section 6805.",
     "For the statement required to be filed by a corporation expecting a net operating loss carryback or unused excess profits credit carryback, see section 6164.",
     "For the application, which a taxpayer may file for a tentative carryback adjustment of income taxes, see section 6411."]
  -- US:6327
  | .see6327 =>
    ["For lien in case of tax on distilled spirits, see section 5004.",
     "For exclusion of tax liability from discharge in cases under title 11 of the United States Code, see section 523 of such title 11.",
     "For recognition of tax liens in cases under title 11 of the United States Code, see sections 545 and 724 of such title 11.",
     "For collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code, see section 1328 of such title 11.",
     "For provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have a claim upon the premises involved, see section 2410 of Title 28 of the United States Code.",
     "For priority of lien of the United States in case of insolvency, see section 3713(a) of title 31 , United States Code."]
  -- US:6344
  | .see6344 =>
    ["For period within which levy may be begun in case of—",
     "Income, estate, and gift taxes, and taxes imposed by chapter 41, 42, 43, or 44, see sections 6502(a) and 6503(a)(1).",
     "Employment and miscellaneous excise taxes, see section 6502(a).",
     "For distraint proceedings against delinquent internal revenue officers, see section 7804(c).",
     "For provisions relating to—",
     "Stamps, marks and brands, see section 6807.",
     "Administration of real estate acquired by the United States, see section 7506."]
  -- US:6504
  | .see6504 =>
    ["For limitation period in case of—",
     "Adjustments to accrued foreign taxes, see section 905(c).",
     "Change of treatment with respect to itemized deductions where taxpayer and his spouse make separate returns, see section 63(e)(3).",
     "Involuntary conversion of property, see section 1033(a)(2)(C) and (D).",
     "Application by fiduciary for discharge from personal liability for estate tax, see section 2204.",
     "Insolvent banks and trust companies, see section 7507.",
     "Service in a combat zone, etc., see section 7508.",
     "Claims against transferees and fiduciaries, see chapter 71.",
     "Assessments to recover excessive amounts paid under section 6420 (relating to gasoline used on farms), 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), or 6427 (relating to fuels not used for taxable purposes) and assessments of civil penalties under section 6675 for excessive claims under section 6420, 6421, or 6427, see section 6206.",
     "Assessment and collection of interest, see section 6601(g).",
     "Assessment of civil penalties under section 6694 or 6695, see section 6696(d)(1)."]
  -- US:6515
  | .see6515 =>
    ["For limitations in case of—",
     "Deficiency dividends of a personal holding company, see section 547.",
     "Tentative carry-back adjustments, see section 6411.",
     "Service in a combat zone, etc., see section 7508.",
     "Suits for refund by taxpayers, see section 6532(a).",
     "Deficiency dividends of a regulated investment company or real estate investment trust, see section 860."]
  -- US:7437
  | .see7437 =>
    ["For determination of amount of any tax, additions to tax, etc., in title 11 cases, see section 505 of title 11 of the United States Code.",
     "For exclusion of tax liability from discharge in cases under title 11 of the United States Code, see section 523 of such title 11.",
     "For recognition of tax liens in cases under title 11 of the United States Code, see sections 545 and 724 of such title 11.",
     "For collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code, see section 1328 of such title 11.",
     "For provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have claim upon the premises involved, see section 2410 of Title 28 of the United States Code.",
     "For priority of lien of the United States in case of insolvency, see section 3713(a) of title 31 , United States Code.",
     "For interest on judgments for overpayments, see section 2411(a) of Title 28 of the United States Code.",
     "For review of a Tax Court decision, see section 7482.",
     "For statute prohibiting suits to replevy property taken under revenue laws, see section 2463 of Title 28 of the United States Code."]
  -- US:7465
  | .see7465 =>
    ["For rules of burden of proof in transferee proceedings, see section 6902(a).",
     "For authority of Tax Court to prescribe rules by which a transferee of property of a taxpayer shall be entitled to examine books, records and other evidence, see section 6902(b)."]
  -- US:7613
  | .see7613 =>
    ["For inspection of books, papers, records, or other data in the case of—",
     "Wagering, see section 4423.",
     "Alcohol, tobacco, and firearms taxes, see subtitle E.",
     "For provisions relating to—",
     "Searches and seizures, see Rule 41 of the Federal Rules of Criminal Procedure.",
     "Issuance of search warrants with respect to subtitle E, see section 5557.",
     "Search warrants with respect to property used in violation of the internal revenue laws, see section 7302."]
  -- US:7655
  | .see7655 =>
    ["For provisions imposing tax in possessions, see—",
     "Chapter 2, relating to self-employment tax;",
     "Chapter 21, relating to the tax under the Federal Insurance Contributions Act.",
     "For other provisions relating to possessions of the United States, see—",
     "Section 931, relating to income tax on residents of Guam, American Samoa, or the Northern Mariana Islands;",
     "Section 933, relating to income tax on residents of Puerto Rico."]
  -- CA:17053.30@RTC17053.30.20214191
  | .conservation =>
    ["(a) There shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount equal to 55 percent of the fair market value of any qualified contribution made on or after January 1, 2000, and not later than June 30, 2008, on or after January 1, 2010, and not later than June 30, 2020, and on or after January 1, 2021, and not later than June 30, 2026, by the taxpayer during the taxable year to the state, any local government, or any designated nonprofit organization, pursuant to Division 28 (commencing with Section 37000) of the Public Resources Code.",
     "(b) For purposes of this section, “qualified contribution” means a contribution of property, as defined in Section 37002 of the Public Resources Code, that has been approved for acceptance by the Wildlife Conservation Board pursuant to Division 28 (commencing with Section 37000) of the Public Resources Code.",
     "(c) In the case of any pass-thru entity, the fair market value of any qualified contribution approved for acceptance under Division 28 (commencing with Section 37000) of the Public Resources Code shall be passed through to the partners or shareholders of the pass-thru entity in accordance with their interest in the pass-thru entity as of the date of the qualified contribution. For purposes of this subdivision, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
     "(d) (1) For a qualified contribution made on or after January 1, 2000, and before January 1, 2015, if the credit allowed by this section exceeds the “net tax,” the excess may be carried over to reduce the “net tax” in the following year, and the succeeding seven years if necessary, until the credit is exhausted.",
     "(2) For a qualified contribution made on or after January 1, 2015, if the credit allowed by this section exceeds the “net tax,” the excess may be carried over to reduce the “net tax” in the following year, and the succeeding 14 years if necessary, until the credit is exhausted.",
     "(e) This credit shall be in lieu of any other credit or deduction that the taxpayer may otherwise claim pursuant to this part with respect to the property or any interest therein that is contributed."]
  -- CA:23630@RTC23630.20214192
  | .habitat =>
    ["(a) There shall be allowed as a credit against the “tax,” as defined in Section 23036, an amount equal to 55 percent of the fair market value of any qualified contribution made on or after January 1, 2000, and not later than June 30, 2008, on or after January 1, 2010, and not later than June 30, 2020, and on or after January 1, 2021, and not later than June 30, 2026, by the taxpayer during the taxable year to the state, any local government, or any designated nonprofit organization, pursuant to Division 28 (commencing with Section 37000) of the Public Resources Code.",
     "(b) For purposes of this section, “qualified contribution” means a contribution of property, as defined in Section 37002 of the Public Resources Code, that has been approved for acceptance by the Wildlife Conservation Board pursuant to Division 28 (commencing with Section 37000) of the Public Resources Code.",
     "(c) In the case of any pass-thru entity, the fair market value of any qualified contribution approved for acceptance under Division 28 (commencing with Section 37000) of the Public Resources Code shall be passed through to the partners or shareholders of the pass-thru entity in accordance with their interest in the pass-thru entity as of the date of the qualified contribution. For purposes of this subdivision, the term “pass-thru entity” means any partnership or “S” corporation.",
     "(d) (1) For a qualified contribution made on or after January 1, 2000, and before January 1, 2015, if the credit allowed by this section exceeds the “tax,” the excess may be carried over to reduce the “tax” in the following year, and the succeeding seven years if necessary, until the credit is exhausted.",
     "(2) For a qualified contribution made on or after January 1, 2015, if the credit allowed by this section exceeds the “tax,” the excess may be carried over to reduce the “tax” in the following year, and the succeeding 14 years if necessary, until the credit is exhausted.",
     "(e) This credit shall be in lieu of any other credit or deduction that the taxpayer may otherwise claim pursuant to this part with respect to the property or any interest therein that is contributed."]
  -- CA:17039.1@RTC17039.1.20001132
  | .priority =>
    ["Notwithstanding Section 17039 or any other provision in this part to the contrary, the credit allowed by Section 17053.30 (relating to natural heritage) may reduce the tax imposed under Section 17041 or 17048 plus the tax imposed under Section 17504 (relating to the separate tax lump-sum distributions) below the tentative minimum tax, as defined by Section 17062, but only after allowance of the credit allowed by Section 17063."]
  -- CA:23036.1@RTC23036.1.20001134
  | .companyPriority =>
    ["Notwithstanding Section 23036 or any other provision in this part to the contrary, the credit allowed by Section 23630 (relating to natural heritage) may reduce the “tax” below the tentative minimum tax, as defined by paragraph (1) of subdivision (a) of Section 23455, but only after allowance of the credit allowed by Section 23453."]
  -- CA:17039.2@RTC17039.2.2009172
  | .halves =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for each taxable year beginning on or after January 1, 2008, and before January 1, 2010, the total of all business credits otherwise allowable under any credit under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax” (as defined in Section 17039) below the applicable amount.",
     "(b) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
     "(1) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
     "(2) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
     "(3) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
     "(4) The credit allowed by Section 17053.80 (relating to full time employment hiring credit).",
     "(5) The credit allowed by Section 17054 (relating to credit for personal exemption).",
     "(6) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
     "(7) The credit allowed by Section 17054.7 (relating to credit for senior head of household).",
     "(8) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
     "(c) For purposes of this section, the “applicable amount” shall be equal to 50 percent of the “net tax” (as defined in Section 17039) before application of any credits.",
     "(d) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
     "(e) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit (or any portion thereof) was not allowed.",
     "(f) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401) the credits listed in subdivision (b) shall be required to be applied before any business credits, as limited by subdivision (a), are applied.",
     "(g) The provisions of this section shall not apply to a taxpayer with net business income of less than five hundred thousand dollars ($500,000) for the taxable year. For purposes of this subdivision, business income means:",
     "(1) Income from a trade or business, whether conducted by the taxpayer or by a pasthrough entity owned directly or indirectly by the taxpayer. For purposes of this paragraph, the term “passthrough entity” means a partnership or an “S” corporation.",
     "(2) Income from rental activity.",
     "(3) Income attributable to a farming business."]
  -- CA:23036.2@RTC23036.2.2009176
  | .companyHalf =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for each taxable year beginning on or after January 1, 2008, and before January 1, 2010, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax” (as defined in Section 23036) below the applicable amount.",
     "(b) This section shall not apply to the credit allowed by Section 23623 (relating to full time employment hiring credit).",
     "(c) For purposes of this section, the “applicable amount” shall be equal to 50 percent of the “tax” (as defined in Section 23036) before application of any credits.",
     "(d) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
     "(e) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit (or any portion thereof) was not allowed.",
     "(f) The provisions of this section shall not apply to a taxpayer with income subject to tax under this part of less than $500,000 for the taxable year."]
  -- CA:23036@RTC23036.202511965
  | .taxLevel =>
    ["(a) (1) The term “tax” includes any of the following:",
     "(A) The tax imposed under Chapter 2 (commencing with Section 23101).",
     "(B) The tax imposed under Chapter 3 (commencing with Section 23501).",
     "(C) The tax on unrelated business taxable income, imposed under Section 23731.",
     "(D) The tax on “S” corporations imposed under Section 23802.",
     "(2) The term “tax” does not include any amount imposed under paragraph (1) of subdivision (e) of Section 24667 or paragraph (2) of subdivision (f) of Section 24667.",
     "(b) For purposes of Article 5 (commencing with Section 18661) of Chapter 2, Article 3 (commencing with Section 19031) of Chapter 4, Article 6 (commencing with Section 19101) of Chapter 4, and Chapter 7 (commencing with Section 19501) of Part 10.2, and, for purposes of Sections 18601, 19001, and 19005, the term “tax” also includes all of the following:",
     "(1) The tax on limited partnerships, imposed under Section 17935, the tax on limited liability companies, imposed under Section 17941, and the tax on registered limited liability partnerships and foreign limited liability partnerships imposed under Section 17948.",
     "(2) The alternative minimum tax imposed under Chapter 2.5 (commencing with Section 23400).",
     "(3) The tax on built-in gains of “S” corporations, imposed under Section 23809.",
     "(4) The tax on excess passive investment income of “S” corporations, imposed under Section 23811.",
     "(c) Notwithstanding any other provision of this part, credits are allowed against the “tax” in the following order:",
     "(1) Credits that do not contain carryover provisions.",
     "(2) Credits that, when the credit exceeds the “tax,” allow the excess to be carried over to offset the “tax” in succeeding taxable years, except for those credits that are allowed to reduce the “tax” below the tentative minimum tax, as defined by Section 23455. The order of credits within this paragraph shall be determined by the Franchise Tax Board.",
     "(3) The minimum tax credit allowed by Section 23453.",
     "(4) Credits that are allowed to reduce the “tax” below the tentative minimum tax, as defined by Section 23455, except the credit described in paragraph (5).",
     "(5) For taxable years beginning on or after January 1, 2025, the credit allowed by Section 23698.1.",
     "(6) For taxable years beginning on or after January 1, 2027, the credit allowed by Section 23036.5.",
     "(7) Credits for taxes withheld under Section 18662.",
     "(d) Notwithstanding any other provision of this part, each of the following applies:",
     "(1) A credit may not reduce the “tax” below the tentative minimum tax (as defined by paragraph (1) of subdivision (a) of Section 23455), except the following credits:",
     "(A) The credit allowed by former Section 23601 (relating to solar energy).",
     "(B) The credit allowed by former Section 23601.4 (relating to solar energy).",
     "(C) The credit allowed by former Section 23601.5 (relating to solar energy).",
     "(D) The credit allowed by Section 23609 (relating to research expenditures).",
     "(E) The credit allowed by former Section 23609.5 (relating to clinical testing expenses).",
     "(F) The credit allowed by Section 23610.5 (relating to low-income housing).",
     "(G) The credit allowed by former Section 23612 (relating to sales and use tax credit).",
     "(H) The credit allowed by Section 23612.2 (relating to enterprise zone sales or use tax credit).",
     "(I) The credit allowed by former Section 23612.6 (relating to Los Angeles Revitalization Zone sales tax credit).",
     "(J) The credit allowed by former Section 23622 (relating to enterprise zone hiring credit).",
     "(K) The credit allowed by Section 23622.7 (relating to enterprise zone hiring credit).",
     "(L) The credit allowed by former Section 23623 (relating to program area hiring credit).",
     "(M) The credit allowed by former Section 23623.5 (relating to Los Angeles Revitalization Zone hiring credit).",
     "(N) The credit allowed by former Section 23625 (relating to Los Angeles Revitalization Zone hiring credit).",
     "(O) The credit allowed by Section 23633 (relating to targeted tax area sales or use tax credit).",
     "(P) The credit allowed by Section 23634 (relating to targeted tax area hiring credit).",
     "(Q) The credit allowed by former Section 23649 (relating to qualified property).",
     "(R) For taxable years beginning on or after January 1, 2011, the credit allowed by Section 23685 (relating to qualified motion pictures).",
     "(S) For taxable years beginning on or after January 1, 2014, the credit allowed by Section 23689 (relating to GO-Biz California Competes Credit).",
     "(T) For taxable years beginning on or after January 1, 2016, the credit allowed by Section 23695 (relating to qualified motion pictures).",
     "(U) For taxable years beginning on or after January 1, 2014, the credit allowed by Section 23686 (relating to the College Access Tax Credit Fund).",
     "(V) For taxable years beginning on or after January 1, 2017, the credit allowed by Section 23687 (relating to the College Access Tax Credit Fund).",
     "(W) For taxable years beginning on or after January 1, 2020, and before January 1, 2031, the credit allowed by Section 23636 (relating to the new advanced strategic aircraft credit).",
     "(X) For taxable years beginning on or after January 1, 2020, the credit allowed by Section 23698 (relating to the California Motion Picture and Television Production Credit).",
     "(Y) For taxable years beginning on or after January 1, 2025, the credit allowed by Section 23698.1 (relating to the California Motion Picture and Television Production Credit).",
     "(Z) For taxable years beginning on or after January 1, 2027, the credit allowed by Section 23036.5.",
     "(AA) For taxable years beginning on or after January 1, 2026, and before January 1, 2036, the credit allowed by Section 23640 (relating to eligible transmission projects).",
     "(2) A credit against the tax may not reduce the minimum franchise tax imposed under Chapter 2 (commencing with Section 23101).",
     "(e) Any credit which is partially or totally denied under subdivision (d) is allowed to be carried over to reduce the “tax” in the following year, and succeeding years if necessary, if the provisions relating to that credit include a provision to allow a carryover of the unused portion of that credit.",
     "(f) Unless otherwise provided, any remaining carryover from a credit that has been repealed or made inoperative is allowed to be carried over under the provisions of that section as it read immediately prior to being repealed or becoming inoperative.",
     "(g) Unless otherwise provided, if two or more taxpayers share in costs that would be eligible for a tax credit allowed under this part, each taxpayer is eligible to receive the tax credit in proportion to their respective share of the costs paid or incurred.",
     "(h) Unless otherwise provided, in the case of an “S” corporation, any credit allowed by this part is computed at the “S” corporation level, and any limitation on the expenses qualifying for the credit or limitation upon the amount of the credit applies to the “S” corporation and to each shareholder.",
     "(i) (1) With respect to any taxpayer that directly or indirectly owns an interest in a business entity that is disregarded for tax purposes pursuant to Section 23038 and any regulations thereunder, the amount of any credit or credit carryforward allowable for any taxable year attributable to the disregarded business entity is limited in accordance with paragraphs (2) and (3).",
     "(2) The amount of any credit otherwise allowed under this part, including any credit carryover from prior years, that may be applied to reduce the taxpayer’s “tax,” as defined in subdivision (a), for the taxable year is limited to an amount equal to the excess of the taxpayer’s regular tax (as defined in Section 23455), determined by including income attributable to the disregarded business entity that generated the credit or credit carryover, over the taxpayer’s regular tax (as defined in Section 23455), determined by excluding the income attributable to that disregarded business entity. A credit is not allowed if the taxpayer’s regular tax (as defined in Section 23455), determined by including the income attributable to the disregarded business entity is less than the taxpayer’s regular tax (as defined in Section 23455), determined by excluding the income attributable to the disregarded business entity.",
     "(3) If the amount of a credit allowed pursuant to the section establishing the credit exceeds the amount allowable under this subdivision in any taxable year, the excess amount may be carried over to subsequent taxable years pursuant to subdivisions (d), (e), and (f).",
     "(j) (1) Unless otherwise specifically provided, in the case of a taxpayer that is a partner or shareholder of an eligible pass-thru entity described in paragraph (2), any credit passed through to the taxpayer in the taxpayer’s first taxable year beginning on or after the date the credit is no longer operative may be claimed by the taxpayer in that taxable year, notwithstanding the repeal of the statute authorizing the credit prior to the close of that taxable year.",
     "(2) For purposes of this subdivision, “eligible pass-thru entity” means any partnership or “S” corporation that files its return on a fiscal year basis pursuant to Section 18566, and that is entitled to a credit pursuant to this part for the taxable year that begins during the last year a credit is operative.",
     "(3) This subdivision applies to credits that become inoperative on or after the operative date of the act adding this subdivision.",
     "(k) The amendments made to this section by Chapter 56 of the Statutes of 2023 shall apply as follows:",
     "(1) The amendments to subdivision (c) shall be operative for taxable years beginning on or after January 1, 2025.",
     "(2) The amendments to subparagraph (X) of paragraph (1) of subdivision (d) shall be operative for taxable years beginning on or after January 1, 2020.",
     "(3) The amendments to subparagraph (Y) of paragraph (1) of subdivision (d) shall be operative for taxable years beginning on or after January 1, 2025."]
  -- CA:17039.3@RTC17039.3.202237
  | .oldLimit =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
     "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
     "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
     "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
     "(3) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
     "(4) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
     "(5) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
     "(6) The credit allowed by Section 17054 (relating to credit for personal exemption).",
     "(7) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
     "(8) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
     "(9) The credit allowed by Section 17058 (relating to credit for low-income housing).",
     "(10) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
     "(d) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five-million-dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
     "(e) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
     "(f) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
     "(g) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
     "(h) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(i) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2022."]
  -- CA:23036.3@RTC23036.3.2022316
  | .oldCompanyLimit =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five-million-dollars ($5,000,000).",
     "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five million dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
     "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
     "(e) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
     "(f) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
     "(g) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(h) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2022."]
  -- CA:17039.4@RTC17039.4.20263441
  | .revised =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
     "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
     "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
     "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
     "(3) The credit allowed by Section 17052.2 (relating to credit for foster youth).",
     "(4) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
     "(5) The credit allowed by Section 17052.10 or 17052.11 (relating to the elective tax under the Small Business Relief Act).",
     "(6) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
     "(7) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
     "(8) The credit allowed by Section 17054 (relating to credit for personal exemption).",
     "(9) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
     "(10) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
     "(11) The credit allowed by Section 17058 (relating to credit for low-income housing).",
     "(12) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
     "(d) Any annual refundable credit amount included in an election pursuant to Section 17039.5 is not included in the limitation set forth in subdivision (a) or (b).",
     "(e) Notwithstanding the operative date in subdivision (a), for taxable years beginning on or after January 1, 2027, if an election is made pursuant to subdivision (k) of Section 17053.98.1, both the credit allowed against the “net tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 17053.98.1 and the annual refundable amount calculated under subdivision (k) of Section 17053.98.1 shall not be included in the limitation set forth in subdivisions (a) and (b).",
     "(f) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five-million-dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
     "(g) For taxable years beginning on or after January 1, 2027, any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
     "(h) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
     "(i) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
     "(j) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
     "(k) For taxpayers that make the election under subdivision (k) of Section 17053.98.1, any amount of refundable credits pursuant to that subdivision over the five-million-dollar ($5,000,000) limitation under this section shall be allowed in the first taxable year beginning on or after January 1, 2027.",
     "(l) If a taxpayer makes the election under both Section 17039.5 and subdivision (k) of Section 17053.98.1 with respect to the credit amount under Section 17053.98.1, the total amount of credit allowed pursuant to both elections shall not exceed the credit amount allowed under subdivision (a) of Section 17053.98.1.",
     "(m) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(n) The amendments made to this section by Section 6 of Chapter 17 of the Statutes of 2025 shall be operative for taxable years beginning on or after January 1, 2026.",
     "(o) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2027."]
  -- CA:23036.4@RTC23036.4.20263446
  | .revisedCorp =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
     "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five million dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
     "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
     "(e) Any annual refundable credit amount included in an election pursuant to Section 23036.5 is not included in the limitation set forth in subdivision (a) or (b).",
     "(f) Notwithstanding the operative date in subdivision (a), for taxable years beginning on or after January 1, 2027, if an election is made pursuant to subdivision (k) of Section 23698.1, both the credit allowed against the “tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 23698.1 and the annual refundable amount calculated under subdivision (k) of Section 23698.1 shall not be included in the limitation set forth in subdivisions (a) and (b).",
     "(g) For taxable years beginning on or after January 1, 2027, any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
     "(h) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
     "(i) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
     "(j) For taxpayers that make the election under subdivision (k) of Section 23698.1, any amount of refundable credits pursuant to that subdivision over the five-million-dollar ($5,000,000) limitation under this section shall be allowed in the first taxable year beginning on or after January 1, 2027.",
     "(k) If a taxpayer makes the election under both Section 23036.5 and subdivision (k) of Section 23698.1 with respect to the credit amount under Section 23698.1, the total amount of credit allowed pursuant to both elections shall not exceed the credit amount allowed under subdivision (a) of Section 23698.1.",
     "(l) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(m) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2027."]
  -- CA:17039.5@RTC17039.5.20262323
  | .deferredP =>
    ["(a) (1) For taxable years beginning on or after January 1, 2024, and before January 1, 2030, a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).",
     "(2) In each taxable year of the refundable period, the annual refundable credit amount shall be allowed as a credit against the “net tax” computed under this part for the taxable year, and the excess, if any, shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account to the taxpayer.",
     "(b) For purposes of this section, the following definitions shall apply:",
     "(1) “Annual refundable credit amount” means 20 percent of the credit amount for the taxable year.",
     "(2) (A) “Credit amount” means the amount of the qualified credits that would have otherwise been available to reduce net tax in the taxable year of the election but for the limitation under Section 17039.4.",
     "(B) In the case of a pass-thru entity, the “credit amount” refers to the pro rata share or distributive share of the credit passed through to the partner or shareholder of the qualified taxpayer. For purposes of this subparagraph, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
     "(C) In the case of an assigned credit, the “credit amount” refers to the credit amount that was assigned to the taxpayer.",
     "(D) In the case of taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, the “credit amount” refers to the credit amount of all members of the combined report.",
     "(3) “Qualified credits” means the credits subject to the limitation under Section 17039.4.",
     "(4) “Refundable period” means the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section.",
     "(c) No portion of the annual refundable credit amount can be assigned to another taxpayer.",
     "(d) The following shall apply for purposes of the election pursuant to this section:",
     "(1) The taxpayer may make an election for each taxable year beginning on or after January 1, 2024, and before January 1, 2030.",
     "(2) Each election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year that the election is made in the form and manner as prescribed by the Franchise Tax Board.",
     "(e) (1) Any adjustment of an annual refundable credit amount shall be treated as a mathematical error appearing on the return. This includes, but is not limited to, all of the following:",
     "(A) A valid election as required under this section was not made.",
     "(B) The Franchise Tax Board determines that credit amount overstatements in any taxable year resulted in an overstatement in any carryover amount or an overstatement of any refundable credit amount.",
     "(C) The Franchise Tax Board determines that the credit amount was overstated as a result of any subsequent adjustment in the amount of net tax, including, but not limited to, an audit adjustment or claim for refund.",
     "(2) Any amount of tax due resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
     "(f) (1) The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
     "(g) This section shall remain in effect only until December 1, 2037, and as of that date is repealed."]
  -- CA:23036.5@RTC23036.5.20262331
  | .deferredC =>
    ["(a) (1) For taxable years beginning on or after January 1, 2024, and before January 1, 2030, a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).",
     "(2) In each taxable year of the refundable period, the annual refundable credit amount shall be allowed as a credit against the “tax” computed under this part for the taxable year, and the excess, if any, shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account to the taxpayer.",
     "(b) For purposes of this section, the following definitions shall apply:",
     "(1) “Annual refundable credit amount” means 20 percent of the credit amount for the taxable year.",
     "(2) (A) “Credit amount” means the amount of the qualified credits that would have otherwise been available to reduce net tax in the taxable year of the election but for the limitation under Section 23036.4.",
     "(B) In the case of a pass-thru entity, the “credit amount” refers to the pro rata share or distributive share of the credit passed through to the partner or shareholder of the qualified taxpayer. For purposes of this subparagraph, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
     "(C) In the case of an assigned credit, the “credit amount” refers to the credit amount that was assigned to the taxpayer.",
     "(D) In the case of taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, the “credit amount” refers to the credit amount of all members of the combined report.",
     "(3) “Qualified credits” means the credits subject to the limitation under Section 23036.4.",
     "(4) “Refundable period” means the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section.",
     "(c) No portion of the annual refundable credit amount can be assigned to another taxpayer.",
     "(d) The following shall apply for purposes of the election pursuant to this section:",
     "(1) The taxpayer may make an election for each taxable year beginning on or after January 1, 2024, and before January 1, 2030.",
     "(2) Each election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year that the election is made in the form and manner as prescribed by the Franchise Tax Board.",
     "(e) (1) Any adjustment of an annual refundable credit amount shall be treated as a mathematical error appearing on the return. This includes, but is not limited to, all of the following:",
     "(A) A valid election as required under this section was not made.",
     "(B) The Franchise Tax Board determines that credit amount overstatements in any taxable year resulted in an overstatement in any carryover amount or an overstatement of any refundable credit amount.",
     "(C) The Franchise Tax Board determines that the credit amount was overstated as a result of any subsequent adjustment in the amount of net tax, including, but not limited to, an audit adjustment or claim for refund.",
     "(2) Any amount of tax due resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
     "(f) (1) The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
     "(g) This section shall remain in effect only until December 1, 2037, and as of that date is repealed."]
  -- CA:17039.6@RTC17039.6.20263442
  | .seventy =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
     "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
     "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
     "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
     "(3) The credit allowed by Section 17052.2 (relating to credit for foster youth).",
     "(4) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
     "(5) The credit allowed by Section 17052.10 or 17052.11 (relating to the elective tax under the Small Business Relief Act).",
     "(6) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
     "(7) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
     "(8) The credit allowed by Section 17054 (relating to credit for personal exemption).",
     "(9) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
     "(10) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
     "(11) The credit allowed by Section 17058 (relating to credit for low-income housing).",
     "(12) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
     "(d) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the limitation set forth in subdivision (a) or (b).",
     "(e) Any annual refundable credit amount included in an election pursuant to Section 17039.5 is not included in the limitation set forth in subdivision (a) or (b).",
     "(f) If an election is made pursuant to subdivision (k) of Section 17053.98.1, both the credit allowed against the “net tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 17053.98.1 and the annual refundable amount calculated under subdivision (k) of Section 17053.98.1 shall not be included in the limitation set forth in subdivisions (a) and (b) of this section.",
     "(g) Any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
     "(h) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
     "(i) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
     "(j) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:23036.6@RTC23036.6.20263447
  | .seventyCorp =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23608), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23608), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
     "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the limitation set forth in subdivision (a) or (b).",
     "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
     "(e) Any annual refundable credit amount included in an election pursuant to Section 23036.5 is not included in the limitation set forth in subdivision (a) or (b).",
     "(f) If an election is made pursuant to subdivision (k) of Section 23698.1, both the credit allowed against the “tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 23698.1 and the annual refundable amount calculated under subdivision (k) of Section 23698.1 shall not be included in the limitation set forth in subdivisions (a) and (b) of this section.",
     "(g) Any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
     "(h) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
     "(i) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:17001@RTC17001.1955939
  | .personNamePart =>
    ["This part is known and may be cited as the “Personal Income Tax Law.”"]
  -- CA:23001@RTC23001.200154322
  | .companyNamePart =>
    ["This part is known and may be cited as the Corporation Tax Law."]
  -- CA:17002@RTC17002.1955939
  | .personMeaning =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:23030@RTC23030.1949557
  | .companyMeaning =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:23002@RTC23002.199387731
  | .companyChapter =>
    ["Except where otherwise expressly provided, all of the provisions of this part are applicable to the taxes imposed respectively under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501), or to the predecessor acts of this part, the Bank and Corporation Franchise Tax Act or the Corporation Income Tax Act, respectively."]
  -- CA:23003@RTC23003.1949557
  | .companyFrame =>
    ["A reference made in this part by number without further identification:",
     "(a) To a division, is a reference to that division of this code.",
     "(b) To a part, is a reference to that part in this division.",
     "(c) To a chapter, is a reference to that chapter in which it is made.",
     "(d) To an article, is a reference to that article in the chapter in which it is made."]
  -- CA:23004@RTC23004.1951374
  | .companyRegulate =>
    ["Whenever this part refers to “regulations of the Franchise Tax Board,” or makes similar reference, the reference authorizes the Franchise Tax Board to make rules and regulations as to the subject matter concerning which the reference is made."]
  -- CA:23050@RTC23050.1949557
  | .companyInChapter =>
    ["Definitions, other than general definitions, are set forth in the chapter to which specifically applicable."]
  -- CA:17003@RTC17003.1955939
  | .personBoard =>
    ["“Franchise Tax Board” means the Franchise Tax Board described in Part 10, Division 3, Title 2 of the Government Code. “Board” means the State Board of Equalization."]
  -- CA:23031@RTC23031.1984193116
  | .companyBoard =>
    ["“Franchise Tax Board” means the Franchise Tax Board described in Part 10 (commencing with Section 15700) of Division 3 of Title 2 of the Government Code.",
     "“Board” means the State Board of Equalization."]
  -- CA:17023@RTC17023.1955939
  | .personCounsel =>
    ["The term “counsel for the Franchise Tax Board,” and “Franchise Tax Counsel” as used in this part, means attorney or attorneys appointed or employed by the Franchise Tax Board and acting subject to the approval and under the supervision of the Attorney General."]
  -- CA:23035@RTC23035.195171
  | .companyCounsel =>
    ["“Counsel for the Franchise Tax Board” means attorney or attorneys appointed or employed by the Franchise Tax Board and acting subject to the approval and under the supervision of the Attorney General."]
  -- CA:17035@RTC17035.1993312
  | .personWithhold =>
    ["The term “withholding agent” means any person required to deduct and withhold any tax under Section 18662."]
  -- CA:17022@RTC17022.1955939
  | .personArmed =>
    ["The term “military or naval forces of the United States” and the term “armed forces of the United States” each includes all regular and reserve components of the uniformed services which are subject to the jurisdicition of the Secretary of Defense, the Secretary of the Army, the Secretary of the Navy, or the Secretary of the Air Force, and each term also includes the Coast Guard. The members of such forces include commissioned officers and personnel below the grade of commissioned officers in such forces."]
  -- CA:17004@RTC17004.19969522
  | .personTaxpayer =>
    ["“Taxpayer” includes any individual, fiduciary, estate, or trust subject to any tax imposed by this part or any partnership."]
  -- CA:23037@RTC23037.199760546
  | .companyLiable =>
    ["“Taxpayer” means any person subject to the tax imposed under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501)."]
  -- CA:17005@RTC17005.1955939
  | .personIndividual =>
    ["“Individual” means a natural person."]
  -- CA:17006@RTC17006.1955939
  | .personFiduciary =>
    ["“Fiduciary” means a guardian, trustee, executor, administrator, receiver, conservator, or any person, whether individual or corporate, acting in any fiduciary capacity for any person, estate or trust."]
  -- CA:17007@RTC17007.1994120051
  | .personPerson =>
    ["“Person” includes individuals, fiduciaries, partnerships, limited liability companies, and corporations."]
  -- CA:17008@RTC17008.1955939
  | .personVenture =>
    ["“Partnership” includes a syndicate, group, pool, joint venture, or other unincorporated organization, through or by means of which any business, financial operation, or venture is carried on, and which is not, within the meaning of this part, a trust or estate or a corporation.",
     "“Partner” includes a member in such a syndicate, group, pool, joint venture, or organization.",
     "A person shall be recognized as a partner for income purposes if he owns a capital interest in a partnership in which capital is a material income-producing factor, whether or not such interest was derived by purchase or gift from any other person."]
  -- CA:17009@RTC17009.19976081
  | .personOrganization =>
    ["“Corporation” includes joint stock companies or associations (including nonprofit associations that perform services, borrow money or own property, and business trusts or other business entities taxable as a corporation under regulations of the Franchise Tax Board) and insurance companies. “Corporation” also includes a trust organized and operated exclusively for purposes contained in Section 23701d."]
  -- CA:17017@RTC17017.1961537
  | .personWhichPlace =>
    ["“United States,” when used in a geographical sense, includes the states, the District of Columbia, and the possessions of the United States."]
  -- CA:17020@RTC17020.1955939
  | .personOffice =>
    ["“Trade or business” includes the performance of the functions of a public office."]
  -- CA:17024@RTC17024.1955939
  | .personHistorical =>
    ["The term “Personal Income Tax Law of 1954,” means Part 10 of Division 2 of the Revenue and Taxation Code as enacted by the Statutes 1943, Chapter 659, and as subsequently amended, including all amendments enacted prior to January 1, 1955."]
  -- CA:23051@RTC23051.1955938
  | .companyHistorical =>
    ["The term “Bank and Corporation Tax Law of 1954,” means Part 11 of Division 2 of the Revenue and Taxation Code as enacted by Statutes 1949, Chapter 557, and as subsequently amended, including all amendments enacted prior to December 31, 1954."]
  -- CA:17018@RTC17018.1961537
  | .personStates =>
    ["“State” includes the District of Columbia, and the possessions of the United States."]
  -- CA:23034@RTC23034.1961485
  | .firmStates =>
    ["“State” includes the District of Columbia, and the possessions of the United States."]
  -- CA:17019@RTC17019.1955939
  | .foreignPlace =>
    ["“Foreign country” means any jurisdiction other than one embraced within the United States."]
  -- CA:17011@RTC17011.1955939
  | .personClosing =>
    ["“Fiscal year” means an accounting period of 12 months ending on the last day of any month other than December."]
  -- CA:23032@RTC23032.1949557
  | .companyClosing =>
    ["“Fiscal year” means an accounting period of twelve months or less ending on the last day of any month other than December."]
  -- CA:17010@RTC17010.1955939
  | .personPartialYear =>
    ["“Taxable year” means the calendar year or the fiscal year upon the basis of which the taxable income is computed under this part. If no fiscal year has been established, “taxable year” means the calendar year.",
     "“Taxable year” means, in the case of a return made for a fractional part of a year under this part or under regulations prescribed by the Franchise Tax Board, the period for which the return is made."]
  -- CA:23041@RTC23041.20036336
  | .companyPeriod =>
    ["“Taxable year” means:",
     "(a) For the purposes of the tax imposed under Chapter 2 (commencing with Section 23101), the calendar year, or the fiscal year for which the tax is payable.",
     "(b) For the purposes of the tax imposed under Chapter 1.5 (commencing with Section 23081), Chapter 3 (commencing with Section 23501), or Chapter 4 (commencing with Section 23701), the calendar year or the fiscal year upon the basis of which the net income is computed.",
     "(c) For purposes of the tax imposed under Chapter 2.5 (commencing with Section 23400), (1) in the case of a taxpayer subject to the tax imposed under Chapter 2 (commencing with Section 23101), the calendar year or the fiscal year for which the tax is payable and (2) in the case of a taxpayer subject to the tax imposed under Chapter 3 (commencing with Section 23501) or Chapter 4 (commencing with Section 23701), the calendar or fiscal year upon the basis of which the net income is computed.",
     "(d) For the purpose of the taxes imposed under this part, a period of 12 months or less.",
     "(e) When referring to a calendar or fiscal year beginning before January 1, 2000, upon the basis of which the net income is computed, the term “taxable year” shall mean “income year,” as defined in subdivision (a) of Section 23042."]
  -- CA:17012@RTC17012.1955939
  | .personPaid =>
    ["“Paid or incurred” and “paid or accrued” shall be construed according to the method of accounting upon the basis of which the taxable income is computed under this part."]
  -- CA:23033@RTC23033.1949557
  | .companyPaid =>
    ["“Paid or incurred” and “paid or accrued” shall be construed according to the method of accounting upon the basis of which net income is computed."]
  -- CA:17026@RTC17026.2019497258
  | .personFirstDate =>
    ["This part applies to the taxable income of taxpayers received or accrued on or after January 1, 1935."]
  -- CA:17034@RTC17034.19938777.1
  | .personEffective =>
    ["Unless otherwise specifically provided therein, the provisions of any act:",
     "(a) That affect the imposition or computation of taxes, additions to tax, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
     "(b) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
  -- CA:23058@RTC23058.200086244
  | .companyEffective =>
    ["Unless otherwise specifically provided therein, the provisions of any act:",
     "(a) That affect the imposition or computation of tax, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
     "(b) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
  -- CA:17038@RTC17038.198332382.5
  | .personPrice =>
    ["(a) For purposes of this part, unless expressly otherwise provided, for taxable years beginning before January 1, 1984, references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers (old series).",
     "(b) For taxable years beginning on or after January 1, 1984, references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers as modified for rental equivalence homeownership (new series)."]
  -- CA:17028@RTC17028.1955939
  | .personContinued =>
    ["The provisions of this code insofar as they are substantially the same as existing statutory provisions relating to the same subject matter shall be construed as restatements and continuations thereof, and not as new enactments."]
  -- CA:23052@RTC23052.1955938
  | .companyContinued =>
    ["The provisions of this code insofar as they are substantially the same as existing statutory provisions relating to the same subject matter shall be construed as restatements and continuations thereof, and not as new enactments."]
  -- CA:17029@RTC17029.19911179
  | .personRepeal =>
    ["The repeal of any provision of the Personal Income Tax Law shall not affect any act done or any right accruing or accrued, or any suit or proceeding had or commenced in any civil cause, before such repeal; but all rights and liabilities under such law shall continue, and may be enforced in the same manner, as if such repeal had not been made."]
  -- CA:23053@RTC23053.199111746
  | .companyRepeal =>
    ["The repeal of any provision of the Bank and Corporation Tax Law shall not affect any act done or any right accruing or accrued, or any suit or proceeding had or commenced in any civil cause, before such repeal; but all rights and liabilities under such law shall continue, and may be enforced in the same manner, as if such repeal had not been made."]
  -- CA:17029.5@RTC17029.5.1987113814
  | .personOldBasis =>
    ["(a) The enactment of the act adding this section to the code shall not deprive any taxpayer of any carryover of a credit, excess contribution, or loss to which that taxpayer was entitled under this part, including all amendments enacted prior to January 1, 1987.",
     "(b) The carryover of the credit, excess contribution, or loss shall be allowed to be carried forward under the act adding this section to the code for the same period of time as the taxpayer would have been entitled to carry that item forward under prior law.",
     "(c) For purposes of applying the provisions of the act adding this section to the code, the basis or recomputed basis of any asset acquired prior to January 1, 1987, shall be determined under the law at the time the asset was acquired and any adjustments to basis shall be computed as follows:",
     "(1) Any adjustments to basis for taxable years beginning prior to January 1, 1987, shall be computed under applicable provisions of this part, including all amendments enacted prior to January 1, 1987; and",
     "(2) Any adjustments to basis for taxable years beginning on or after January 1, 1987, shall be computed under the applicable provisions of the act adding this section to the code."]
  -- CA:23051.7@RTC23051.7.200154324
  | .companyOldBasis =>
    ["(a) The enactment of the act adding this section to the code shall not deprive any taxpayer of any carryover of a credit, excess contribution, or loss to which that taxpayer was entitled under this part, including all amendments enacted prior to January 1, 1987.",
     "(b) The carryover of the credit, excess contribution, or loss shall be allowed to be carried forward under the act adding this section to the code for the same period of time as the taxpayer would have been entitled to carry that item forward under prior law.",
     "(c) For purposes of applying the provisions of the act adding this section to the code, the basis or recomputed basis of any asset acquired prior to January 1, 1987, shall be determined under the law at the time the asset was acquired and any adjustments to basis shall be computed as follows:",
     "(1) Any adjustments to basis for income years beginning prior to January 1, 1987, shall be computed under applicable provisions of this part, including all amendments enacted prior to January 1, 1987; and",
     "(2) Any adjustments to basis for taxable years beginning on or after January 1, 1987, shall be computed under the applicable provisions of the act adding this section to the code.",
     "(d) For income years beginning on or after January 1, 1987, and before January 1, 1988, references in this part to “alternative minimum tax” shall be deemed to be references to the “tax on preference income.”"]
  -- CA:17030@RTC17030.1955939
  | .personEarlier =>
    ["For the purpose of applying the Personal Income Tax Law of 1954 or the Personal Income Tax Law as herein enacted to any period, any reference in either such law to another provision of the Personal Income Tax Law of 1954 or the Personal Income Tax Law as herein enacted which is not then applicable to such period shall be deemed a reference to the corresponding provision of the other law which is then applicable to such period."]
  -- CA:23054@RTC23054.1955938
  | .companyEarlier =>
    ["For the purpose of applying the Bank and Corporation Tax Law of 1954 or the Bank and Corporation Tax Law as herein enacted to any period, any reference in either such law to another provision of the Bank and Corporation Tax Law of 1954 or the Bank and Corporation Tax Law as herein enacted which is not then applicable to such period shall be deemed a reference to the corresponding provision of the other law which is then applicable to such period."]
  -- CA:17032@RTC17032.1955939
  | .personCaption =>
    ["Division, part, chapter, article, section and subsection headings contained herein shall not be deemed to govern, limit, modify, or in any manner affect the scope, meaning, or intent of the provisions of this part."]
  -- CA:23056@RTC23056.1955938
  | .companyCaption =>
    ["Division, part, chapter, article, section and subsection headings contained herein shall not be deemed to govern, limit, modify, or in any manner affect the scope, meaning, or intent of the provisions of this code."]
  -- CA:17033@RTC17033.1955939
  | .personSeverable =>
    ["If any chapter, article, section, subsection, clause, sentence or phrase of this part which is reasonably separable from the remaining portions of this part, or the application thereof to any person, taxpayer or circumstance, is for any reason determined unconstitutional, such determination shall not affect the remainder of this part, nor, will the application of any such provision to other persons, taxpayers or circumstances, be affected thereby."]
  -- CA:23057@RTC23057.1955938
  | .companySeverable =>
    ["If any chapter, article, section, subsection, clause, sentence or phrase of this part which is reasonably separable from the remaining portions of this part, or the application thereof to any person, taxpayer or circumstance, is for any reason determined unconstitutional, such determination shall not affect the remainder of this part, nor, will the application of any such provision to other persons, taxpayers or circumstances, be affected thereby."]
  -- CA:17036@RTC17036.19721237
  | .personNotify =>
    ["Unless expressly otherwise provided in this part, any notice may be given by first class mail postage prepaid."]
  -- CA:23059@RTC23059.19721237
  | .companyNotify =>
    ["Unless expressly otherwise provided in this part, any notice may be given by first-class mail postage prepaid."]
  -- CA:17037@RTC17037.20202
  | .personRelated =>
    ["Provisions in other codes or general law statutes which are related to this part include all of the following:",
     "(a) Chapter 20.6 (commencing with Section 9891) of Division 3 of the Business and Professions Code, relating to tax preparers.",
     "(b) Part 10.2 (commencing with Section 18401), relating to the administration of franchise and income tax laws.",
     "(c) Part 10.5 (commencing with Section 20501), relating to the Property Tax Assistance and Postponement Law.",
     "(d) Part 10.7 (commencing with Section 21001), relating to the Taxpayers’ Bill of Rights.",
     "(e) Part 11 (commencing with Section 23001), relating to the Corporation Tax Law.",
     "(f) Sections 15700 to 15702.1, inclusive, of the Government Code, relating to the Franchise Tax Board.",
     "(g) Article 8 (commencing with Section 7464.5) of Chapter 10.5 of Division 3 of the Business and Professions Code."]
  -- CA:23060@RTC23060.2006538625
  | .companyRelated =>
    ["Provisions in other codes or General Law Statutes that are related to this part include all of the following:",
     "(a) Chapter 20.6 (commencing with Section 9891) of Division 3 of the Business and Professions Code, relating to tax preparers.",
     "(b) Sections 1502, 2204 to 2206, inclusive, 6210, 6810, 8210, and 8810 of the Corporations Code, relating to the corporation officer statement penalty.",
     "(c) Section 2104 of the Corporations Code, that prevents the application of any provision of this part against any foreign lending institution whose activities in this state are limited to those described in subdivision (d) of Section 191 of the Corporations Code.",
     "(d) Sections 15700 to 15702.1, inclusive, of the Government Code, relating to the Franchise Tax Board.",
     "(e) Part 10 (commencing with Section 17001), relating to the Personal Income Tax Law.",
     "(f) Part 10.2 (commencing with Section 18401), relating to the Administration of Franchise and Income Taxes.",
     "(g) Part 10.7 (commencing with Section 21001), relating to the Taxpayers’ Bill of Rights.",
     "(h) Part 18 (commencing with Section 38001), relating to the Multistate Tax Compact."]
  -- CA:23042@RTC23042.200086242
  | .earnedYear =>
    ["(a) For taxable years beginning prior to January 1, 2000, and the first taxable year beginning on or after January 1, 2000, “income year” means:",
     "(1) For the purposes of the tax imposed under Chapter 2 (commencing with Section 23101), the calendar year or the fiscal year upon the basis of which the net income is computed. “Income year” means, for the purposes of the tax imposed under Chapter 2 (commencing with Section 23101), in the case of a return made for a fractional part of a year, the period for which such return is made.",
     "(2) For the purposes of the tax imposed under Chapter 1.5 (commencing with Section 23081), Chapter 3 (commencing with Section 23501), or Chapter 4 (commencing with Section 23701), wherever “income year” is used throughout this part, it means “taxable year” as that term is defined in Section 23041 for the purposes of the tax imposed under Chapter 1.5 (commencing with Section 23081), Chapter 3 (commencing with Section 23501), or Chapter 4 (commencing with Section 23701).",
     "(3) For purposes of the tax imposed under Chapter 2.5 (commencing with Section 23400), the same as defined in subdivision (a) with respect to a taxpayer subject to the tax imposed under Chapter 2 (commencing with Section 23101) and the same as defined in subdivision (b) with respect to a taxpayer subject to the tax imposed under Chapter 3 (commencing with Section 23501) or Chapter 4 (commencing with Section 23701).",
     "(b) For taxable years (other than the first taxable year) beginning on or after January 1, 2000, the term “income year” shall have the same meaning as the term “taxable year” (as defined by Section 23041)."]
  -- CA:17031@RTC17031.1955939
  | .ancient =>
    ["Any provision of this part which refers to the application of any portion of this part to a prior period (or which depends upon the application to a prior period of any portion of this part) shall, when appropriate and consistent with the purpose of such provision, be deemed to refer to (or depend upon the application of) the corresponding provision of Part 10 of Division 2 of the Revenue and Taxation Code or of such other Personal Income Tax Laws as were applicable to the prior period."]
  -- CA:23055@RTC23055.200154325
  | .businessEarlier =>
    ["Any provision of this part which refers to the application of any portion of this part to a prior period (or which depends upon the application to a prior period of any portion of this part) shall, when appropriate and consistent with the purpose of such provision, be deemed to refer to (or depend upon the application of) the corresponding provision of Part 11 of Division 2 of the Revenue and Taxation Code or of any other corporation tax laws as were applicable to the prior period."]
  -- CA:17024.5@RTC17024.5.20262361
  | .specifiedC =>
    ["(a) (1) Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto as enacted on the specified date for the applicable taxable year as follows:",
     "Taxable Year | Specified Date of Internal Revenue Code Sections (A) For taxable years beginning on or after | January 1, 1983, and on or before December | 31, 1983 | January 15, 1983 (B) For taxable years beginning on or after | January 1, 1984, and on or before December | 31, 1984 | January 1, 1984 (C) For taxable years beginning on or after | January 1, 1985, and on or before December | 31, 1985 | January 1, 1985 (D) For taxable years beginning on or after | January 1, 1986, and on or before December | 31, 1986 | January 1, 1986 (E) For taxable years beginning on or after | January 1, 1987, and on or before December | 31, 1988 | January 1, 1987 (F) For taxable years beginning on or after | January 1, 1989, and on or before December | 31, 1989 | January 1, 1989 (G) For taxable years beginning on or after | January 1, 1990, and on or before December | 31, 1990 | January 1, 1990 (H) For taxable years beginning on or after | January 1, 1991, and on or before December | 31, 1991 | January 1, 1991 (I) For taxable years beginning on or after | January 1, 1992, and on or before December | 31, 1992 | January 1, 1992 (J) For taxable years beginning on or after | January 1, 1993, and on or before December | 31, 1996 | January 1, 1993 (K) For taxable years beginning on or after | January 1, 1997, and on or before December | 31, 1997 | January 1, 1997 (L) For taxable years beginning on or after | January 1, 1998, and on or before December | 31, 2001 | January 1, 1998 (M) For taxable years beginning on or after | January 1, 2002, and on or before December | 31, 2004 | January 1, 2001 (N) For taxable years beginning on or after | January 1, 2005, and on or before December | 31, 2009 | January 1, 2005 (O) For taxable years beginning on or after | January 1, 2010, and on or before December | 31, 2014 | January 1, 2009 (P) For taxable years beginning on or after | January 1, 2015, and on or before December 31, 2024 | January 1, 2015 (Q) For taxable years beginning on or after January 1, 2025 | January 1, 2025",
     "(2) (A) Unless otherwise specifically provided, for federal laws enacted on or after January 1, 1987, and on or before the specified date for the taxable year, uncodified provisions that relate to provisions of the Internal Revenue Code that are incorporated for purposes of this part shall be applicable to the same taxable years as the incorporated provisions.",
     "(B) In the case where Section 901 of the Economic Growth and Tax Relief Act of 2001 (Public Law 107-16) applies to any provision of the Internal Revenue Code that is incorporated for purposes of this part, Section 901 of the Economic Growth and Tax Relief Act of 2001 shall apply for purposes of this part in the same manner and to the same taxable years as it applies for federal income tax purposes.",
     "(3) Subtitle G (Tax Technical Corrections) and Part I of Subtitle H (Repeal of Expired or Obsolete Provisions) of the Revenue Reconciliation Act of 1990 (Public Law 101-508) modified numerous provisions of the Internal Revenue Code and provisions of prior federal acts, some of which are incorporated by reference into this part. Unless otherwise provided, the provisions described in the preceding sentence, to the extent that they modify provisions that are incorporated into this part, are declaratory of existing law and shall be applied in the same manner and for the same periods as specified in the Revenue Reconciliation Act of 1990.",
     "(b) Unless otherwise specifically provided, when applying any provision of the Internal Revenue Code for purposes of this part, a reference to any of the following is not applicable for purposes of this part:",
     "(1) Except as provided in Chapter 4.5 (commencing with Section 23800) of Part 11 of Division 2, an electing small business corporation, as defined in Section 1361(b) of the Internal Revenue Code.",
     "(2) Domestic international sales corporations (DISC), as defined in Section 992(a) of the Internal Revenue Code.",
     "(3) A personal holding company, as defined in Section 542 of the Internal Revenue Code.",
     "(4) A foreign personal holding company, as defined in Section 552 of the Internal Revenue Code.",
     "(5) A foreign trust, as defined in Section 679 of the Internal Revenue Code.",
     "(6) Foreign income taxes and foreign income tax credits.",
     "(7) Section 911 of the Internal Revenue Code, relating to citizens or residents of the United States living abroad.",
     "(8) A foreign corporation, except that Section 367 of the Internal Revenue Code shall be applicable.",
     "(9) Federal tax credits and carryovers of federal tax credits.",
     "(10) Nonresident aliens.",
     "(11) Deduction for personal exemptions, as provided in Section 151 of the Internal Revenue Code.",
     "(12) The tax on generation-skipping transfers imposed by Section 2601 of the Internal Revenue Code.",
     "(13) The tax, relating to estates, imposed by Section 2001 or 2101 of the Internal Revenue Code.",
     "(c) (1) The provisions contained in Sections 41 to 44, inclusive, and Section 172 of the Tax Reform Act of 1984 (Public Law 98-369), relating to treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
     "(2) The provisions contained in Public Law 99-121, relating to the treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
     "(3) For each taxable year beginning on or after January 1, 1987, the provisions referred to by paragraphs (1) and (2) shall be applicable for purposes of this part in the same manner and with respect to the same obligations as the federal provisions, except as otherwise provided in this part.",
     "(d) When applying the Internal Revenue Code for purposes of this part, regulations promulgated in final form or issued as temporary regulations by “the secretary” shall be applicable as regulations under this part to the extent that they do not conflict with this part or with regulations issued by the Franchise Tax Board.",
     "(e) Whenever this part allows a taxpayer to make an election, the following rules shall apply:",
     "(1) A proper election filed with the Internal Revenue Service in accordance with the Internal Revenue Code or regulations issued by “the secretary” shall be deemed to be a proper election for purposes of this part, unless otherwise provided in this part or in regulations issued by the Franchise Tax Board.",
     "(2) A copy of that election shall be furnished to the Franchise Tax Board upon request.",
     "(3) (A) Except as provided in subparagraph (B), in order to obtain treatment other than that elected for federal purposes, a separate election shall be filed at the time and in the manner required by the Franchise Tax Board.",
     "(B) (i) If a taxpayer makes a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to the tax imposed under this part or Part 11 (commencing with Section 23001), that taxpayer is deemed to have made the same election for purposes of the tax imposed by this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001), as applicable, and that taxpayer may not make a separate election for California tax purposes unless that separate election is expressly authorized by this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), or by regulations issued by the Franchise Tax Board.",
     "(ii) If a taxpayer has not made a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to tax under this part or Part 11 (commencing with Section 23001), that taxpayer may not make a separate California election for purposes of this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), unless that separate election is expressly authorized by this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), or by regulations issued by the Franchise Tax Board.",
     "(iii) This subparagraph applies only to the extent that the provisions of the Internal Revenue Code or the regulation issued by “the secretary” authorizing an election for federal income tax purposes apply for purposes of this part, Part 10.2 (commencing with Section 18401) or Part 11 (commencing with Section 23001).",
     "(f) Whenever this part allows or requires a taxpayer to file an application or seek consent, the rules set forth in subdivision (e) shall be applicable with respect to that application or consent.",
     "(g) When applying the Internal Revenue Code for purposes of determining the statute of limitations under this part, any reference to a period of three years shall be modified to read four years for purposes of this part.",
     "(h) When applying, for purposes of this part, any section of the Internal Revenue Code or any applicable regulation thereunder, all of the following shall apply:",
     "(1) References to “adjusted gross income” shall mean the amount computed in accordance with Section 17072, except as provided in paragraph (2).",
     "(2) (A) Except as provided in subparagraph (B), references to “adjusted gross income” for purposes of computing limitations based upon adjusted gross income, shall mean the amount required to be shown as adjusted gross income on the federal tax return for the same taxable year.",
     "(B) In the case of registered domestic partners and former registered domestic partners, adjusted gross income, for the purposes of computing limitations based upon adjusted gross income, shall mean the adjusted gross income on a federal tax return computed as if the registered domestic partner or former registered domestic partner was treated as a spouse or former spouse, respectively, for federal income tax purposes, and used the same filing status that was used on the state tax return for the same taxable year.",
     "(3) Any reference to “subtitle” or “chapter” shall mean this part.",
     "(4) The provisions of Section 7806 of the Internal Revenue Code, relating to construction of title, shall apply.",
     "(5) Any provision of the Internal Revenue Code that becomes operative on or after the specified date for that taxable year shall become operative on the same date for purposes of this part.",
     "(6) Any provision of the Internal Revenue Code that becomes inoperative on or after the specified date for that taxable year shall become inoperative on the same date for purposes of this part.",
     "(7) Due account shall be made for differences in federal and state terminology, effective dates, substitution of “Franchise Tax Board” for “secretary” when appropriate, and other obvious differences.",
     "(8) Except as otherwise provided, any reference to Section 501 of the Internal Revenue Code shall be interpreted to also refer to Section 23701.",
     "(i) Any reference to a specific provision of the Internal Revenue Code shall include modifications of that provision, if any, in this part."]
  -- CA:23051.5@RTC23051.5.202623633
  | .relatedC =>
    ["(a) (1) Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto, as enacted on the specified date for the applicable taxable year as defined in paragraph (1) of subdivision (a) of Section 17024.5.",
     "(2) (A) Unless otherwise specifically provided, for federal laws enacted on or after January 1, 1987, and on or before the specified date for the taxable year, uncodified provisions that relate to provisions of the Internal Revenue Code that are incorporated for purposes of this part, shall be applicable to the same taxable years as the incorporated provisions.",
     "(B) In the case where Section 901 of the Economic Growth and Tax Relief Act of 2001 (Public Law 107-16) applies to any provision of the Internal Revenue Code that is incorporated for purposes of this part, Section 901 of the Economic Growth and Tax Relief Act of 2001 (Public Law 107-16) shall apply for purposes of this part in the same manner and to the same taxable years as it applies for federal income tax purposes.",
     "(3) Subtitle G (Tax Technical Corrections) and Part I of Subtitle H (Repeal of Expired or Obsolete Provisions) of the Revenue Reconciliation Act of 1990 (Public Law 101-508) modified numerous provisions of the Internal Revenue Code and provisions of prior federal acts, some of which are incorporated by reference into this part. Unless otherwise provided, the provisions described in the preceding sentence, to the extent that they modify provisions that are incorporated into this part, are declaratory of existing law and shall be applied in the same manner and for the same periods as specified in the Revenue Reconciliation Act of 1990.",
     "(b) Unless otherwise specifically provided, when applying the Internal Revenue Code for purposes of this part, a reference to any of the following is not applicable for purposes of this part:",
     "(1) Domestic International Sales Corporations (DISC), as defined in Section 992(a) of the Internal Revenue Code.",
     "(2) Foreign Sales Corporations (FSC), as defined in Section 922(a) of the Internal Revenue Code.",
     "(3) A personal holding company, as defined in Section 542 of the Internal Revenue Code.",
     "(4) A foreign personal holding company, as defined in Section 552 of the Internal Revenue Code.",
     "(5) A foreign trust as defined in Section 679 of the Internal Revenue Code.",
     "(6) Foreign income taxes and foreign income tax credits.",
     "(7) Federal tax credits and carryovers of federal tax credits.",
     "(c) (1) The provisions contained in Sections 41 to 44, inclusive, and Section 172 of the Tax Reform Act of 1984 (Public Law 98-369), relating to treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
     "(2) The provisions contained in Public Law 99-121, relating to the treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
     "(3) For taxable years beginning on and after January 1, 1987, the provisions referred to by paragraphs (1) and (2) shall be applicable for purposes of this part in the same manner and with respect to the same obligations as the federal provisions, except as otherwise provided in this part.",
     "(d) When applying the Internal Revenue Code for purposes of this part, regulations promulgated in final form or issued as temporary regulations by “the secretary” shall be applicable as regulations issued under this part to the extent that they do not conflict with this part or with regulations issued by the Franchise Tax Board.",
     "(e) Whenever this part allows a taxpayer to make an election, the following rules shall apply:",
     "(1) A proper election filed with the Internal Revenue Service in accordance with the Internal Revenue Code or regulations issued by “the secretary” shall be deemed to be a proper election for purposes of this part, unless otherwise expressly provided in this part or in regulations issued by the Franchise Tax Board.",
     "(2) A copy of that election shall be furnished to the Franchise Tax Board upon request.",
     "(3) (A) Except as provided in subparagraph (B), in order to obtain treatment other than that elected for federal purposes, a separate election shall be filed with the Franchise Tax Board at the time and in the manner that may be required by the Franchise Tax Board.",
     "(B) (i) If a taxpayer makes a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to the tax imposed under this part or Part 10 (commencing with Section 17001), that taxpayer is deemed to have made the same election for purposes of the tax imposed by this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401), as applicable, and that taxpayer may not make a separate election for California tax purposes unless that separate election is expressly authorized by this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401), or by regulations issued by the Franchise Tax Board.",
     "(ii) If a taxpayer has not made a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to tax under this part or Part 10 (commencing with Section 17001), that taxpayer may not make a separate California election for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401), unless that separate election is expressly authorized by this part, Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or by regulations issued by the Franchise Tax Board.",
     "(iii) This subparagraph applies only to the extent that the provisions of the Internal Revenue Code or regulations issued by “the secretary” authorizing an election for federal income tax purposes apply for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401).",
     "(f) Whenever this part allows or requires a taxpayer to file an application or seek consent, the rules set forth in subdivision (e) shall apply to that application or consent.",
     "(g) When applying the Internal Revenue Code for purposes of determining the statute of limitations under this part, any reference to a period of three years shall be modified to read four years for purposes of this part.",
     "(h) When applying, for purposes of this part, any section of the Internal Revenue Code or any applicable regulation thereunder, all of the following shall apply:",
     "(1) For purposes of Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), and Chapter 3 (commencing with Section 23501), the term “taxable income” shall mean “net income.”",
     "(2) For purposes of Article 2 (commencing with Section 23731) of Chapter 4, the term “taxable income” shall mean “unrelated business taxable income,” as defined by Section 23732.",
     "(3) Any reference to “subtitle,” “Chapter 1,” or “chapter” shall mean this part.",
     "(4) The provisions of Section 7806 of the Internal Revenue Code, relating to construction of title, shall apply.",
     "(5) Any provision of the Internal Revenue Code that becomes operative on or after the specified date for that taxable year shall become operative on the same date for purposes of this part.",
     "(6) Any provision of the Internal Revenue Code that becomes inoperative on or after the specified date for that taxable year shall become inoperative on the same date for purposes of this part.",
     "(7) Due account shall be made for differences in federal and state terminology, effective dates, substitution of “Franchise Tax Board” for “secretary” when appropriate, and other obvious differences.",
     "(8) Any provision of the Internal Revenue Code that refers to a “corporation” shall, when applicable for purposes of this part, include a “bank,” as defined by Section 23039.",
     "(9) Except as otherwise provided, any reference to Section 501 of the Internal Revenue Code shall be interpreted to also refer to Section 23701.",
     "(i) Any reference to a specific provision of the Internal Revenue Code shall include modifications of that provision, if any, in this part."]
  -- CA:23038@RTC23038.20143252
  | .entities =>
    ["(a) “Corporation” includes every corporation except corporations expressly exempt from the tax by this part or the Constitution of this state.",
     "(b) (1) For the purposes of the tax imposed under Chapter 3 (commencing with Section 23501), “corporation” also includes associations (including nonprofit associations that perform services, borrow money or own property), other than banking associations, and Massachusetts or business trusts. For the purposes of this part, a Massachusetts or business trust includes every business organization consisting essentially of an arrangement whereby property is conveyed to one, or more than one, trustee for purposes other than the mere conservation of assets, collecting and disbursing of fixed or periodic income, or the securing of an obligation. This paragraph shall apply for income or taxable years beginning before January 1, 1997.",
     "(2) (A) For the purposes of the tax imposed under Chapter 3 (commencing with Section 23501), “corporation” also includes associations (other than banking associations but including nonprofit associations that perform services, borrow money or own property), business trusts, and other business entities classified as associations.",
     "(B) (i) For purposes of the preceding subparagraph, the classification of a business entity (including a business trust) as an association taxable as a corporation (under Chapter 3 (commencing with Section 23501)) shall be determined under regulations of the Franchise Tax Board, that shall be consistent with federal regulations as in effect May 1, 2014, that classify a business entity as a partnership or an association taxable as a corporation or disregard the separate existence of certain business entities for tax purposes.",
     "(ii) The classification of an eligible business entity as a partnership or an association taxable as a corporation for purposes of this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401) shall be the same as the classification of the entity for federal tax purposes.",
     "(iii) If the separate existence of an eligible business entity is disregarded for federal tax purposes, the separate existence of that business entity shall be disregarded for purposes of this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401), other than Section 17941 (relating to the tax of a limited liability company), Section 17942 (relating to the fee of a limited liability company), Section 18633.5 (relating to the return of a limited liability company), and Sections 17039 and 23036 (relating to tax credits).",
     "(C) Notwithstanding clauses (ii) and (iii) of subparagraph (B), an eligible business entity that, for any income year beginning within the 60-month period preceding January 1, 1997, was properly classified as an association taxable as a corporation for California tax purposes shall continue to be an association taxable as a corporation until it elects, under regulations issued pursuant to subparagraph (B), to be classified or disregarded the same as the entity is classified or disregarded for federal tax purposes. The preceding sentence shall not apply to any entity that, during the 60-month period preceding January 1, 1997, was not doing business in this state, did not derive income from sources within this state, and had no owner who was a resident of this state.",
     "(D) This paragraph shall apply for income or taxable years beginning on and after January 1, 1997.",
     "(c) In addition to the above, for purposes of the tax imposed under Chapter 2 (commencing with Section 23101) for the purpose of exercising its franchise within this state, “corporation” also includes any limited liability company that is classified as an association for California tax purposes.",
     "(d) “Corporation” includes any “corporation” operated by any receiver, liquidator, referee, trustee or other officers or agents appointed by any court, or an assignee for the benefit of creditors.",
     "“Corporation” includes any professional corporation incorporated pursuant to Part 4 (commencing with Section 13400) of Division 3 of Title 1 of the Corporations Code.",
     "(e) Notwithstanding the above, “corporation” also includes a trust organized and operated exclusively for purposes contained in Section 23701d.",
     "(f) No provision of the act adding this subdivision shall be construed to alter existing law with respect to the civil liability of a limited liability company or its members."]
  -- CA:23039@RTC23039.1953134
  | .bank =>
    ["“Bank” includes national banking associations. “Bank” includes any “bank” operated by any receiver, liquidator, referee, trustee or other officers or agents appointed by any court, or an assignee for the benefit of creditors."]
  -- CA:23044@RTC23044.19818252
  | .banking =>
    ["“International banking facility” means a facility represented by a set of asset and liability accounts segregated on the books and records of a commercial bank, the principal office of which is located in this state, and which is incorporated and doing business under the laws of the United States or of this state, a United States branch or agency of a foreign bank, an Edge corporation organized under Section 25 (a) of the Federal Reserve Act, 12 United States Code 611-631, or an Agreement corporation having an agreement or undertaking with the Board of Governors of the Federal Reserve System under Section 25 of the Federal Reserve Act, 12 United States Code 601-604 (a), that includes only international banking facility time deposits (as defined in subsection (a)(2) of Section 204.8 of Regulation D (12 CFR Part 204), as promulgated by the Board of Governors of the Federal Reserve System), and international banking facility extensions of credit (as defined in subsection (a)(3) of Section 204.8 of Regulation D)."]
  -- CA:23049.1@RTC23049.1.199111743
  | .ordinaryPlus =>
    ["Section 64 of the Internal Revenue Code, relating to the definition of ordinary income, shall apply."]
  -- CA:23049.2@RTC23049.2.199111744
  | .ordinaryMinus =>
    ["Section 65 of the Internal Revenue Code, relating to the definition of ordinary loss, shall apply."]
  -- CA:23040@RTC23040.1949557
  | .sources =>
    ["Income derived from or attributable to sources within this State includes income from tangible or intangible property located or having a situs in this State and income from any activities carried on in this State, regardless of whether carried on in intrastate, interstate or foreign commerce."]
  -- CA:23040.1@RTC23040.1.200154323
  | .propertyIncome =>
    ["(a) Notwithstanding Sections 23040 and 25101, income derived from or attributable to sources within this state shall not include:",
     "(1) The distributive share of interest, dividends, and gains from the sale or exchange of qualifying investment securities derived by a corporation that is a partner in a partnership that qualifies as an investment partnership under Section 17955, whether or not the partnership has a usual place of business in this state, if the income from the partnership is the corporation’s only income derived from or attributable to sources within this state.",
     "(2) Income, gain, or loss from stocks or securities received by an alien corporation whose sole activities in this state involve trading in those stocks or securities for the corporation’s own account within the meaning of Section 864(b)(2)(A)(ii) of the Internal Revenue Code, whether the trading is done by the corporation or its employees or through a resident broker, commission agent, custodian, or other agent, and whether or not any employee or agent has discretionary authority to make decisions in effecting the transactions. This paragraph does not apply to a dealer in stocks or securities.",
     "(b) (1) Paragraph (1) of subdivision (a) shall not apply to a corporation that participates in the management of the investment activities of the investment partnership or that is engaged in a unitary business with another corporation or partnership that participates in the management of the investment activities of the partnership or has income derived from or attributable to sources within this state other than income described in paragraph (1) of subdivision (a).",
     "(2) Paragraph (2) of subdivision (a) does not apply to an alien corporation that itself has, or that is engaged in a unitary business with another corporation that has, income derived from or attributable to sources within this state other than income described in paragraph (2) of subdivision (a).",
     "(c) An alien corporation (other than a dealer in stocks or securities) trading in stocks or securities for its own account, as described in paragraph (2) of subdivision (a), is not doing business in this state for purposes of Chapter 2 of this part.",
     "(d) For purposes of this section:",
     "(1) “Alien corporation” means a corporation organized under the laws of a country, or any political subdivision thereof, other than the United States.",
     "(2) “Dealer in stocks or securities” means a dealer in stocks or securities for purposes of Section 864(b)(2)(A)(ii) of the Internal Revenue Code.",
     "(3) “Investment partnership” means a partnership that meets both of the following requirements:",
     "(A) No less than 90 percent of the partnership’s cost of its total assets consist of qualifying investment securities, deposits at banks or other financial institutions, and office space and equipment reasonably necessary to carry on its activities as an investment partnership.",
     "(B) No less than 90 percent of its gross income consists of interest, dividends, and gains from the sale or exchange of qualifying investment securities.",
     "(4) (A) “Qualifying investment securities” include all of the following:",
     "(i) Common stock, including preferred or debt securities convertible into common stock, and preferred stock.",
     "(ii) Bonds, debentures, and other debt securities.",
     "(iii) Foreign and domestic currency deposits or equivalents and securities convertible into foreign securities.",
     "(iv) Mortgage- or asset-backed securities secured by federal, state, or local governmental agencies.",
     "(v) Repurchase agreements and loan participations.",
     "(vi) Foreign currency exchange contracts and forward and futures contracts on foreign currencies.",
     "(vii) Stock and bond index securities and futures contracts, and other similar financial securities and futures contracts on those securities.",
     "(viii) Options for the purchase or sale of any of the securities, currencies, contracts, or financial instruments described in clauses (i) to (vii), inclusive.",
     "(ix) Regulated futures contracts.",
     "(B) “Qualifying investment securities” does not include an interest in a partnership unless that partnership is itself an investment partnership.",
     "(5) “Stocks or securities” has the same meaning as applies to that phrase as used in Section 864(b)(2)(A)(ii) of the Internal Revenue Code.",
     "(e) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1999."]
  -- US:7704
  | .publicFirm =>
    ["For purposes of this title, except as provided in subsection (c), a publicly traded partnership shall be treated as a corporation.",
     "For purposes of this section, the term “publicly traded partnership” means any partnership if—",
     "interests in such partnership are traded on an established securities market, or",
     "interests in such partnership are readily tradable on a secondary market (or the substantial equivalent thereof).",
     "Subsection (a) shall not apply to any publicly traded partnership for any taxable year if such partnership met the gross income requirements of paragraph (2) for such taxable year and each preceding taxable year beginning after December 31, 1987 , during which the partnership (or any predecessor) was in existence. For purposes of the preceding sentence, a partnership shall not be treated as being in existence during any period before the 1st taxable year in which such partnership (or a predecessor) was a publicly traded partnership.",
     "A partnership meets the gross income requirements of this paragraph for any taxable year if 90 percent or more of the gross income of such partnership for such taxable year consists of qualifying income.",
     "This subsection shall not apply to any partnership which would be described in section 851(a) if such partnership were a domestic corporation. To the extent provided in regulations, the preceding sentence shall not apply to any partnership a principal activity of which is the buying and selling of commodities (not described in section 1221(a)(1)), or options, futures, or forwards with respect to commodities.",
     "For purposes of this section—",
     "Except as otherwise provided in this subsection, the term “qualifying income” means—",
     "interest,",
     "dividends,",
     "real property rents,",
     "gain from the sale or other disposition of real property (including property described in section 1221(a)(1)),",
     "income and gains derived from—",
     "the exploration, development, mining or production, processing, refining, transportation (including pipelines transporting gas, oil, or products thereof), or the marketing of any mineral or natural resource (including fertilizer, geothermal energy, and timber), or industrial source carbon dioxide,",
     "the transportation or storage of—",
     "any fuel described in subsection (b), (c), (d), (e), or (k) of section 6426, or any alcohol fuel defined in section 6426(b)(4)(A) or any biodiesel fuel as defined in section 40A(d)(1) or sustainable aviation fuel as defined in section 40B(d)(1), or",
     "liquified hydrogen or compressed hydrogen,",
     "in the case of a qualified facility (as defined in section 45Q(d), without regard to any date by which construction of the facility or equipment is required to begin) not less than 50 percent of the total carbon oxide production of which is qualified carbon oxide (as defined in section 45Q(c))—",
     "the generation, availability for such generation, or storage of electric power at such facility, or",
     "the capture of carbon dioxide by such facility,",
     "the production of electricity from any advanced nuclear facility (as defined in section 45J(d)(2)),",
     "the production of electricity or thermal energy exclusively using a qualified energy resource described in subparagraph (D) or (H) of section 45(c)(1), or",
     "the operation of energy property described in clause (iii) or (vii) of section 48(a)(3)(A) (determined without regard to any requirement under such section with respect to the date on which construction of property begins). 1 1 So in original. The period probably should be a comma.",
     "any gain from the sale or disposition of a capital asset (or property described in section 1231(b)) held for the production of income described in any of the foregoing subparagraphs of this paragraph, and",
     "in the case of a partnership described in the second sentence of subsection (c)(3), income and gains from commodities (not described in section 1221(a)(1)) or futures, forwards, and options with respect to commodities.",
     "For purposes of subparagraph (E), the term “mineral or natural resource” means any product of a character with respect to which a deduction for depletion is allowable under section 611; except that such term shall not include any product described in subparagraph (A) or (B) of section 613(b)(7).",
     "Interest shall not be treated as qualifying income if—",
     "such interest is derived in the conduct of a financial or insurance business, or",
     "such interest would be excluded from the term “interest” under section 856(f).",
     "The term “real property rent” means amounts which would qualify as rent from real property under section 856(d) if—",
     "such section were applied without regard to paragraph (2)(C) thereof (relating to independent contractor requirements), and",
     "stock owned, directly or indirectly, by or for a partner would not be considered as owned under section 318(a)(3)(A) by the partnership unless 5 percent or more (by value) of the interests in such partnership are owned, directly or indirectly, by or for such partner.",
     "The term “qualifying income” also includes any income which would qualify under section 851(b)(2)(A) or 856(c)(2).",
     "In the case of the sale or other disposition of real property described in section 1221(a)(1), gross income shall not be reduced by inventory costs.",
     "If—",
     "a partnership fails to meet the gross income requirements of subsection (c)(2),",
     "the Secretary determines that such failure was inadvertent,",
     "no later than a reasonable time after the discovery of such failure, steps are taken so that such partnership once more meets such gross income requirements, and",
     "such partnership agrees to make such adjustments (including adjustments with respect to the partners) or to pay such amounts as may be required by the Secretary with respect to such period,",
     "then, notwithstanding such failure, such entity shall be treated as continuing to meet such gross income requirements for such period.",
     "As of the 1st day that a partnership is treated as a corporation under this section, for purposes of this title, such partnership shall be treated as—",
     "transferring all of its assets (subject to its liabilities) to a newly formed corporation in exchange for the stock of the corporation, and",
     "distributing such stock to its partners in liquidation of their interests in the partnership.",
     "Subsection (a) shall not apply to an electing 1987 partnership.",
     "For purposes of this subsection, the term “electing 1987 partnership” means any publicly traded partnership if—",
     "such partnership is an existing partnership (as defined in section 10211(c)(2) of the Revenue Reconciliation Act of 1987),",
     "subsection (a) has not applied (and without regard to subsection (c)(1) would not have applied) to such partnership for all prior taxable years beginning after December 31, 1987 , and before January 1, 1998 , and",
     "such partnership elects the application of this subsection, and consents to the application of the tax imposed by paragraph (3), for its first taxable year beginning after December 31, 1997 .",
     "A partnership which, but for this sentence, would be treated as an electing 1987 partnership shall cease to be so treated (and the election under subparagraph (C) shall cease to be in effect) as of the 1st day after December 31, 1997 , on which there has been an addition of a substantial new line of business with respect to such partnership.",
     "There is hereby imposed for each taxable year on the income of each electing 1987 partnership a tax equal to 3.5 percent of such partnership’s gross income for the taxable year from the active conduct of trades and businesses by the partnership.",
     "For purposes of this paragraph, in the case of a partnership which is a partner in another partnership, the gross income referred to in subparagraph (A) shall include the partnership’s distributive share of the gross income of such other partnership from the active conduct of trades and businesses of such other partnership. A similar rule shall apply in the case of lower-tiered partnerships.",
     "For purposes of this title, the tax imposed by this paragraph shall be treated as imposed by chapter 1 other than for purposes of determining the amount of any credit allowable under chapter 1 and shall be paid by the partnership. Section 6655 shall be applied to such partnership with respect to such tax in the same manner as if the partnership were a corporation, such tax were imposed by section 11, and references in such section to taxable income were references to the gross income referred to in subparagraph (A).",
     "An election and consent under this subsection shall apply to the taxable year for which made and all subsequent taxable years unless revoked by the partnership. Such revocation may be made without the consent of the Secretary, but, once so revoked, may not be reinstated."]
  -- CA:17008.5@RTC17008.5.2010141
  | .personalFirm =>
    ["Section 7704 of the Internal Revenue Code, relating to certain publicly traded partnerships treated as corporations, shall apply, except as otherwise provided.",
     "(a) Section 7704(a) of the Internal Revenue Code shall not apply to an electing 1987 partnership, as defined in Section 23038.5, which is subject to the tax imposed by Section 23038.5.",
     "(b) The amendment made to this section by Chapter 611 of the Statutes of 1997 shall apply to taxable years beginning on or after January 1, 1998.",
     "(c) Section 7704(d) of the Internal Revenue Code, relating to qualifying income, shall apply, except as otherwise provided, without regard to taxable year to the same extent as applicable for federal income tax purposes.",
     "(d) The amendment to this section by the act amending this subdivision shall apply to taxable years beginning on or after January 1, 2010."]
  -- CA:23038.5@RTC23038.5.20023534
  | .corporateFirm =>
    ["(a) Section 7704 of the Internal Revenue Code, relating to certain publicly traded partnerships treated as corporations, shall apply, except as otherwise provided.",
     "(b) (1) Section 7704(a) of the Internal Revenue Code shall not apply to an electing 1987 partnership.",
     "(2) For purposes of this subdivision, the term “electing 1987 partnership” means any publicly traded partnership if all of the following apply:",
     "(A) The partnership is an existing partnership (as defined in Section 10211(c)(2) of the Revenue Reconciliation Act of 1987).",
     "(B) Section 7704(a) of the Internal Revenue Code has not applied (and without regard to Section 7704(c)(1) of the Internal Revenue Code would not have applied) to that partnership for all prior taxable years beginning after December 31, 1987, and before January 1, 1998.",
     "(C) (i) The partnership has made the election under Section 7704(g)(2)(C) of the Internal Revenue Code for federal tax purposes.",
     "(ii) The election for federal tax purposes described in clause (i) shall be treated as a binding election and a separate election for state tax purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
     "(iii) The election for federal tax purposes described in clause (i) shall be treated as a binding consent to the application of the tax imposed under paragraph (3) and a separate election for state tax purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
     "(D) A partnership that, but for this subparagraph, would be treated as an electing 1987 partnership shall cease to be so treated (and the election under subparagraph (C) shall cease to be in effect) as of the first day after December 31, 1997, that the partnership is no longer treated as an electing 1987 partnership for federal tax purposes (and the election under Section 7704(g)(2)(C) of the Internal Revenue Code ceases to be in effect for federal tax purposes).",
     "(3) (A) There is hereby imposed for each taxable year beginning on or after January 1, 1998, on the gross income of each electing 1987 partnership a tax equal to 1 percent of that partnership’s gross income from all sources reportable to this state, taking into account Section 25101 and any election under Section 25110, attributable to the active conduct of trades and businesses by the partnership.",
     "(B) The tax shall be due and payable on the date the return of the partnership is required to be filed under Section 18633 and shall be paid by the partnership. The tax shall be paid, collected, and refunded in the same manner as other taxes imposed by this part on corporations, and shall be subject to interest and applicable penalties. Section 19147 shall be applied to the partnership with respect to the tax imposed by this paragraph in the same manner as if references in that section to the taxable income were references to gross income referred to in subparagraph (A).",
     "(C) For purposes of this paragraph, if a partnership is a partner in another partnership, the gross income referred to in subparagraph (A) shall include the partnership’s distributive share of the gross income of the other partnership from all sources reportable to this state, taking into account Section 25101 and any election under Section 25110, attributable to the active conduct of trades and businesses of that other partnership. A similar rule shall apply in the case of lower-tiered partnerships.",
     "(D) The tax imposed by this paragraph shall be treated as imposed by this part other than for purposes of determining the amount of any credit allowable under this part.",
     "(4) The provisions of this subdivision shall apply to the taxable year for which the election described in clause (i) of subparagraph (C) of paragraph (2) is made for federal purposes and all subsequent taxable years unless revoked by the partnership for federal purposes. Any revocation made for federal purposes shall be treated as a binding revocation under this part, but, once so revoked, may not be reinstated and a separate revocation for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
     "(c) The amendment made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1998."]
  -- CA:17039.4@RTC17039.4.2024427
  | .budget25 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2027, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2027, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
     "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
     "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
     "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
     "(3) The credit allowed by Section 17052.2 (relating to credit for foster youth).",
     "(4) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
     "(5) The credit allowed by Section 17052.10 (relating to the elective tax under the Small Business Relief Act).",
     "(6) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
     "(7) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
     "(8) The credit allowed by Section 17054 (relating to credit for personal exemption).",
     "(9) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
     "(10) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
     "(11) The credit allowed by Section 17058 (relating to credit for low-income housing).",
     "(12) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
     "(d) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five-million-dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
     "(e) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
     "(f) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
     "(g) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
     "(h) For taxpayers that make the election under subdivision (k) of Section 17053.98.1, any amount of refundable credits pursuant to that subdivision over the five million dollar ($5,000,000) limitation under this section shall be allowed in the first taxable year for which the limitation under this section is not operative.",
     "(i) If a taxpayer makes the election under both Section 17039.5 and subdivision (k) of Section 17053.98.1 with respect to the credit amount under Section 17053.98.1, the total amount of credit allowed pursuant to both elections shall not exceed the credit amount allowed under subdivision (a) of Section 17053.98.1.",
     "(j) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(k) (1) For taxable years beginning on or after January 1, 2025, and before January 1, 2026, this section shall not apply if, by May 14, 2025, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.",
     "(2) For taxable years beginning on or after January 1, 2026, and before January 1, 2027, this section shall not apply if, by May 14, 2026, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law."]
  -- CA:23036.4@RTC23036.4.20244211
  | .companyBudget25 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2027, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).",
     "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2027, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
     "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five million dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
     "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
     "(e) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
     "(f) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
     "(g) For taxpayers that make the election under subdivision (k) of Section 23698.1, any amount of refundable credits pursuant to that subdivision over the five million dollar ($5,000,000) limitation under this section shall be allowed in the first taxable year for which the limitation under this section is not operative.",
     "(h) If a taxpayer makes the election under both Section 23036.5 and subdivision (k) of Section 23698.1 with respect to the credit amount under Section 23698.1, the total amount of credit allowed pursuant to both elections shall not exceed the credit amount allowed under subdivision (a) of Section 23698.1.",
     "(i) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(j) (1) For taxable years beginning on or after January 1, 2025, and before January 1, 2026, this section shall not apply if, by May 14, 2025, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.",
     "(2) For taxable years beginning on or after January 1, 2026, and before January 1, 2027, this section shall not apply if, by May 14, 2026, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law."]
  -- CA:17039.5@RTC17039.5.2024428
  | .personal25 =>
    ["(a) (1) For taxable years beginning on or after January 1, 2024, and before January 1, 2027, a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).",
     "(2) In each taxable year of the refundable period, the annual refundable credit amount shall be allowed as a credit against the “net tax” computed under this part for the taxable year, and the excess, if any, shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account to the taxpayer.",
     "(b) For purposes of this section, the following definitions shall apply:",
     "(1) “Annual refundable credit amount” means 20 percent of the credit amount for the taxable year.",
     "(2) (A) “Credit amount” means the amount of the qualified credits that would have otherwise been available to reduce net tax in the taxable year of the election but for the limitation under Section 17039.4.",
     "(B) In the case of a pass-thru entity, the “credit amount” refers to the pro rata share or distributive share of the credit passed through to the partner or shareholder of the qualified taxpayer. For purposes of this subparagraph, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
     "(C) In the case of an assigned credit, the “credit amount” refers to the credit amount that was assigned to the taxpayer.",
     "(D) In the case of taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, the “credit amount” refers to the credit amount of all members of the combined report.",
     "(3) “Qualified credits” means the credits subject to the limitation under Section 17039.4.",
     "(4) “Refundable period” means the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section.",
     "(c) No portion of the annual refundable credit amount can be assigned to another taxpayer.",
     "(d) The following shall apply for purposes of the election pursuant to this section:",
     "(1) The taxpayer may make an election for each taxable year beginning on or after January 1, 2024, and before January 1, 2027.",
     "(2) Each election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year that the election is made in the form and manner as prescribed by the Franchise Tax Board.",
     "(e) (1) Any adjustment of an annual refundable credit amount shall be treated as a mathematical error appearing on the return. This includes, but is not limited to, all of the following:",
     "(A) A valid election as required under this section was not made.",
     "(B) The Franchise Tax Board determines that credit amount overstatements in any taxable year resulted in an overstatement in any carryover amount or an overstatement of any refundable credit amount.",
     "(C) The Franchise Tax Board determines that the credit amount was overstated as a result of any subsequent adjustment in the amount of net tax, including, but not limited to, an audit adjustment or claim for refund.",
     "(2) Any amount of tax due resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
     "(f) (1) The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
     "(g) This section shall remain in effect only until December 1, 2034, and as of that date is repealed."]
  -- CA:23036.5@RTC23036.5.20244212
  | .corp25 =>
    ["(a) (1) For taxable years beginning on or after January 1, 2024, and before January 1, 2027, a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).",
     "(2) In each taxable year of the refundable period, the annual refundable credit amount shall be allowed as a credit against the “tax” computed under this part for the taxable year, and the excess, if any, shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account to the taxpayer.",
     "(b) For purposes of this section, the following definitions shall apply:",
     "(1) “Annual refundable credit amount” means 20 percent of the credit amount for the taxable year.",
     "(2) (A) “Credit amount” means the amount of the qualified credits that would have otherwise been available to reduce net tax in the taxable year of the election but for the limitation under Section 23036.4.",
     "(B) In the case of a pass-thru entity, the “credit amount” refers to the pro rata share or distributive share of the credit passed through to the partner or shareholder of the qualified taxpayer. For purposes of this subparagraph, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
     "(C) In the case of an assigned credit, the “credit amount” refers to the credit amount that was assigned to the taxpayer.",
     "(D) In the case of taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, the “credit amount” refers to the credit amount of all members of the combined report.",
     "(3) “Qualified credits” means the credits subject to the limitation under Section 23036.4.",
     "(4) “Refundable period” means the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section.",
     "(c) No portion of the annual refundable credit amount can be assigned to another taxpayer.",
     "(d) The following shall apply for purposes of the election pursuant to this section:",
     "(1) The taxpayer may make an election for each taxable year beginning on or after January 1, 2024, and before January 1, 2027.",
     "(2) Each election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year that the election is made in the form and manner as prescribed by the Franchise Tax Board.",
     "(e) (1) Any adjustment of an annual refundable credit amount shall be treated as a mathematical error appearing on the return. This includes, but is not limited to, all of the following:",
     "(A) A valid election as required under this section was not made.",
     "(B) The Franchise Tax Board determines that credit amount overstatements in any taxable year resulted in an overstatement in any carryover amount or an overstatement of any refundable credit amount.",
     "(C) The Franchise Tax Board determines that the credit amount was overstated as a result of any subsequent adjustment in the amount of net tax, including, but not limited to, an audit adjustment or claim for refund.",
     "(2) Any amount of tax due resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
     "(f) (1) The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
     "(g) This section shall remain in effect only until December 1, 2034, and as of that date is repealed."]
  -- US:7704@GPO2024
  | .priorFirm =>
    ["(a) General rule",
     "For purposes of this title, except as provided in subsection (c), a publicly traded partnership shall be treated as a corporation.",
     "(b) Publicly traded partnership",
     "For purposes of this section, the term \"publicly traded partnership\" means any partnership if—",
     "(1) interests in such partnership are traded on an established securities market, or",
     "(2) interests in such partnership are readily tradable on a secondary market (or the substantial equivalent thereof).",
     "(c) Exception for partnerships with passive-type income",
     "(1) In general",
     "Subsection (a) shall not apply to any publicly traded partnership for any taxable year if such partnership met the gross income requirements of paragraph (2) for such taxable year and each preceding taxable year beginning after December 31, 1987, during which the partnership (or any predecessor) was in existence. For purposes of the preceding sentence, a partnership shall not be treated as being in existence during any period before the 1st taxable year in which such partnership (or a predecessor) was a publicly traded partnership.",
     "(2) Gross income requirements",
     "A partnership meets the gross income requirements of this paragraph for any taxable year if 90 percent or more of the gross income of such partnership for such taxable year consists of qualifying income.",
     "(3) Exception not to apply to certain partnerships which could qualify as regulated investment companies",
     "This subsection shall not apply to any partnership which would be described in section 851(a) if such partnership were a domestic corporation. To the extent provided in regulations, the preceding sentence shall not apply to any partnership a principal activity of which is the buying and selling of commodities (not described in section 1221(a)(1)), or options, futures, or forwards with respect to commodities.",
     "(d) Qualifying income",
     "For purposes of this section—",
     "(1) In general",
     "Except as otherwise provided in this subsection, the term \"qualifying income\" means—",
     "(A) interest,",
     "(B) dividends,",
     "(C) real property rents,",
     "(D) gain from the sale or other disposition of real property (including property described in section 1221(a)(1)),",
     "(E) income and gains derived from the exploration, development, mining or production, processing, refining, transportation (including pipelines transporting gas, oil, or products thereof), or the marketing of any mineral or natural resource (including fertilizer, geothermal energy, and timber), industrial source carbon dioxide, or the transportation or storage of any fuel described in subsection (b), (c), (d), or (e) of section 6426, or any alcohol fuel defined in section 6426(b)(4)(A) or any biodiesel fuel as defined in section 40A(d)(1),",
     "(F) any gain from the sale or disposition of a capital asset (or property described in section 1231(b)) held for the production of income described in any of the foregoing subparagraphs of this paragraph, and",
     "(G) in the case of a partnership described in the second sentence of subsection (c)(3), income and gains from commodities (not described in section 1221(a)(1)) or futures, forwards, and options with respect to commodities.",
     "For purposes of subparagraph (E), the term \"mineral or natural resource\" means any product of a character with respect to which a deduction for depletion is allowable under section 611; except that such term shall not include any product described in subparagraph (A) or (B) of section 613(b)(7).",
     "(2) Certain interest not qualified",
     "Interest shall not be treated as qualifying income if—",
     "(A) such interest is derived in the conduct of a financial or insurance business, or",
     "(B) such interest would be excluded from the term \"interest\" under section 856(f).",
     "(3) Real property rent",
     "The term \"real property rent\" means amounts which would qualify as rent from real property under section 856(d) if—",
     "(A) such section were applied without regard to paragraph (2)(C) thereof (relating to independent contractor requirements), and",
     "(B) stock owned, directly or indirectly, by or for a partner would not be considered as owned under section 318(a)(3)(A) by the partnership unless 5 percent or more (by value) of the interests in such partnership are owned, directly or indirectly, by or for such partner.",
     "(4) Certain income qualifying under regulated investment company or real estate trust provisions",
     "The term \"qualifying income\" also includes any income which would qualify under section 851(b)(2)(A) or 856(c)(2).",
     "(5) Special rule for determining gross income from certain real property sales",
     "In the case of the sale or other disposition of real property described in section 1221(a)(1), gross income shall not be reduced by inventory costs.",
     "(e) Inadvertent terminations",
     "If—",
     "(1) a partnership fails to meet the gross income requirements of subsection (c)(2),",
     "(2) the Secretary determines that such failure was inadvertent,",
     "(3) no later than a reasonable time after the discovery of such failure, steps are taken so that such partnership once more meets such gross income requirements, and",
     "(4) such partnership agrees to make such adjustments (including adjustments with respect to the partners) or to pay such amounts as may be required by the Secretary with respect to such period,",
     "then, notwithstanding such failure, such entity shall be treated as continuing to meet such gross income requirements for such period.",
     "(f) Effect of becoming corporation",
     "As of the 1st day that a partnership is treated as a corporation under this section, for purposes of this title, such partnership shall be treated as—",
     "(1) transferring all of its assets (subject to its liabilities) to a newly formed corporation in exchange for the stock of the corporation, and",
     "(2) distributing such stock to its partners in liquidation of their interests in the partnership.",
     "(g) Exception for electing 1987 partnerships",
     "(1) In general",
     "Subsection (a) shall not apply to an electing 1987 partnership.",
     "(2) Electing 1987 partnership",
     "For purposes of this subsection, the term \"electing 1987 partnership\" means any publicly traded partnership if—",
     "(A) such partnership is an existing partnership (as defined in section 10211(c)(2) of the Revenue Reconciliation Act of 1987),",
     "(B) subsection (a) has not applied (and without regard to subsection (c)(1) would not have applied) to such partnership for all prior taxable years beginning after December 31, 1987, and before January 1, 1998, and",
     "(C) such partnership elects the application of this subsection, and consents to the application of the tax imposed by paragraph (3), for its first taxable year beginning after December 31, 1997.",
     "A partnership which, but for this sentence, would be treated as an electing 1987 partnership shall cease to be so treated (and the election under subparagraph (C) shall cease to be in effect) as of the 1st day after December 31, 1997, on which there has been an addition of a substantial new line of business with respect to such partnership.",
     "(3) Additional tax on electing partnerships",
     "(A) Imposition of tax",
     "There is hereby imposed for each taxable year on the income of each electing 1987 partnership a tax equal to 3.5 percent of such partnership's gross income for the taxable year from the active conduct of trades and businesses by the partnership.",
     "(B) Adjustments in the case of tiered partnerships",
     "For purposes of this paragraph, in the case of a partnership which is a partner in another partnership, the gross income referred to in subparagraph (A) shall include the partnership's distributive share of the gross income of such other partnership from the active conduct of trades and businesses of such other partnership. A similar rule shall apply in the case of lower-tiered partnerships.",
     "(C) Treatment of tax",
     "For purposes of this title, the tax imposed by this paragraph shall be treated as imposed by chapter 1 other than for purposes of determining the amount of any credit allowable under chapter 1 and shall be paid by the partnership. Section 6655 shall be applied to such partnership with respect to such tax in the same manner as if the partnership were a corporation, such tax were imposed by section 11, and references in such section to taxable income were references to the gross income referred to in subparagraph (A).",
     "(4) Election",
     "An election and consent under this subsection shall apply to the taxable year for which made and all subsequent taxable years unless revoked by the partnership. Such revocation may be made without the consent of the Secretary, but, once so revoked, may not be reinstated."]
end TaxLaw.ConstructionLaw
