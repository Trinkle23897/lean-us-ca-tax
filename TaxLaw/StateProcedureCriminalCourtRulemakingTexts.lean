import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureCriminalCourtRulemakingLaw
open Lean

inductive Code where
  | ca19281
  | ca19282
  | ca19285
  | ca19286
  | ca19287
  | ca19288
  | ca19294
  | ca19295x1
  | ca19296
  | ca19297
  | ca19298
  | ca19236
  | ca19266
  | ca19549
  | ca19543
  | ca19542x1
  | ca19545
  | ca19547
  | ca19556
  | ca19547x5
  | ca19548
  | ca19550
  | ca19558
  | ca19548x2
  | ca19548x3
  | ca19551x6
  | ca19548x5
  | ca19551x2
  | ca19551x4
  | ca19548x8
  | ca19548x9
  | ca19551
  | ca19551x1
  | ca19551x5
  | ca19553
  | ca19555
  | ca19557
  | ca19554
  | ca19554x1
  | ca19554x2
  | ca19560
  | ca19561
  | ca19565
  | ca19564
  | ca19503
  | ca19522
  | ca19504
  | ca19504x5
  | ca19504x7
  | ca19517
  | ca19518
  | ca19523
  | ca19523x5
  | ca19528
  | ca19532
  | ca19533
  | ca19802
  | ca19582
  | ca19582x5
  | ca19585
  | ca19586
  | ca19590
  | ca19591
  | ca19602x5
  | ca19604
  | ca19611
  | ca19701
  | ca19701x5
  | ca19705
  | ca19169
  | ca19712
  | ca19713
  | ca19720
  | ca19721
  | ca19707
  | ca19715
  | ca19718
  | ca19719
  | ca7072
  | ca7073
  | ca19732
  | ca19733
  | ca19735
  | ca19736
  | ca7074
  | ca19777x5
  | ca19751
  | ca19761
  | ca19753
  | ca19763
  | ca19754
  | ca19764
  | ca19762
  | ca19752
  | ca19755
  | ca19777
  | ca19161
  | ca19180
  | ca19187
  | ca19166
  | ca19167
  | ca19168
  | ca19170
  | ca19171
  | ca19175
  | ca19176
  | ca19183
  | ca19184
  | ca19185
  | ca19186
  | ca19191
  | ca19192
  | ca19194
  | ca19141x2
  | ca19141x5
  | ca19141x6
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca19281 => "19281"
  | .ca19282 => "19282"
  | .ca19285 => "19285"
  | .ca19286 => "19286"
  | .ca19287 => "19287"
  | .ca19288 => "19288"
  | .ca19294 => "19294"
  | .ca19295x1 => "19295.1"
  | .ca19296 => "19296"
  | .ca19297 => "19297"
  | .ca19298 => "19298"
  | .ca19236 => "19236"
  | .ca19266 => "19266"
  | .ca19549 => "19549"
  | .ca19543 => "19543"
  | .ca19542x1 => "19542.1"
  | .ca19545 => "19545"
  | .ca19547 => "19547"
  | .ca19556 => "19556"
  | .ca19547x5 => "19547.5"
  | .ca19548 => "19548"
  | .ca19550 => "19550"
  | .ca19558 => "19558"
  | .ca19548x2 => "19548.2"
  | .ca19548x3 => "19548.3"
  | .ca19551x6 => "19551.6"
  | .ca19548x5 => "19548.5"
  | .ca19551x2 => "19551.2"
  | .ca19551x4 => "19551.4"
  | .ca19548x8 => "19548.8"
  | .ca19548x9 => "19548.9"
  | .ca19551 => "19551"
  | .ca19551x1 => "19551.1"
  | .ca19551x5 => "19551.5"
  | .ca19553 => "19553"
  | .ca19555 => "19555"
  | .ca19557 => "19557"
  | .ca19554 => "19554"
  | .ca19554x1 => "19554.1"
  | .ca19554x2 => "19554.2"
  | .ca19560 => "19560"
  | .ca19561 => "19561"
  | .ca19565 => "19565"
  | .ca19564 => "19564"
  | .ca19503 => "19503"
  | .ca19522 => "19522"
  | .ca19504 => "19504"
  | .ca19504x5 => "19504.5"
  | .ca19504x7 => "19504.7"
  | .ca19517 => "19517"
  | .ca19518 => "19518"
  | .ca19523 => "19523"
  | .ca19523x5 => "19523.5"
  | .ca19528 => "19528"
  | .ca19532 => "19532"
  | .ca19533 => "19533"
  | .ca19802 => "19802"
  | .ca19582 => "19582"
  | .ca19582x5 => "19582.5"
  | .ca19585 => "19585"
  | .ca19586 => "19586"
  | .ca19590 => "19590"
  | .ca19591 => "19591"
  | .ca19602x5 => "19602.5"
  | .ca19604 => "19604"
  | .ca19611 => "19611"
  | .ca19701 => "19701"
  | .ca19701x5 => "19701.5"
  | .ca19705 => "19705"
  | .ca19169 => "19169"
  | .ca19712 => "19712"
  | .ca19713 => "19713"
  | .ca19720 => "19720"
  | .ca19721 => "19721"
  | .ca19707 => "19707"
  | .ca19715 => "19715"
  | .ca19718 => "19718"
  | .ca19719 => "19719"
  | .ca7072 => "7072"
  | .ca7073 => "7073"
  | .ca19732 => "19732"
  | .ca19733 => "19733"
  | .ca19735 => "19735"
  | .ca19736 => "19736"
  | .ca7074 => "7074"
  | .ca19777x5 => "19777.5"
  | .ca19751 => "19751"
  | .ca19761 => "19761"
  | .ca19753 => "19753"
  | .ca19763 => "19763"
  | .ca19754 => "19754"
  | .ca19764 => "19764"
  | .ca19762 => "19762"
  | .ca19752 => "19752"
  | .ca19755 => "19755"
  | .ca19777 => "19777"
  | .ca19161 => "19161"
  | .ca19180 => "19180"
  | .ca19187 => "19187"
  | .ca19166 => "19166"
  | .ca19167 => "19167"
  | .ca19168 => "19168"
  | .ca19170 => "19170"
  | .ca19171 => "19171"
  | .ca19175 => "19175"
  | .ca19176 => "19176"
  | .ca19183 => "19183"
  | .ca19184 => "19184"
  | .ca19185 => "19185"
  | .ca19186 => "19186"
  | .ca19191 => "19191"
  | .ca19192 => "19192"
  | .ca19194 => "19194"
  | .ca19141x2 => "19141.2"
  | .ca19141x5 => "19141.5"
  | .ca19141x6 => "19141.6"

def Code.words : Code → List String
  -- CA:19281@RTC19281.199412428
  | .ca19281 =>
    ["(a) The Legislature finds that it is essential for fiscal purposes that the program authorized by this part be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criteria, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board or Controller in implementing and administering the program required by this article.",
    "(b) Except as provided in subdivision (a), any standard, criteria, procedure, determination, rule, notice, or guideline that otherwise would be subject to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall be approved by a majority vote of the Franchise Tax Board."]
  -- CA:19282@RTC19282.20251716
  | .ca19282 =>
    ["(a) Except as otherwise provided in subdivision (e), amounts collected under this article shall be transmitted to the Treasurer and deposited in the State Treasury to the credit of the Court Collection Account in the General Fund, which is hereby created. Amounts deposited in the Court Collection Account shall, less an amount that is equal to the costs incurred by the Franchise Tax Board in administering the program authorized by this article, be transferred by the Controller either to the county or to the state fund to which the amount due was originally owing or as otherwise directed by contractual agreement. If the amount collected is not sufficient to satisfy the amounts referred for collection pursuant to Section 19280 that are to be paid by an offender, then the amount paid shall be allocated for distribution on a pro rata basis, as defined in subdivision (d), except in counties where the board of supervisors has established a priority of payment for amounts collected under this article pursuant to Section 1203.1d of the Penal Code. The amount that is equal to the costs incurred by the Franchise Tax Board in administering the program authorized by this article shall be transferred by the Controller to the General Fund for the purpose of recovering the amount expended by the Franchise Tax Board from General Fund appropriations for the purpose of implementing and administering the program authorized by this article, and related statutes as added or amended by the act adding this article.",
    "(b) It is the intent of the Legislature that costs to the Franchise Tax Board to administer this article for the 2025–26 fiscal year and each fiscal year thereafter not exceed 20 percent of the amount it collects pursuant to this article.",
    "(c) Notwithstanding Section 13340 of the Government Code, all moneys deposited in the Court Collection Account pursuant to this section are hereby continuously appropriated, without regard to fiscal years, for purposes of making distributions pursuant to subdivision (a).",
    "(d) For purposes of this section, “pro rata basis” means a distribution determined as follows: the sum of the amounts referred for collection pursuant to Section 19280 to be paid by an offender shall be allocated and distributed in the same proportion that each of the elements has to the sum.",
    "(e) For amounts collected pursuant to a restitution fine or restitution order, subdivision (a) is modified to require the deposit and disbursement of funds collected under this article to be in accordance with the laws relating to reimbursement of the State Restitution Fund."]
  -- CA:19285@RTC19285.20202115
  | .ca19285 =>
    ["For purposes of this article:",
    "(a) “CalSavers Retirement Savings Program” shall have the same meaning as “CalSavers Retirement Savings Program” as described in subdivision (b) of Section 100000 of the Government Code.",
    "(b) “Eligible employer” shall have the same meaning as “eligible employer” as described in subdivision (d) of Section 100000 of the Government Code."]
  -- CA:19286@RTC19286.20202115
  | .ca19286 =>
    ["(a) (1) Penalties imposed pursuant to Title 21 (commencing with Section 100000) of the Government Code, upon an eligible employer for failure to comply with Title 21 (commencing with Section 100000) of the Government Code, may be referred by the CalSavers Retirement Savings Board to the Franchise Tax Board for collection under guidelines prescribed by the Franchise Tax Board.",
    "(2) The Franchise Tax Board shall establish criteria for referral that shall include setting forth a minimum dollar amount subject to referral and collection.",
    "(b) Upon written notice to a noncompliant eligible employer from the Franchise Tax Board, any amount referred to the Franchise Tax Board under subdivision (a) shall be treated as final and due and payable to the State of California, and may be collected from the eligible employer by the Franchise Tax Board in any manner authorized under the law for collection of a delinquent personal income tax liability, except that an overpayment of any liability imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part shall not be credited against any balance due pursuant to this section.",
    "(c) Any information, information sources, or enforcement remedies and capabilities available to the CalSavers Retirement Savings Board or the state referring to the amount due described in subdivision (a) shall be available to the Franchise Tax Board to be used in conjunction with, or independent of, the information, information sources, or remedies and capabilities available to the Franchise Tax Board.",
    "(d) The activities required to implement and administer this article shall not interfere with the primary mission of the Franchise Tax Board to administer Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001).",
    "(e) A collection under this article is not a payment of income taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)."]
  -- CA:19287@RTC19287.20202115
  | .ca19287 =>
    ["(a) The Franchise Tax Board shall issue a first notice of the imposition of a penalty for noncompliance with Title 21 (commencing with Section 100000) of the Government Code to an eligible employer after the CalSavers Retirement Savings Board informs the Franchise Tax Board of the eligible employer’s noncompliance",
    "(b) Unless an appeal is filed pursuant to Section 19288, within 90 days after the issuance of the first notice, as provided in subdivision (a), the Franchise Tax Board shall issue a second notice of the imposition of a penalty for noncompliance under Title 21 (commencing with Section 100000) of the Government Code to an eligible employer.",
    "(c) If an appeal is filed pursuant to Section 19288, within 90 days after a determination by the Franchise Tax Board sustaining the penalty, the Franchise Tax Board shall issue a second notice of the imposition of a penalty for noncompliance under Title 21 (commencing with Section 100000) of the Government Code to an eligible employer."]
  -- CA:19288@RTC19288.20202115
  | .ca19288 =>
    ["(a) Within 90 days after the issuance of the notice described in subdivision (a) of Section 19287, an eligible employer may appeal the imposition of a penalty for noncompliance under Title 21 (commencing with Section 100000) of the Government Code.",
    "(b) The Franchise Tax Board shall hear and determine an eligible employer’s appeal of the CalSavers Retirement Savings Board’s imposition of a penalty as provided in Government Code Section 100033.",
    "(c) The Franchise Tax Board, upon the conclusion of the appeal shall notify the eligible employer and the CalSavers Retirement Savings Board of its determination in writing."]
  -- CA:19294@RTC19294.202125617
  | .ca19294 =>
    ["(a) For purposes of this section, the following definitions shall apply:",
    "(1) “CalOSBA” or “office” means the Office of Small Business Advocate within the Governor’s Office of Business and Economic Development.",
    "(2) “Recaptured grant amount” means the amount identified in any recommendation for recapture of a grant approved, in whole or in part, by CalOSBA.",
    "(b) CalOSBA shall provide to the Franchise Tax Board a list of grantees and their respective recaptured grant amounts as approved, in whole or in part, by CalOSBA pursuant to Section 12100.82.5 or 12100.91.5 of the Government Code for collection.",
    "(c) Any recaptured grant amount shall be treated as final and due and payable to the State of California, and shall be collected from the grantee by the Franchise Tax Board in any manner authorized under the law for collection of a delinquent personal income tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes, and any overpayment of any liability imposed under this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001) shall be credited against any balance due pursuant to this section.",
    "(d) The Controller may, in the Controller’s discretion, offset any amount due a grantee by a state agency against any recaptured grant amount pursuant to Article 2 (commencing with Section 12410) of Chapter 5 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(e) This part, Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001) shall apply to amounts provided to the Franchise Tax Board under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this article, except to the extent that any provision is either inconsistent with this article or is not relevant to this article.",
    "(f) For amounts that CalOSBA provided to the Franchise Tax Board for collection under subdivision (b), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the grantee and the amount is paid within 15 days after the date of notice, interest shall not be imposed for the period after the date of notice.",
    "(g) Any information, information sources, or enforcement remedies and capabilities available to CalOSBA or the state with respect to the recaptured grant amount described in subdivision (b) shall be available to the Franchise Tax Board to be used in conjunction with, or independent of, the information, information sources, or remedies and capabilities available to the Franchise Tax Board.",
    "(h) The activities required to implement and administer this article shall not interfere with the primary mission of the Franchise Tax Board to administer Part 10 (commencing with Section 17001), this part, and Part 11 (commencing with Section 23001).",
    "(i) A collection under this article is not a payment of income taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)."]
  -- CA:19295.1@RTC19295.1.20227365
  | .ca19295x1 =>
    ["(a) For purposes of this section, all the following definitions shall apply:",
    "(1) “California Small Business and Nonprofit COVID-19 Supplemental Paid Sick Leave Relief Grant Program” or “program” means the grant program established under Article 9.1 (commencing with Section 12100.96) of Chapter 1.6 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(2) “GO-Biz” or “office” means the Governor’s Office of Business and Economic Development.",
    "(3) “Recaptured grant amount” means the amount identified in any recommendation for recapture of a grant approved, in whole or in part, by GO-Biz.",
    "(b) GO-Biz shall provide to the Franchise Tax Board a list of grantees and their respective recaptured grant amounts as approved, in whole or in part, by GO-Biz pursuant to Section 12100.97 of the Government Code for collection.",
    "(c) Any recaptured grant amount shall be treated as final and due and payable to the State of California, and shall be collected from the grantee by the Franchise Tax Board in any manner authorized under the law for collection of a delinquent personal income tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes, and any overpayment of any liability imposed under this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001) shall be credited against any balance due pursuant to this section.",
    "(d) The Controller may, in the Controller’s discretion, offset any amount due a grantee by a state agency against any recaptured grant amount pursuant to Article 2 (commencing with Section 12410) of Chapter 5 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(e) This part, Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001) shall apply to amounts provided to the Franchise Tax Board under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this article, except to the extent that any provision is either inconsistent with this article or is not relevant to this article.",
    "(f) For amounts that GO-Biz provided to the Franchise Tax Board for collection under subdivision (b), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the grantee and the amount is paid within 15 days after the date of notice, interest shall not be imposed for the period after the date of notice.",
    "(g) Any information, information sources, or enforcement remedies and capabilities available to GO-Biz or the state with respect to the recaptured grant amount described in subdivision (b) shall be available to the Franchise Tax Board to be used in conjunction with, or independent of, the information, information sources, or remedies and capabilities available to the Franchise Tax Board.",
    "(h) The activities required to implement and administer this article shall not interfere with the primary mission of the Franchise Tax Board to administer Part 10 (commencing with Section 17001), this part, and Part 11 (commencing with Section 23001).",
    "(i) A collection under this article is not a payment of income taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)."]
  -- CA:19296@RTC19296.202125619
  | .ca19296 =>
    ["For purposes of this article, all of the following definitions apply:",
    "(a) “California Competes Grant Program” means the program that authorizes the grants allowed under Article 4.4 (commencing with Section 12096.6) of Chapter 1.6 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(b) “Committee” means the California Competes Tax Credit Committee established in Section 18410.2.",
    "(c) “GO-Biz” means the Governor’s Office of Business and Economic Development.",
    "(d) “Qualified grantee” means an applicant for grants the California Competes Grant Program that satisfies the requirements of subdivision (b) of Section 12096.6.1 of the Government Code.",
    "(e) “Recaptured grant amount” shall mean the amount identified in any recommendation for recapture of a grant approved, in whole or in part, by the committee pursuant to the California Competes Grant Program and Section 18410.2 of this code."]
  -- CA:19297@RTC19297.202125620
  | .ca19297 =>
    ["(a) GO-Biz shall provide to the Franchise Tax Board a list of qualified grantees and their respective recaptured grant amounts as approved, in whole or in part, by the committee pursuant to Section 18410.2 for collection.",
    "(b) Any recaptured grant amount shall be treated as final and due and payable to the State of California, and shall be collected from the qualified grantee by the Franchise Tax Board in any manner authorized under the law for collection of a delinquent personal income tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes, and any overpayment of any liability imposed under this part or, Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) shall be credited against any balance due pursuant to this section.",
    "(c) The Controller may, in the Controller’s discretion, offset any amount due a qualified grantee by a state agency against any recaptured grant amount pursuant to Article 2 (commencing with Section 12410) of Chapter 5 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(d) This part and Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001) shall apply to amounts provided to the Franchise Tax Board under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this article, except to the extent that any provision is either inconsistent with this article or is not relevant to this article.",
    "(e) For amounts that GO-Biz provided to the Franchise Tax Board for collection under subdivision (a), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the qualified grantee and the amount is paid within 15 days after the date of notice, interest shall not be imposed for the period after the date of notice.",
    "(f) Any information, information sources, or enforcement remedies and capabilities available to GO-Biz or the state with respect to the recaptured grant amount described in subdivision (a) shall be available to the Franchise Tax Board to be used in conjunction with, or independent of, the information, information sources, or remedies and capabilities available to the Franchise Tax Board.",
    "(g) The activities required to implement and administer this article shall not interfere with the primary mission of the Franchise Tax Board to administer Part 10 (commencing with Section 17001), this part, and Part 11 (commencing with Section 23001).",
    "(h) A collection under this article is not a payment of income taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) of Division 2 this code."]
  -- CA:19298@RTC19298.202125621
  | .ca19298 =>
    ["(a) The Franchise Tax Board and GO-Biz may prescribe regulations as necessary or appropriate to carry out the purposes of this article.",
    "(b) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of the Government Code) shall not apply to any regulation, standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board or GO-Biz pursuant to this article.",
    "(c) Except as provided in this article, Section 19542 shall apply to all information obtained by the Franchise Tax Board and GO-Biz for the purpose of administering the California Competes Grant Program.",
    "(d) Notwithstanding Section 19542, the Franchise Tax Board may disclose information to GO-Biz and GO-Biz may disclose information to the Franchise Tax Board to facilitate the collection of recaptured grant amounts under this article."]
  -- CA:19236@RTC19236.200064717
  | .ca19236 =>
    ["For purposes of issuing a warrant pursuant to this article:",
    "(a) (1) No levy may be issued on any property or right to property to be sold in accordance with the Code of Civil Procedure until a thorough investigation of the status of the property has been completed by the Franchise Tax Board.",
    "(2) For purposes of paragraph (1), an investigation of the status of any property shall include all of the following:",
    "(A) A verification of the taxpayer’s liability.",
    "(B) The completion of an analysis to determine whether the expense of the sale process to the state exceeds the liability for which the levy would be issued.",
    "(C) The determination that the equity in the property is sufficient to yield net proceeds from the sale of the property to apply to the liability.",
    "(D) A thorough consideration of alternative collection methods.",
    "(b) If the amount of the levy does not exceed five thousand dollars ($5,000), no levy may be issued on either of the following:",
    "(1) Any real property used as a residence by the taxpayer.",
    "(2) Any real property of the taxpayer (other than real property which is rented) used by any other individual as a residence.",
    "(c) Notwithstanding the investigation required under subdivision (a):",
    "(1) The principal residence of the taxpayer may not be sold except in accordance with Article 4 (commencing with Section 704.710) of Chapter 4 of Division 2 of Title 9 of the Code of Civil Procedure, which requires a court order for sale.",
    "(2) Tangible personal property or real property (other than real property which is rented or a principal residence) used in the trade or business of an individual taxpayer may not be levied unless:",
    "(A) The levy is approved in writing by the assistant executive officer for collection (or delegate), or",
    "(B) The Franchise Tax Board finds that collection of tax is in jeopardy. The officer, or delegate, may not approve a levy under subparagraph (A) unless the officer determines that the taxpayer’s other assets subject to collection are insufficient to pay the amount due, together with expenses of the proceedings.",
    "(d) This section shall be operative for any warrant issued on or after the effective date of the act adding this section."]
  -- CA:19266@RTC19266.20132001
  | .ca19266 =>
    ["(a) (1) The Franchise Tax Board, in coordination with financial institutions doing business in this state, shall operate a Financial Institution Record Match System utilizing automated data exchanges to the maximum extent feasible.",
    "(2) The Franchise Tax Board shall prescribe any rules and regulations that may be necessary or appropriate to implement this section. These rules and regulations shall include all of the following:",
    "(A) A structure by which financial institutions, or their designated data-processing agents, shall receive from the Franchise Tax Board the file or files of delinquent debtors that the institution shall match with its own list of accountholders to identify delinquent tax debtor accountholders at the institution.",
    "(B) An option by which financial institutions without the technical ability to process the data exchange, or without the ability to employ a third-party data processor to process the data exchange, may forward to the Franchise Tax Board a list of all accountholders and their social security numbers or other taxpayer identification numbers, so that the Franchise Tax Board shall match that list with the file or files of delinquent tax debtors.",
    "(C) Authority for the Franchise Tax Board to exempt a financial institution from the requirements of this section if the Franchise Tax Board determines that the financial institution participation would not generate sufficient revenue to be cost effective for the Franchise Tax Board.",
    "(D) Authority for the Franchise Tax Board to temporarily suspend the requirements of this section for a financial institution if the financial institution provides the Franchise Tax Board with a written notice from its supervisory banking authority that it is determined to be undercapitalized, significantly undercapitalized, or critically undercapitalized as defined by FDIC Regulation 325.103(b)(3), (4), and (5) or NCUA Regulation 702.102. The notice provided pursuant to this subparagraph shall be subject to the protections of Section 19542.",
    "(b) The Financial Institution Record Match System shall not be subject to any limitation set forth in Chapter 20 (commencing with Section 7460) of Division 7 of Title 1 of the Government Code. However, any use of the information, other than information relating to an address, provided pursuant to this section for any purpose other than the collection of amounts identified in paragraphs (1), (2), and (3) shall be a violation of Section 19542.",
    "(1) Delinquent amounts due the board, as imposed under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), Part 1.7 (commencing with Section 7280), Part 3 (commencing with Section 8601), Part 3.5 (commencing with Section 9401), Part 6 (commencing with Section 11201), Part 13 (commencing with Section 30001), Part 14 (commencing with Section 32001), Part 18.5 (commencing with Section 38101), Part 19 (commencing with Section 40001), Part 20 (commencing with Section 41001), Part 22 (commencing with Section 43001), Part 22.5 (commencing with Section 44000), Part 23 (commencing with Section 45001), Part 24 (commencing with Section 46001), Part 26 (commencing with Section 50101), Part 30 (commencing with Section 55001), or Part 31 (commencing with Section 60001).",
    "(2) Delinquent amounts due the Employment Development Department, as imposed under the Unemployment Insurance Code, or other debts or penalty assessments referred to the Employment Development Department for collection.",
    "(3) Delinquent franchise or income tax or other debts referred to the Franchise Tax Board for collection, as imposed under Part 5 (commencing with Section 10701), Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001).",
    "(c) (1) To effectuate the Financial Institution Record Match System, financial institutions subject to this section shall provide to the Franchise Tax Board on a quarterly basis the name, record address, and other addresses, social security number or other taxpayer identification number, and other identifying information for each delinquent tax debtor, as identified by the Franchise Tax Board by name and social security number or other taxpayer identification number, who maintains an account at the institution.",
    "(2) The first data file created by the Franchise Tax Board for purposes of matching tax debtor records to financial institution accountholder records shall be limited to 600,000 tax debtor records. The number of tax debtor records included in a subsequent data file created by the Franchise Tax Board may be increased by no more than 600,000 tax debtor records greater than the number of tax debtor records included in the immediately preceding data file until all eligible tax debtor records are included in the data match file.",
    "(d) Unless otherwise required by law, a financial institution furnishing a report or providing information to the Franchise Tax Board pursuant to this section shall not disclose to a depositor or an accountholder, or a codepositor or coaccountholder, that the name, address, social security number or other taxpayer identification number, or other identifying information of that delinquent tax debtor has been received from or furnished to the Franchise Tax Board.",
    "(e) A financial institution shall incur no obligation or liability to any person arising from any of the following:",
    "(1) Furnishing information to the Franchise Tax Board as required by this section.",
    "(2) Failing to disclose to a depositor or accountholder that the name, address, social security number or other taxpayer identification number, or other identifying information of that delinquent tax debtor was included in the data exchange with the Franchise Tax Board required by this section.",
    "(3) Any other action taken in good faith to comply with the requirements of this section.",
    "(f) The Franchise Tax Board may institute civil proceedings to enforce this section.",
    "(g) Any financial institution that willfully fails to comply with the rules and regulations promulgated by the Franchise Tax Board for the administration of delinquent tax collections, unless it is shown to the satisfaction of the Franchise Tax Board that the failure is due to reasonable cause, shall be assessed a penalty upon notice and demand of the Franchise Tax Board and collected in the same manner as tax. The penalty imposed under this section shall be in an amount equal to fifty dollars ($50) for each record not provided, but the total imposed on that financial institution for all such failures during any calendar year shall not exceed one hundred thousand dollars ($100,000).",
    "(h) For purposes of this section:",
    "(1) “Account” means a demand deposit account, share or share draft account, checking or negotiable withdrawal order account, savings account, time deposit account, or money market mutual fund account, regardless of whether the account bears interest.",
    "(2) “Financial institution” means:",
    "(A) A depository institution, as defined in Section 1813(c) of Title 12 of the United States Code.",
    "(B) An institution-affiliated party, as defined in Section 1813(u) of Title 12 of the United States Code.",
    "(C) A federal credit union or state credit union, as defined in Section 1752 of Title 12 of the United States Code, including an institution-affiliated party of a credit union, as defined in Section 1786(r) of Title 12 of the United States Code.",
    "(D) A benefit association, insurance company, safe deposit company, money-market fund, or similar entity authorized to do business in this state.",
    "(3) “Delinquent tax debtor” means any of the following:",
    "(A) Any person liable for any tax, fee, or surcharge amounts, and any penalty, interest, or other amounts required to be paid to the board, where the liability remains unpaid after 30 days from demand for payment by the board, and the person is not making current timely installment payments on the liability under an installment payment agreement as provided by law.",
    "(B) Any person liable for any amounts required to be paid to the Employment Development Department or for any debts or penalty assessments referred to the Employment Development Department for collection and the person is not making current timely installment payments on the liability under an approved installment payment agreement as provided by law.",
    "(C) Any person liable for any income or franchise tax or other debt referred to the Franchise Tax Board for collection as imposed under Part 5 (commencing with Section 10701), Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001), including tax, penalties, interest, and fees, where the tax or debt, including the amount, if any, referred to the Franchise Tax Board for collection remains unpaid after 30 days from demand for payment by the Franchise Tax Board, and the person is not making current timely installment payments on the liability under an agreement pursuant to Section 19008.",
    "(i) A financial institution shall be reimbursed by the Franchise Tax Board for actual costs incurred to implement this section. Upon receipt of an invoice from the financial institution, cost reimbursement by the Franchise Tax Board shall be limited to the following:",
    "(1) For one-time startup costs of a financial institution, no more than two thousand five hundred dollars ($2,500).",
    "(2) For data matching costs of a financial institution, other than one-time startup costs, no more than two hundred fifty dollars ($250) per calendar quarter.",
    "(j) The first data exchange for purposes of matching tax debtor records to financial institution accountholder records shall occur no earlier than April 1, 2012.",
    "(k) This section shall be operative 120 days after the effective date of Chapter 14 of the Statutes of 2011 and shall apply with respect to persons that are delinquent tax debtors on and after that date.",
    "(1) Notwithstanding any other law, on or after January 1, 2013, and on a quarterly basis thereafter, the board and the Employment Development Department shall, in the format and manner specified by the Franchise Tax Board, provide their respective delinquent tax debtor information to the Franchise Tax Board for inclusion in the Financial Institution Record Match System.",
    "(2) The Franchise Tax Board shall include the delinquent tax debtor information provided by the board and the Employment Development Department in its data file used to match delinquent tax debtor records to financial institution accountholder records.",
    "(3) The Franchise Tax Board shall provide the board or the Employment Development Department, as applicable, with any matched financial institution accountholder record information resulting from the delinquent tax debtor information provided by the board or the Employment Development Department.",
    "(4) The board and the Employment Development Department shall reimburse the Franchise Tax Board for any costs incurred by the Franchise Tax Board related to the implementation and administration of this section with respect to delinquent tax debtors described in subparagraph (A) or (B), respectively, of paragraph (3) of subdivision (h).",
    "(l) The amendments to this section by the act adding this subdivision shall apply to information provided pursuant to this section before, on, and after the effective date of that act."]
  -- CA:19549@RTC19549.19933126
  | .ca19549 =>
    ["For purposes of this article:",
    "(a) “Return” means any tax or information return, or claim for refund required by, or provided for or permitted under, the provisions of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part which is filed with the Franchise Tax Board by, on behalf of, or with respect to any person, estate, or trust, and any amendment or supplement thereto, including supporting schedules, attachments, or lists which are supplemental to, or part of, the return so filed.",
    "(b) “Return information” means a taxpayer’s identity, the nature, source, or amount of his, her, or its income, payments, receipts, deductions, exemptions, credits, assets, liabilities, net worth, tax liability, tax withheld, deficiencies, overassessments, or tax payments, whether the taxpayer’s return was, is being, or will be examined or subject to other investigation or processing, or any other data, received by, recorded by, prepared by, furnished to, or collected by the Franchise Tax Board with respect to a return or with respect to the determination of the existence, or possible existence, of liability, or the amount thereof, of any person under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part for any tax, addition to tax, penalty, interest, fine, forfeiture, or other imposition, or offense.",
    "(c) “Taxpayer return information” means return information as defined in subdivision (b) which is filed with, or furnished to, the Franchise Tax Board by or on behalf of the taxpayer to whom the return information relates.",
    "(d) “Tax administration” means the administration, management, conduct, direction, and supervision of the execution and application of Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), Part 11 (commencing with Section 23001), and this part."]
  -- CA:19543@RTC19543.19933126
  | .ca19543 =>
    ["(a) “Business affairs,” as used in this article means the details relative to the business activities of the entity as disclosed by the return but shall exclude extraneous matters, such as the exact corporate title, corporate number, the date of commencement of business in this state, taxable year adopted, filing date of return, name, date and title of individuals signing affidavit to the return, due date of taxes, taxes unpaid, entity’s address, private address of officers and directors.",
    "(b) Extraneous matters shall not be disclosed unless the request for the information states the names of the entities as to which information is desired and only if there is no reason to believe that the information will be used for commercial list purposes."]
  -- CA:19542.1@RTC19542.1.19986233
  | .ca19542x1 =>
    ["(a) Except as otherwise provided by this article, it shall be unlawful for any person described in Section 19542 to willfully inspect any confidential information furnished or secured pursuant to this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001). For purposes of this section, “inspection” means any examination of confidential information. Any willful unauthorized inspection or unwarranted disclosure or use of confidential information by the persons described in Section 19542 is a misdemeanor.",
    "(b) The Franchise Tax Board shall notify a taxpayer of any known incidents of willful unauthorized inspection or unwarranted disclosure or use of his or her confidential tax records, but only if criminal charges have been filed for the willful unauthorized inspection or unwarranted disclosure."]
  -- CA:19545@RTC19545.19933126
  | .ca19545 =>
    ["A return or return information may be disclosed in a judicial or administrative proceeding pertaining to tax administration, if any of the following apply:",
    "(a) The taxpayer is a party to the proceeding, or the proceeding arose out of, or in connection with, determining the taxpayer’s civil or criminal liability, or the collection of the taxpayer’s civil liability with respect to any tax imposed under this part.",
    "(b) The treatment of an item reflected on the return is directly related to the resolution of an issue in the proceeding.",
    "(c) The return or return information directly relates to a transactional relationship between a person who is a party to the proceeding and the taxpayer which directly affects the resolution of an issue in the proceeding."]
  -- CA:19547@RTC19547.19933126
  | .ca19547 =>
    ["In a matter involving tax administration under this part, a return or return information shall be open to inspection by the Attorney General or other legal representatives of the state, if any of the following apply:",
    "(a) The taxpayer is or may be a party to the proceeding, or the proceeding arose out of, or in connection with, determining the taxpayer’s civil or criminal liability, or the collection of the taxpayer’s civil liability with respect to any tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(b) The treatment of an item reflected on the return is or may be related to the resolution of an issue in the proceeding or investigation.",
    "(c) The return or return information relates or may relate to a transactional relationship between a person who is a party to the proceeding and the taxpayer, which affects or may affect, the resolution of an issue in the proceeding or investigation.",
    "In addition, the Attorney General may inspect any report or return required under this part when required in the enforcement of any public or charitable trust or in compelling adherence to any charitable purposes for which any nonprofit corporation is formed."]
  -- CA:19556@RTC19556.200192026
  | .ca19556 =>
    ["(a) The Franchise Tax Board may disclose to persons described in paragraphs (1) to (4), inclusive, tax return and return information solely for use in an action or proceeding affecting the personnel rights of an employee or former employee, or in preparation of the action or proceeding, but only to the extent the Franchise Tax Board determines that the return or return information is, or may be, relevant and material to the action or proceeding. Tax return and return information may be disclosed pursuant to this section to any of the following persons:",
    "(1) An employee or former employee of the Franchise Tax Board who is, or may be, a party to an administrative action or proceeding affecting the personnel rights of that employee or former employee.",
    "(2) Upon written request by the employee or former employee, to the employee’s or former employee’s duly authorized legal representative.",
    "(3) Officers and employees of the Franchise Tax Board for use in any action or proceeding affecting the rights of an employee or former employee, to the extent necessary to advance or protect the interests of the State of California.",
    "(4) An administrative law judge, administrative board member, judge, or justice, or authorized officer or employee thereof, in connection with an administrative hearing, adjudication, or appeal thereof, related to an action or proceeding affecting the personnel rights of an employee or former employee.",
    "(b) For purposes of this section, an action or proceeding affecting the personnel rights of an employee or former employee of the Franchise Tax Board means an action proceeding arising under either of the following:",
    "(1) The State Civil Service Act (Part 2 (commencing with Section 18500) of Division 5 of the Government Code).",
    "(2) The Ralph C. Dills Act (Chapter 10.3 (commencing with Section 3512) of Division 4 of Title 1 of the Government Code).",
    "(c) Any unauthorized disclosure by a person described in paragraphs (1) to (4), inclusive, of subdivision (a) of any tax return or return information disclosed to that person pursuant to this section shall be subject to criminal penalty and civil liability under this part for that unauthorized disclosure."]
  -- CA:19547.5@RTC19547.5.20105564
  | .ca19547x5 =>
    ["(a) (1) Notwithstanding any provision of law, the Franchise Tax Board shall make available to the Attorney General a list of retail sellers and manufacturers required to disclose efforts to eradicate slavery and human trafficking pursuant to Section 1714.43 of the Civil Code. The list shall be based on tax returns filed for taxable years beginning on or after January 1, 2011.",
    "(2) Each list required by this section shall be submitted annually to the Attorney General by November 30, 2012, and each November 30 thereafter. The list shall be derived from original tax returns received by the Franchise Tax Board on or before December 31, 2011, and each December 31 thereafter.",
    "(b) Each annual list required by this section shall include the following information for each retail seller or manufacturer:",
    "(1) Entity name.",
    "(2) California identification number."]
  -- CA:19548@RTC19548.19994786
  | .ca19548 =>
    ["(a) The Franchise Tax Board, upon request by the California Parent Locator Service, may disclose to the California Parent Locator Service, pursuant to Section 17505 or 17506 of the Family Code, any taxpayer return information that may be of assistance in locating alleged abducting or absent parents, spouses, or former spouses, in enforcing their liability for child support or the liability for spousal support, in establishing a parent and child relationship, and in locating and returning abducted children to their parents.",
    "(b) Information disclosed to the California Parent Locator Service pursuant to subdivision (a) shall be disseminated by the California Parent Locator Service only as provided for by, and only for the purposes specified in, Section 17505 or 17506 of the Family Code."]
  -- CA:19550@RTC19550.20053494
  | .ca19550 =>
    ["(a) Pursuant to Section 817.5 of the Penal Code, the Franchise Tax Board, upon request from the Department of Justice, a court, or any California law enforcement agency and in a form and manner prescribed by the Franchise Tax Board, shall provide to the Department of Justice, the court, or the law enforcement agency the address of any person represented to be a person for whom there is an outstanding arrest warrant.",
    "(b) (1) Pursuant to Section 290.9 of the Penal Code, the Franchise Tax Board shall, upon request from the Department of Justice, provide to the Department of Justice the address of any person represented to be a person who is in violation of his or her duty to register under Section 290 of the Penal Code.",
    "(2) This subdivision shall be operative with respect to requests made on or after January 1, 2005, pursuant to Section 290.9 of the Penal Code, as added by Section 1 of Chapter 127 of the Statutes of 2004."]
  -- CA:19558@RTC19558.201071956
  | .ca19558 =>
    ["(a) Subject to the limitations of this section and federal law, the Franchise Tax Board may provide the Public Employees’ Retirement System with the names and addresses or other identification or location information from income tax returns or other records required under Part 10 (commencing with Section 17001) or this part, for both of the following:",
    "(1) Solely for the purposes of disbursing unclaimed benefits pursuant to Chapter 13 (commencing with Section 21250) and Chapter 14 (commencing with Section 21490) of Part 3 of Division 5 of Title 2 of the Government Code and distributing member statements on an annual basis.",
    "(2) Until June 30, 2016, solely for the purpose of filing required data pursuant to the Early Retiree Reinsurance Program (Sec. 1102, Public Law 111-148; 42 U.S.C. Sec. 18002), Part 149 of Title 45 of the Code of Federal Regulations, and related departmental directives.",
    "(b) Neither the Public Employees’ Retirement System, nor its agents, nor any of its current or former officers or employees, shall disclose or use any information obtained pursuant to this section except as provided in this section. Any disclosure not authorized by this section is a misdemeanor.",
    "(c) The Franchise Tax Board may from time to time review the use of information provided to the Public Employees’ Retirement System pursuant to this section and the Public Employees’ Retirement System shall provide the Franchise Tax Board with access for that purpose. The reviews shall be limited to ensuring that the Public Employees’ Retirement System uses the information provided by the Franchise Tax Board only in the manner specified in subdivision (a). The Franchise Tax Board shall report all findings to the Public Employees’ Retirement System."]
  -- CA:19548.2@RTC19548.2.20257664
  | .ca19548x2 =>
    ["(a) Notwithstanding any other law and in accordance with Section 120962 of the Health and Safety Code, the State Department of Public Health shall disclose the name and individual taxpayer identification number (ITIN) or social security number of an applicant for, or recipient of services pursuant to Chapter 6 (commencing with Section 120950) of Part 4 of Division 105 of the Health and Safety Code to the Franchise Tax Board for the purpose of verifying the modified adjusted gross income of, any tax-exempt interest received by, any tax-exempt social security benefits received by, and any foreign earned income of an applicant or recipient.",
    "(b) (1) The Franchise Tax Board, upon receipt of this information, shall inform the State Department of Public Health of all of the following:",
    "(A) The amounts of the federal adjusted gross income received by the taxpayer household as reported by the taxpayer to the Franchise Tax Board.",
    "(B) The amounts of the California adjusted gross income received by the taxpayer household as reported by the taxpayer to the Franchise Tax Board or as adjusted by the Franchise Tax Board.",
    "(C) The amount of any tax-exempt interest received by the taxpayer household, as reported to the Franchise Tax Board.",
    "(D) The amount of any tax-exempt social security benefits received by the taxpayer household, as reported to the Franchise Tax Board.",
    "(E) The amount of any foreign earned income of the taxpayer household, as reported to the Franchise Tax Board.",
    "(F) The family size of the taxpayer household, as reported to the Franchise Tax Board.",
    "(2) The Franchise Tax Board shall provide the information to the State Department of Public Health for the most recent taxable year that the Franchise Tax Board has information available, and shall include the first and last name, date of birth, and the ITIN or social security number of the taxpayer.",
    "(c) (1) Information provided by the State Department of Public Health pursuant to this section shall constitute confidential public health records as defined in Section 121035 of the Health and Safety Code, and shall remain subject to the confidentiality protections and restrictions on further disclosure by the recipient under subdivisions (d) and (e) of Section 121025 of the Health and Safety Code.",
    "(2) Prior to accessing confidential HIV-related public health records, Franchise Tax Board staff and contractors shall be required to annually sign a confidentiality agreement developed by the State Department of Public Health that includes information related to the penalties under Section 121025 of the Health and Safety Code for a breach of confidentiality and the procedures for reporting a breach of confidentiality under subdivision (j) of Section 121022 of the Health and Safety Code. Those agreements shall be reviewed annually by the State Department of Public Health.",
    "(3) The Franchise Tax Board shall return or destroy all information received from the State Department of Public Health after completing the exchange of information.",
    "(d) For purposes of this section, “foreign earned income” also includes any deduction taken for the housing expenses of an individual while living abroad pursuant to Section 911 of Title 26 of the Internal Revenue Code.",
    "(e) For purposes of this section, “household” means the applicant or recipient, and, in addition, the applicant’s or recipient’s spouse or registered domestic partner, and all other individuals for whom the applicant or recipient, or the applicant’s or recipient’s spouse or registered domestic partner, is allowed a federal income tax deduction for the taxable year.",
    "(f) For purposes of this section, “family size” has the meaning given to that term in Section 36B(d)(1) of Title 26 of the Internal Revenue Code, and includes same or opposite sex married couples, registered domestic partners, and any dependent, as defined by Section 152 of Title 26 of the Internal Revenue Code, of either spouse or registered domestic partner."]
  -- CA:19548.3@RTC19548.3.201725020
  | .ca19548x3 =>
    ["(a) Notwithstanding any other law, the Scholarshare Investment Board shall disclose the name and individual taxpayer identification number (ITIN) or social security number of a participant in a qualified tuition program established pursuant to Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of Division 5 of Title 3 of the Education Code to the Franchise Tax Board for the purpose of verifying the income eligibility for participants of any of the programs administered by the Scholarshare Investment Board.",
    "(b) (1) The Franchise Tax Board, upon receipt of this information, shall inform the Scholarshare Investment Board of both of the following:",
    "(A) The amounts of the federal adjusted gross income as reported by the taxpayer to the Franchise Tax Board.",
    "(B) The amounts of the California adjusted gross income as reported by the taxpayer to the Franchise Tax Board or as adjusted by the Franchise Tax Board.",
    "(2) The Franchise Tax Board shall provide the information to the Scholarshare Investment Board for the most recent taxable year that the Franchise Tax Board has information available, and shall include the first and last name, date of birth, and the ITIN or social security number of the taxpayer.",
    "(c) The Franchise Tax Board shall return or destroy all information received from the Scholarshare Investment Board after completing the exchange of information."]
  -- CA:19551.6@RTC19551.6.202410104
  | .ca19551x6 =>
    ["(a) (1) Notwithstanding any other law, the Treasurer shall disclose to the Franchise Tax Board, through information-sharing agreements or data interfaces, information described in paragraph (2) for the sole purpose of determining eligibility under the California Hope, Opportunity, Perseverance, and Empowerment (HOPE) for Children Trust Account Act (Chapter 16.1 (commencing with Section 18997.5) of Part 6 of Division 9 of the Welfare and Institutions Code).",
    "(2) The information authorized to be disclosed pursuant to paragraph (1) is limited to information necessary to verify eligibility, including, but not limited to, name, individual taxpayer identification number (ITIN) or social security number, date of birth, and other information needed under the California Hope, Opportunity, Perseverance, and Empowerment (HOPE) for Children Trust Account Act (Chapter 16.1 (commencing with Section 18997.5) of Part 6 of Division 9 of the Welfare and Institutions Code) to verify the income of individuals.",
    "(b) (1) The Franchise Tax Board, after receipt of the information described in subdivision (a), shall disclose to the Treasurer, through information-sharing agreements or data interfaces, the amounts of the federal adjusted gross income as reported by the taxpayer to the Franchise Tax Board.",
    "(2) The Franchise Tax Board shall only provide the information described in paragraph (1) if available in the records of the Franchise Tax Board and with respect to taxpayers for whom the Treasurer provided the information under subdivision (a).",
    "(3) The Franchise Tax Board shall provide the information described in paragraph (1) to the Treasurer for the most recent and preceding taxable year that the Franchise Tax Board has information available.",
    "(4) The Franchise Tax Board shall not disclose or provide any federal tax information.",
    "(c) (1) The information provided to the Treasurer under this section is subject to Section 19542.",
    "(2) The Treasurer, or any current or former officer, employee, or agent of the Treasurer, shall not disclose or use any information obtained from the Franchise Tax Board pursuant to this section except for the purpose described in subdivision (a).",
    "(d) The Franchise Tax Board shall return or destroy all information received from the Treasurer after completing the exchange of information under this section."]
  -- CA:19548.5@RTC19548.5.20128152
  | .ca19548x5 =>
    ["(a) (1) The Franchise Tax Board may, upon request, disclose to the California Health Benefit Exchange, the State Department of Health Care Services, the Managed Risk Medical Insurance Board, and county departments and agencies, returns or return information described in paragraph (2) in the records of the Franchise Tax Board, through information sharing agreements or data interfaces, to verify or determine eligibility of an individual for Medi-Cal benefits, the Healthy Families Program, the Access for Infants and Mothers Program, health benefits, tax credits, health insurance subsidies, or cost-sharing reductions through the Exchange.",
    "(2) The returns and return information that may be disclosed pursuant to this section is limited to the following:",
    "(A) Information necessary to validate or make the eligibility determination, including wages, withholdings, identifying information, and credits.",
    "(B) The demographic information of any taxpayer.",
    "(C) Tax refund information of any taxpayer.",
    "(3) In addition to the penalties under this article for unauthorized use or disclosure of the information disclosed pursuant to this section by any deputy, agent, clerk, officer, or employee of any agency receiving information pursuant to this section, any information received from the Franchise Tax Board as a result of this section shall be subject to the information sharing and confidentiality requirements in paragraph (8) of subdivision (a) of Section 100504 of the Government Code.",
    "(b) (1) This section shall not be construed to supersede the requirements and protections in the California Right to Financial Privacy Act under Chapter 20 (commencing with Section 7460) of Division 7 of Title 1 of the Government Code in obtaining information in possession of any financial institution.",
    "(2) This section shall not be construed to supersede or replace or in any way modify any privacy and information security requirements and protections in federal and state law regarding protected health information or personally identifiable information, including, but not limited to, the federal Health Insurance Portability and Accountability Act (HIPAA), the Information Practices Act of 1977 (Chapter 1 (commencing with Section 1798) of Title 1.8 of Part 4 of Division 3 of the Civil Code), Section 14100.2 of the Welfare and Institutions Code, and any other state or federal laws that are intended to, or have the effect of, protecting individual privacy and information security in any circumstance.",
    "(c) The Franchise Tax Board may require reimbursement for costs incurred in providing information specified in this Section."]
  -- CA:19551.2@RTC19551.2.202026425
  | .ca19551x2 =>
    ["(a) Notwithstanding Section 19542, the Franchise Tax Board shall, upon request, when necessary for Employment Development Department (EDD) unemployment program administration, disclose to the EDD return or return information described in subdivision (b) in the records of the Franchise Tax Board, through information sharing agreements or data interfaces. These EDD unemployment programs include, but are not limited to, the federal Pandemic Unemployment Assistance program, Section 2102 of the federal Coronavirus Aid, Relief, and Economic Security Act (15 U.S.C. Sec. 9021), and any extension of this program, and the federal Disaster Unemployment Assistance program, Section 410 of the federal Robert T. Stafford Disaster Relief and Emergency Assistance Act (42 U.S.C. Sec. 5177).",
    "(b) The return and return information authorized to be disclosed pursuant to this section are limited to information necessary to verify income, which may include, but not be limited to, earnings, identifying information, net profit and loss, self-employment, or other information needed for administration of the unemployment programs administered by the EDD."]
  -- CA:19551.4@RTC19551.4.2022724
  | .ca19551x4 =>
    ["(a) Notwithstanding Section 19542, the Franchise Tax Board may disclose to the State Department of Social Services return or return information described in subdivision (b) through information sharing agreements or data interfaces.",
    "(b) The return and return information authorized to be disclosed pursuant to this section is limited to information necessary to verify eligibility, including, but not limited to, earnings, identifying information, or other information needed for administration of the foster youth tax credit under Section 17052.2.",
    "(c) (1) The information provided to the State Department of Social Services under this section is subject to Section 19542.",
    "(2) The State Department of Social Services and any officer, employee, or agent, or former officer, employee, or agent, of the State Department of Social Services shall not disclose or use any information obtained from the Franchise Tax Board pursuant to this section except for the purpose of administration of the foster youth tax credit under Section 17052.2."]
  -- CA:19548.8@RTC19548.8.20193841
  | .ca19548x8 =>
    ["(a) (1) The Franchise Tax Board shall disclose to the California Health Benefit Exchange individual income tax return information described in paragraph (2) and other information related to the income tax return in the records of the Franchise Tax Board, through information sharing agreements or data interfaces, for purposes of providing the notification required under Section 100720 of the Government Code.",
    "(2) Individual income tax return information that may be disclosed to the California Health Benefit Exchange pursuant to this section is limited to the following information from the individual income tax return of a taxpayer who fails to report minimum essential coverage, as required by Section 100705 of the Government Code, or fails to reconcile the advanced premium assistance subsidy, as required by Section 100810 of the Government Code:",
    "(A) Taxpayer name or, in the case of taxpayers filing a joint return, the names of both spouses or domestic partners.",
    "(B) Full mailing address listed on the return.",
    "(C) Number and age of household dependents.",
    "(D) Gross income.",
    "(E) Number of months the applicable individual, as defined in Section 61000, and the applicable individual’s applicable spouse and applicable dependents, if any, as defined in Section 61000, were covered by minimum essential coverage.",
    "(F) The amount of the penalty paid or owed by a taxpayer.",
    "(G) Whether the taxpayer or any of the taxpayer’s dependents claimed an exemption from the Minimum Essential Coverage Individual Mandate established pursuant to Title 24 (commencing with Section 100700) of the Government Code and the Individual Shared Responsibility Penalty assessed pursuant to Part 32 (commencing with Section 61000), and which exemption or exemptions were claimed.",
    "(H) Whether the taxpayer reconciled the premium assistance subsidy advanced pursuant to Title 25 (commencing with Section 100800) of the Government Code with the premium assistance subsidy granted.",
    "(b) The Franchise Tax Board may require reimbursement from the California Health Benefit Exchange for costs incurred in providing the information specified in this section."]
  -- CA:19548.9@RTC19548.9.20221703
  | .ca19548x9 =>
    ["(a) (1) The Franchise Tax Board, upon receiving authorization and the information from the taxpayer pursuant to Section 18543, shall disclose to the California Health Benefit Exchange the individual income tax return information described in paragraph (2), through information sharing agreements or data interfaces, for purposes of providing notification under subdivision (b) of Section 100720 of the Government Code.",
    "(2) Individual income tax return information that may be disclosed to the California Health Benefit Exchange pursuant to this section is limited to the following information from the individual income tax return of a taxpayer that provides the authorization described in Section 18543:",
    "(A) Taxpayer name, or in the case of taxpayers filing a joint return, the names of both spouses or domestic partners.",
    "(B) Full mailing address listed on the return.",
    "(C) Number and age of household dependents.",
    "(D) Gross income.",
    "(b) The Franchise Tax Board may require reimbursement from the California Health Benefit Exchange for costs incurred in providing the information specified in this section."]
  -- CA:19551@RTC19551.2018526
  | .ca19551 =>
    ["(a) The Franchise Tax Board may permit the Commissioner of Internal Revenue of the United States, other tax officials of this state, the Multistate Tax Commission, the proper officer of any state imposing an income tax or a tax measured by income or the authorized representative of that officer, or the tax officials of Mexico, if a reciprocal agreement exists, to inspect the income tax returns of any taxpayer, or may furnish to the commission, or the officer or the authorized representative thereof an abstract of the return or supply thereto information concerning any item of income contained in any return or disclosed by the report of any investigation of the income or return. The information shall be furnished to the Multistate Tax Commission, the federal or state officer or his or her representative, or the officials of Mexico for tax purposes only. Except when furnished pursuant to a written agreement, information furnished pursuant to this section shall be furnished only if the request is in the form of an affidavit under penalty of perjury stating that the purpose for the request relates to an investigation of the tax specified in the request and that the information will be used in the ordinary performance of the applicant’s official duties.",
    "(b) Notwithstanding subdivision (a), and except as otherwise provided in 19551.1, tax officials of political subdivisions of this state shall request information from the Franchise Tax Board by affidavit only. At the time a tax official makes the request, he or she shall provide the affected person with a copy of the affidavit and, upon request, make the information obtained available to that person.",
    "(c) For purposes of this section, “reciprocal agreement” means a formal agreement to exchange information between national taxing officials of Mexico and taxing authorities of the State Board of Equalization, the Franchise Tax Board, and the Employment Development Department. Furthermore, the reciprocal agreement shall be limited to the exchange of information that is essential for tax administration purposes only. Taxing authorities of the State of California shall be granted tax information only on California residents. Taxing authorities of Mexico shall be granted tax information only on Mexican nationals.",
    "(d) This section shall become operative on January 1, 2019."]
  -- CA:19551.1@RTC19551.1.2018527
  | .ca19551x1 =>
    ["(a) (1) The Franchise Tax Board may permit the tax officials of any city, county, or city and county to enter into a reciprocal agreement with the Franchise Tax Board to obtain tax information from the Franchise Tax Board, as specified in subdivision (b).",
    "(2) For purposes of this section, “reciprocal agreement” means a formal agreement to exchange information for tax administration purposes between tax officials of a city, county, or city and county, and the Franchise Tax Board.",
    "(b) The information furnished to tax officials of a city, county, or city and county under this section shall be limited as follows:",
    "(1) The tax officials of a city, county, or city and county are authorized to receive information only with respect to taxpayers with an address as reflected on the Franchise Tax Board’s records within the jurisdictional boundaries of the city, county, or city and county who report income from a trade or business to the Franchise Tax Board.",
    "(2) The tax information that may be provided by the Franchise Tax Board to a city, county, or city and county is limited to a taxpayer’s name, address, social security or taxpayer identification number, and business activity code.",
    "(3) Tax information provided to the taxing authority of a city, county, or city and county shall not be furnished to, or used by, any person other than an employee of that taxing authority and shall be utilized in a form and manner to safeguard the tax information as required by the Franchise Tax Board, including, but not limited to:",
    "(A) The completion of a data exchange security questionnaire provided by the Franchise Tax Board prior to approval of a data exchange by the Franchise Tax Board.",
    "(B) The tax official of a city, county, or city and county shall allow for an onsite safeguard review conducted by the Franchise Tax Board.",
    "(C) The completion of disclosure training provided by the Franchise Tax Board and a confidentiality statement signed by all employees with access to information provided by the Franchise Tax Board confirming the requirement of data security with respect to that information and acknowledging awareness of penalties for unauthorized access or disclosure under Sections 19542 and 19552 of this code and Section 502 of the Penal Code.",
    "(D) The tax official of a city, county, or city and county shall notify the Franchise Tax Board within 24 hours upon discovery of any incident of unauthorized or suspected unauthorized access or disclosure of the tax information and provide a detailed report of the incident and the parties involved.",
    "(E) All records received by the tax officials of a city, county, or city and county shall be destroyed in a manner to make them unusable or unreadable so an individual record may no longer be ascertained in a timeframe specified by the Franchise Tax Board.",
    "(4) The information provided to the tax officials of the city, county, or city and county by the Franchise Tax Board under this section is subject to Section 19542, and may not be used for any purpose other than the city, county, or city and county’s tax enforcement, or as otherwise authorized by state or federal law.",
    "(5) Section 19542.1 applies to this section.",
    "(c) The Franchise Tax Board may not provide any information pursuant to this section until all of the following have occurred:",
    "(1) An agreement has been executed between a city, county, or city and county and the Franchise Tax Board, that provides that an amount equal to all first year costs necessary to furnish the city, county, or city and county information pursuant to this section shall be received by the Franchise Tax Board before the Franchise Tax Board incurs any costs associated with the activity permitted by this section. For purposes of this section, first year costs include costs associated with, but not limited to, the purchasing of equipment, the development of processes, and labor.",
    "(2) An agreement has been executed between a city, county, or city and county and the Franchise Tax Board, that provides that the annual costs incurred by the Franchise Tax Board, as a result of the activity permitted by this section, shall be reimbursed by the city, county, or city and county to the Franchise Tax Board.",
    "(3) Pursuant to the agreement described in paragraph (1), the Franchise Tax Board has received an amount equal to the first year costs.",
    "(d) Any information, other than the type of tax information specified in subdivision (b), may be requested by the tax officials of a city, county, or city and county from the Franchise Tax Board by affidavit. At the time a tax official makes the request, he or she shall provide the person whose information is the subject of the request, with a copy of the affidavit and, upon request, make the information obtained available to that person.",
    "(e) This section does not invalidate any other law. This section does not preclude any city, county, or city and county from obtaining information about individual taxpayers, including those taxpayers not subject to this section, by any other means permitted by state or federal law.",
    "(f) Nothing in this section shall be construed to affect any obligations, rights, or remedies regarding personal information provided under state or federal law.",
    "(g) Notwithstanding subdivision (c), the Franchise Tax Board shall waive a city, county, or city and county’s reimbursement of the Franchise Tax Board’s cost if a city, county, or city and county enters into a reciprocal agreement as defined in paragraph (2) of subdivision (a). The reciprocal agreement shall specify that each party shall bear its own costs to furnish the data involved in the exchange authorized by this section and Section 19551.5, and a city, county, or city and county shall be precluded from obtaining reimbursement as specified under Section 5 of the act adding this subdivision."]
  -- CA:19551.5@RTC19551.5.2018528
  | .ca19551x5 =>
    ["(a) Notwithstanding any other law, each city, county, or city and county that assesses a city, county, or city and county business tax or requires a city, county, or city and county business license shall, upon the request of the Franchise Tax Board, annually submit to the Franchise Tax Board the information that is collected in the course of administration of the city, county, or city and county’s business tax or business license program, as described in subdivision (b).",
    "(b) Information, collected in the course of administration of the city, county, or city and county’s business tax or business license program, shall be limited to the following:",
    "(1) Name of the business, if the business is a corporation, partnership, or limited liability company, or the owner’s name if the business is a sole proprietorship.",
    "(2) Business mailing address.",
    "(3) Federal employer identification number, if applicable, or the business owner’s social security number, if known.",
    "(4) Standard Industrial Classification (SIC) Code or North American Industry Classification System (NAICS) Code.",
    "(5) Business start date.",
    "(6) Business cease date.",
    "(7) City, county, or city and county account or license number.",
    "(8) Ownership type.",
    "(c) The reports required under this section shall be filed on magnetic media such as tapes or compact discs, through a secure electronic process, or in other machine-readable form, according to standards prescribed by regulations promulgated by the Franchise Tax Board.",
    "(d) Cities that receive a request from the Franchise Tax Board shall begin providing to the Franchise Tax Board the information required by this section as soon as economically feasible, but no later than December 31, 2009. The information shall be furnished annually at a time and in the form that the Franchise Tax Board may prescribe by regulation.",
    "(e) The city, county, or city and county data provided to the Franchise Tax Board under this section is subject to Section 19542, and may not be used for any purpose other than state tax enforcement or as otherwise authorized by law.",
    "(f) If a city, county, or city and county enters into a reciprocal agreement with the Franchise Tax Board pursuant to subdivision (a) of Section 19551.1, the city, county, or city and county shall also waive reimbursement for costs incurred to provide information required under this section and shall be precluded from obtaining reimbursement as specified under Section 5 of Chapter 345 of the Statutes of 2008. The reciprocal agreement shall specify that each party shall bear its own costs to furnish the data involved in the exchange authorized by Section 19551.1 and this section, and the Franchise Tax Board shall be precluded from obtaining reimbursement as specified under subdivision (c) of Section 19551.1.",
    "(g) A city, county, or city and county shall not be required to provide information to the Franchise Tax Board pursuant to this section if the Franchise Tax Board fails to provide tax information to the city, county, or city and county pursuant to a reciprocal agreement entered into pursuant to subdivision (a) of Section 19551.1 for reasons other than concerns related to confidentiality of tax information provided to the city, county, or city and county."]
  -- CA:19553@RTC19553.19933126
  | .ca19553 =>
    ["(a) Subject to the limitations of subdivision (b) of this section and federal law, the Franchise Tax Board may permit the Director of Social Services or deputy directors to inspect the income tax returns of applicants for aid, recipients of aid, or responsible relatives, or in lieu of the inspection, the State Franchise Tax Board may provide the director or deputy directors an abstract of the income tax return requested, or supply information concerning any item of income contained in the return or disclosed by the report of any investigation of the income or return of the applicant for aid, recipient of aid or responsible relative.",
    "(b) The right of the director or deputy directors to inspect income tax records or obtain the other information as provided in this section shall be limited to the records for the current year and the year preceding inspection of applicants or recipients of assistance under Division 9 (commencing with Section 10000) of the Welfare and Institutions Code, and the responsible relatives of the applicants or recipients. The information obtained pursuant to this section shall be used or disclosed only for the purpose of enabling the Director of Social Services or his or her deputy directors to verify or determine the eligibility or entitlement of an applicant for, or recipient of, public social services or the obligation of a responsible relative.",
    "(c) The counties are authorized to request the information as provided in this section from the Director of Social Services or deputy directors. The director may release the information to the director of a county from which the applicant or recipient receives aid and the information shall be used or disclosed by the director of the county only for the purpose specified in subdivision (b).",
    "(d) The applicant or recipient or responsible relative whose income tax records have been requested of the Franchise Tax Board shall be notified by mail that the request has been made at the time of the request."]
  -- CA:19555@RTC19555.201471165
  | .ca19555 =>
    ["(a) Notwithstanding any other law, the State Department of Social Services and the Department of Health Care Services shall inform the Franchise Tax Board of the names and social security numbers of applicants for, or recipients of, public social services programs under Division 9 (commencing with Section 10000) of the Welfare and Institutions Code.",
    "(b) The Franchise Tax Board, upon receipt of this information, may inform the departments of any such applicant or recipient who received unearned income within the most recent available tax year, as reflected on magnetic tape information returns supplied to the Franchise Tax Board by payers, or on the magnetic tape prepared by the Franchise Tax Board which reflects paper information returns supplied to the Franchise Tax Board by payers. In addition, the Franchise Tax Board may provide, from those sources, the departments with the payee’s name, social security number, and address; the payer’s name and federal employer identification number, including branch code numbers, if applicable, and address; the dollar amount and type of unearned income; and any identifying account numbers.",
    "(c) The Franchise Tax Board shall return all information received from the departments after completing the exchange of information.",
    "(d) This section shall be implemented only to the extent it is funded in the annual Budget Act."]
  -- CA:19557@RTC19557.19933126
  | .ca19557 =>
    ["(a) Notwithstanding any other provision of law, the California Student Aid Commission may annually inform the Franchise Tax Board of the names and social security numbers of the following persons who have, as part of the Student Aid Application for California, signed an authorization in a form and manner mutually agreeable to the Franchise Tax Board and the California Student Aid Commission for the release by the Franchise Tax Board of tax information to the California Student Aid Commission:",
    "(1) All applicants for, or recipients of, student financial aid.",
    "(2) Parents of dependent applicants for, or recipients of, student financial aid.",
    "(3) Spouses of applicants for, or recipients of, student financial aid.",
    "(b) The California Student Aid Commission shall submit the names and social security numbers as authorized in subdivision (a) in the form and manner prescribed by the Franchise Tax Board.",
    "(c) Upon receipt of this information, the Franchise Tax Board may provide the California Student Aid Commission, from state tax returns of individuals described in subdivision (a), their California adjusted gross income and the California income adjustments as are necessary to calculate their federal adjusted gross income, or any other information from their state tax return, that can be provided by the Franchise Tax Board through its automated process, that the California Student Aid Commission needs to administer the program for which the authorization was given.",
    "(d) All versions of the Student Aid Application for California shall include the authorization described in subdivision (a). The Franchise Tax Board may from time to time audit these authorizations. All processors of the Student Aid Application for California shall provide the Franchise Tax Board with access to any records necessary for completing these audits. The Franchise Tax Board shall report all audit findings to the California Student Aid Commission.",
    "(e) Any unwarranted disclosure or use of the tax information described in subdivision (c) by the California Student Aid Commission, or its employees and officers thereof, is a misdemeanor as provided in Section 19552."]
  -- CA:19554@RTC19554.2021921
  | .ca19554 =>
    ["(a) Subject to the limitations of this section and federal law, the Franchise Tax Board may provide the Controller with the address or other identification or location information from income tax returns or other records which is necessary for the Controller to locate owners of unclaimed property pursuant to Title 10 (commencing with Section 1300) of Part 3 of the Code of Civil Procedure.",
    "(b) Subject to the limitations of this section and Section 6103(d) of the Internal Revenue Code, the Franchise Tax Board may provide the Controller, on an annual basis, with the following information from business entity income tax returns or other business entity records maintained by the Franchise Tax Board:",
    "(1) The taxpayer’s name.",
    "(2) The taxpayer’s identification number.",
    "(3) The taxpayer’s address.",
    "(4) The taxpayer’s principal business activity code.",
    "(5) The taxpayer’s entity status and the date that the Franchise Tax Board last updated the taxpayer’s entity status.",
    "(6) The taxpayer’s revenue range.",
    "(7) Whether the taxpayer previously filed an unclaimed property report with the Controller, and, if applicable, both of the following:",
    "(A) The date filed of the taxpayer’s last report.",
    "(B) The amount remitted on the taxpayer’s last report.",
    "(c) (1) The information provided to the Controller under this section is subject to Section 19542.",
    "(2) Neither the Controller nor any officer, employee, or agent, or former officer, employee, or agent of the Controller may disclose or use any information obtained from the Franchise Tax Board pursuant to this section except for the purpose of locating owners of unclaimed property as provided in subdivision (a), or for the purpose of determining compliance with the Unclaimed Property Law (Title 10 (commencing with Section 1300) of Part 3 of the Code of Civil Procedure), as provided in subdivision (b).",
    "(d) For purposes of this section:",
    "(1) “Income” means net income as reported on Forms 100, 100S, and 100W, ordinary income as reported on Form 565, total income as reported on Form 568, or total gross receipts as reported on Form 199.",
    "(2) “Revenue range” is a range of income amounts determined by the Franchise Tax Board.",
    "(3) “Unclaimed property” has the same meaning as defined in Section 1300 of the Code of Civil Procedure.",
    "(4) “Unclaimed property report” means the report and remittance required to be filed pursuant to Sections 1530 and 1532 of the Code of Civil Procedure."]
  -- CA:19554.1@RTC19554.1.2022514
  | .ca19554x1 =>
    ["(a) Notwithstanding Section 19542, subject to the limitations of this section and federal law, the Franchise Tax Board may provide to the Controller return or return information, including identifying information and other information necessary for the Controller to make payments to “qualified recipients” pursuant to Section 8150, 8150.2, or 8161 of the Welfare and Institutions Code.",
    "(b) (1) The information provided to the Controller under this section is subject to Section 19542.",
    "(2) The Controller and any officer, employee, or agent, or former officer, employee, or agent, of the Controller shall not disclose or use any information obtained from the Franchise Tax Board pursuant to this section except for the purpose of making payments pursuant to Section 8150, 8150.2, or 8161 of the Welfare and Institutions Code.",
    "(c) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:19554.2@RTC19554.2.2022515
  | .ca19554x2 =>
    ["(a) (1) Notwithstanding Section 19542, subject to the limitations of this section and federal law, the Franchise Tax Board may disclose to any third-party vendor with an existing contract for services relating to the distribution of payments to “qualified recipients,” as defined in Section 8161 of the Welfare and Institutions Code, return or return information, including identifying information, that the Franchise Tax Board determines is necessary for the third-party vendor to provide services relating to the distribution of payments to “qualified recipients” pursuant to Chapter 4.9 (commencing with Section 8160) of Division 8 of Welfare and Institutions Code.",
    "(2) For purposes of this section, “existing contract for services relating to the distribution of payments” means the contract for services entered into pursuant to Section 8163 of the Welfare and Institutions Code.",
    "(b) (1) The information provided to a third-party vendor under this section is subject to Section 19542.",
    "(2) Any third-party vendor and any officer, employee, or agent, or former officer, employee, or agent, of a third-party vendor shall not disclose or use any information obtained from the Franchise Tax Board pursuant to this section except for the purpose of providing services relating to the distribution of payments pursuant to Section 8161 of the Welfare and Institutions Code.",
    "(c) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:19560@RTC19560.20047153
  | .ca19560 =>
    ["(a) The Franchise Tax Board shall provide the Wildlife Conservation Board, within a reasonable time, information on the amount of the tax credit claimed under Chapter 7 (commencing with Section 37030) of Division 28 of the Public Resources Code, with respect to each qualified contribution, as described in Section 17053.30 or 23630, that is claimed during that year, and any other information the Wildlife Conservation Board requires to correctly allocate the credit to the appropriate bond fund section, appropriation, department, and, if applicable, the related local government.",
    "(b) The Franchise Tax Board shall not provide the Wildlife Conservation Board information pursuant to subdivision (a) if providing that information would disclose tax return information of a taxpayer, unless the taxpayer has consented to that disclosure pursuant to paragraph (3) of subdivision (a) of Section 37034 of the Public Resources Code."]
  -- CA:19561@RTC19561.19933126
  | .ca19561 =>
    ["(a) Notwithstanding any other section of law, the Franchise Tax Board may charge a fee for providing persons with copies of their tax returns. The fee shall include the costs of handling requests, copying documents, and postage.",
    "(b) Fees received under this section shall be handled in accordance with Section 19605."]
  -- CA:19565@RTC19565.20135362
  | .ca19565 =>
    ["(a) (1) If an organization is exempt from taxation under Section 23701 for any taxable year, the application filed by the organization with respect to which the Franchise Tax Board made its determination that the organization was entitled to exemption under Section 23701, together with any papers submitted in support of the application, any letter or other document issued by the Franchise Tax Board, with respect to the application, and any copy of the notification issued by the Internal Revenue Service approving the organization’s tax-exempt status pursuant to the Internal Revenue Code which is submitted by the organization to the Franchise Tax Board, shall be open to public inspection. After the application of any organization has been opened to public inspection under this subdivision, the Franchise Tax Board shall, on the request of any person with respect to the organization, furnish a statement indicating the section which it has been determined describes the organization.",
    "(2) Any inspection under paragraph (1) may be made at times, and in the manner, as the Franchise Tax Board shall by regulation prescribe.",
    "(b) Upon request of the organization submitting any supporting papers described in subdivision (a), the Franchise Tax Board shall withhold from public inspection any information contained therein which it determines relates to any trade secret, patent, process, style of work, or apparatus, of the organization, if it determines that public disclosure of the information would adversely affect the organization. The Franchise Tax Board shall withhold from public inspection any information contained in supporting papers described in subdivision (a) the public disclosure of which it determines would adversely affect the national defense.",
    "(c) The Franchise Tax Board may impose a reasonable charge for supplying any information the disclosure of which is permitted under this section."]
  -- CA:19564@RTC19564.19933126
  | .ca19564 =>
    ["The Franchise Tax Board shall publish on or before December 31, 1978, and each December 31 thereafter, information on the amount of tax paid by individual taxpayers with high total incomes. Total income for this purpose is to be calculated and set forth by adding to adjusted gross income any items of tax preference excluded from, or deducted in arriving at, adjusted gross income, and by subtracting any investment expenses incurred in the production of that income to the extent of the investment income.",
    "These data are to include the number of those individuals with total income over two hundred thousand dollars ($200,000) who owe no state income tax (after credits) and the deductions, exclusions, or credits used by them to avoid tax."]
  -- CA:19503@RTC19503.200086237
  | .ca19503 =>
    ["(a) The Franchise Tax Board shall prescribe all rules and regulations necessary for the enforcement of Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), Part 11 (commencing with Section 23001), and this part and may prescribe the extent to which any ruling (including any judicial decision or any administrative determination other than by regulation) shall be applied without retroactive effect.",
    "(b) (1) Except as otherwise provided in this subdivision, no regulation relating to Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), Part 11 (commencing with Section 23001), or this part shall apply to any taxable year ending before the date on which any notice substantially describing the expected contents of any regulation is issued to the public.",
    "(2) Paragraph (1) shall not apply to either of the following:",
    "(A) Regulations issued within 24 months of the date of the enactment of the statutory provision to which the regulation relates.",
    "(B) Regulations issued within 24 months of the date that temporary or final federal regulations with respect to statutory provisions to which California conforms are filed with the Federal Register.",
    "(3) The Franchise Tax Board may provide that any regulation may take effect or apply retroactively to prevent abuse.",
    "(4) The Franchise Tax Board may provide that any regulation may apply retroactively to correct a procedural defect in the issuance of any prior regulation.",
    "(5) The limitation of paragraph (1) shall not apply to any regulation relating to the Franchise Tax Board’s policies, practices, or procedures.",
    "(6) The limitation of paragraph (1) may be superseded by a legislative grant of authority to the Franchise Tax Board to prescribe the effective date with respect to any regulation.",
    "(7) The Franchise Tax Board may provide for any taxpayer to elect to apply any regulation before the dates specified in paragraph (1).",
    "(c) The amendments made by the act adding this subdivision are operative with respect to regulations which relate to California statutory provisions enacted on or after January 1, 1998."]
  -- CA:19522@RTC19522.19933126
  | .ca19522 =>
    ["(a) (1) (A) On or before the 10th of January each year, the Franchise Tax Board shall submit to the Legislature a report on all changes to the Internal Revenue Code enacted into law in the prior year. To the extent possible, the report shall contain an estimate of the revenue effect of conforming California law to each of those changes.",
    "(B) In the event that changes to the Internal Revenue Code are enacted after September 15 of any year, the report described in subparagraph (A) shall be submitted to the Legislature within 120 days after signature by the President of the United States, rather than the 10th of January.",
    "(2) The report required by this section shall be made available to the public.",
    "(3) It is the intent of the Legislature that the policy committee of each house of the Legislature hold at least one public hearing on the report required by this section.",
    "(b) For any introduced bill which proposes changes in any of the dates in Section 17024.5, the Franchise Tax Board shall prepare a complete analysis of the bill which describes all changes to state law which will automatically occur by reference to federal law as of the changed date. The Franchise Tax Board shall immediately update and supplement that analysis upon any amendment to the bill. That analysis shall be made available to the public and shall be submitted to the Legislature for publication in the daily journal of each house of the Legislature. The digest of the Legislative Counsel shall indicate that an analysis of the bill shall be prepared by the Franchise Tax Board and printed in the daily journal of each house of the Legislature."]
  -- CA:19504@RTC19504.2011147
  | .ca19504 =>
    ["(a) The Franchise Tax Board, for the purpose of administering its duties under this part, including ascertaining the correctness of any return; making a return where none has been made; determining or collecting the liability of any person in respect of any liability imposed by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part (or the liability at law or in equity of any transferee in respect of that liability); shall have the power to require by demand, that an entity of any kind including, but not limited to, employers, persons, or financial institutions provide information or make available for examination or copying at a specified time and place, or both, any book, papers, or other data which may be relevant to that purpose. Any demand to a financial institution shall comply with the California Right to Financial Privacy Act set forth in Chapter 20 (commencing with Section 7460) of Division 7 of Title 1 of the Government Code. Information that may be required upon demand includes, but is not limited to, any of the following:",
    "(1) Addresses and telephone numbers of persons designated by the Franchise Tax Board.",
    "(2) Information contained on Federal Form W-2 (Wage and Tax Statement), Federal Form W-4 (Employee’s Withholding Allowance Certificate), or State Form DE-4 (Employee’s Withholding Allowance Certificate).",
    "(b) The Franchise Tax Board may require the attendance of the taxpayer or of any other person having knowledge in the premises and may take testimony and require material proof for its information and administer oaths to carry out this part.",
    "(c) (1) The Franchise Tax Board may issue subpoenas or subpoenas duces tecum, which subpoenas must be signed by any member of the Franchise Tax Board, and may be served on any person for any purpose.",
    "(2) For taxpayers that have been contacted by the Franchise Tax Board regarding the use of an abusive tax avoidance transaction, as defined in Section 19777, the subpoena may be signed by any member of the Franchise Tax Board, the Executive Officer of the Franchise Tax Board, or any designee.",
    "(d) Obedience to subpoenas or subpoenas duces tecum issued in accordance with this section may be enforced by application to the superior court as set forth in Article 2 (commencing with Section 11180) of Chapter 2 of Part 1 of Division 3 of Title 2 of the Government Code.",
    "(e) When examining a return, the Franchise Tax Board shall not use financial status or economic reality examination techniques to determine the existence of unreported income of any taxpayer unless the Franchise Tax Board has a reasonable indication that there is a likelihood of unreported income. This subdivision applies to any examination beginning on or after October 10, 1999.",
    "(f) The amendments made to this section by the act adding this subdivision shall apply to subpoenas issued on or after the effective date of the act adding this subdivision."]
  -- CA:19504.5@RTC19504.5.199993127
  | .ca19504x5 =>
    ["(a) (1) Except as provided in subdivision (b), no subpoena may be issued under this part and the Franchise Tax Board may not begin any action under Article 2 (commencing with Section 1180) of Chapter 2 of Part 1 of Division 3 of Title 2 of the Government Code to enforce any subpoena to produce or analyze any tax-related computer software source code.",
    "(2) Any software and related materials that are provided to the Franchise Tax Board under this part shall be subject to the safeguards under subdivision (c).",
    "(b) (1) Paragraph (1) of subdivision (a) shall not apply to any portion, item, or component of the tax-related computer software source code if all of the following apply:",
    "(A) The Franchise Tax Board is unable to otherwise reasonably ascertain the correctness of any item on a return from either of the following:",
    "(i) The taxpayer’s books, papers, records, or other data.",
    "(ii) The computer software executable code (and any modifications thereof) to which the source code relates and any associated data which, when executed, produces the output to ascertain the correctness of the item.",
    "(B) The Franchise Tax Board identifies with reasonable specificity the portion, item, or component of the source code needed to verify the correctness of the item on the return.",
    "(C) The Franchise Tax Board determines that the need for the portion, item, or component of the source code with respect to the item outweighs the risks of unauthorized disclosure of trade secrets.",
    "(2) Paragraph (1) of subdivision (a) shall not apply to any of the following:",
    "(A) Any inquiry into any offense connected with the administration or enforcement of this part, Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), or Part 11 (commencing with Section 23001).",
    "(B) Any tax-related computer software source code acquired or developed by the taxpayer or related person primarily for internal use by the taxpayer or that person rather than for commercial distribution.",
    "(C) Any communications between the owner of the tax-related computer software source code and the taxpayer or related persons.",
    "(D) Any tax-related computer software source code which is required to be provided or made available pursuant to any other provision of this part, Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), or Part 11 (commencing with Section 23001).",
    "(3) For purposes of paragraph (1), the Franchise Tax Board shall be treated as meeting the requirements of subparagraphs (A) and (B) of that paragraph if all of the following apply:",
    "(A) The Franchise Tax Board determines that it is not feasible to determine the correctness of an item without access to the computer software executable code and associated data described in clause (ii) of subparagraph (A) of paragraph (1).",
    "(B) The Franchise Tax Board makes a formal request to the taxpayer for the code and data and to the owner of the computer software source code for the executable code.",
    "(C) The code and data are not provided within 180 days of that request.",
    "(4) In any proceeding brought under Article 2 (commencing with Section 1180) of Chapter 2 of Part 1 of Division 3 of Title 2 of the Government Code to enforce a subpoena issued under the authority of this subdivision, the court shall, at the request of any party, hold a hearing to determine whether the applicable requirements of this section have been met.",
    "(c) (1) In any court proceeding to enforce a subpoena for any portion of software, the court may receive evidence and issue any order necessary to prevent the disclosure of trade secrets or other confidential information with respect to that software, including requiring that any information be placed under seal to be opened only as directed by the court.",
    "(2) Notwithstanding any other provision of this section, and in addition to any protections ordered pursuant to paragraph (1), in the case of software that comes into the possession or control of the Franchise Tax Board in the course of any examination with respect to any taxpayer, all of the following shall apply:",
    "(A) The software may be used only in connection with the examination of that taxpayer’s return, any protest or appeal by the taxpayer, any judicial proceeding and any appeals therefrom, or any inquiry into any offense connected with the administration or enforcement of this part, Part 10 (commencing with Section 17001), Part 10.7 (commencing with Section 21001), or Part 11 (commencing with Section 23001).",
    "(B) The Franchise Tax Board shall provide, in advance, to the taxpayer and the owner of the software a written list of the names of all individuals who will analyze or otherwise have access to the software.",
    "(C) (i) The software shall be maintained in a secure area or place, and in the case of computer software source code, shall not be removed from the owner’s place of business unless the owner permits, or a court orders, that removal.",
    "(ii) For purposes of clause (i), the owner shall make available any necessary equipment or materials for analysis of computer software source code required to be conducted on the owner’s premises.",
    "(D) The software may not be copied except as necessary to perform an analysis, and the Franchise Tax Board shall number all copies made and certify in writing that no other copies have been or will be made.",
    "(E) At the end of the period during which the software may be used under subparagraph (A), both of the following apply:",
    "(i) The software and all copies thereof shall be returned to the person from whom they were obtained and any copies thereof made under subparagraph (D) on the hard drive of a machine or other mass storage device shall be permanently deleted.",
    "(ii) The Franchise Tax Board shall obtain from any person who analyzes or otherwise had access to that software a written certification under penalty of perjury that all copies and related materials have been returned and that no copies were made of them.",
    "(F) The software may not be decompiled or disassembled.",
    "(G) (i) The Franchise Tax Board shall provide to the taxpayer and the owner of any interest in the software, as the case may be, a written agreement, between the Franchise Tax Board and any person who is not an officer or employee of the State of California and who will analyze or otherwise have access to that software, which provides that the person agrees not to do either of the following:",
    "(I) Disclose the software to any person other than persons to whom the information could be disclosed for tax administration purposes under Section 19542.",
    "(II) Participate for two years in the development of software which is intended for a similar purpose as the software examined.",
    "(ii) The owner of any interest in the software shall be considered a party to any agreement described in clause (i).",
    "(H) The software shall be treated as return information for purposes of Section 19542.",
    "(d) For purposes of this section:",
    "(1) “Software” includes computer software source code and computer software executable code.",
    "(2) “Computer software source code” means all of the following:",
    "(A) The code written by a programmer using a programming language which is comprehensible to appropriately trained persons and is not capable of directly being used to give instructions to a computer.",
    "(B) Related programmers’ notes, design documents, memoranda, and similar documentation.",
    "(C) Related customer communications.",
    "(3) “Computer software executable code” means both of the following:",
    "(A) Any object code, machine code, or other code readable by a computer when loaded into its memory and used directly by the computer to execute instructions.",
    "(B) Any related user manuals.",
    "(4) “Owner” includes, with respect to any software, the developer of the software.",
    "(5) A person shall be treated as related to another person if the persons are related persons under Section 267 or 707(b) of the Internal Revenue Code.",
    "(6) “Tax-related computer software source code” means the computer source code for any computer software program intended for accounting, tax return preparation or compliance, or tax planning.",
    "(e) This section and Section 19542.3 shall not apply to any software acquired or developed for internal use by the Franchise Tax Board.",
    "(f) This section shall apply to subpoenas issued, and software acquired, after the effective date of the act adding this section. In the case of any software acquired on or before the effective date of the act adding this section, the requirements of paragraph (2) of subdivision (a) shall apply after the 90th day after the effective date of the act adding this section. The preceding sentence shall not apply to the requirement under clause (ii) of subparagraph (G) of paragraph (2) of subdivision (c)."]
  -- CA:19504.7@RTC19504.7.199993128
  | .ca19504x7 =>
    ["(a) An officer or employee of the Franchise Tax Board may not contact any person other than the taxpayer with respect to the determination or collection of the tax liability of the taxpayer without providing reasonable notice in advance to the taxpayer that contacts with persons other than the taxpayer may be made. The notice shall explain that a request may be made as provided in subdivision (b). A notice shall be valid for any third-party contacts made during the 12 months following the date of the notice. For any third-party contacts made after the expiration of the 12 months, an additional preliminary notice must be provided. This subdivision shall not apply if mail to the same address is returned undeliverable with no forwarding address. The notice shall not be required if the unpaid tax for which notice would otherwise be required under this paragraph is consolidated for collection purposes with a preexisting unpaid tax for which notice has been given under this paragraph with respect to that described preexisting unpaid tax of the person.",
    "(b) The Franchise Tax Board shall provide, upon request from the taxpayer, a record of persons contacted during that 12-month period by the Franchise Tax Board with respect to the determination or collection of the tax liability of the taxpayer. The taxpayer’s request shall be made no later than 60 days after the 12-month period has expired.",
    "(c) This section shall not apply:",
    "(1) To any contact which the taxpayer has authorized.",
    "(2) If the Franchise Tax Board determines for good cause shown that the notice would jeopardize collection of any tax or the notice may involve reprisal against any person.",
    "(3) With respect to any pending criminal investigation.",
    "(d) This section shall be operative for contacts made after 180 days after the effective date of the act adding this section."]
  -- CA:19517@RTC19517.19933126
  | .ca19517 =>
    ["(a) In the case of income received or accrued during the lifetime of a decedent, or by his or her estate during the period of administration, or by a trust, the Franchise Tax Board shall mail notices proposing to assess the tax, and shall commence any proceeding in court without assessment for the collection of the tax, within 18 months after written request therefor (filed after the return is made) by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof.",
    "(b) After filing a request pursuant to subdivision (a), a fiduciary may consent in writing to waive the limitation prescribed by subdivision (a)."]
  -- CA:19518@RTC19518.19933126
  | .ca19518 =>
    ["(a) The trustee of a trust described in Section 401(a) of the Internal Revenue Code which is exempt from tax under Section 17631 to which contributions have been paid under a plan on behalf of any owner-employee (as defined in Section 401(c)(3) of the Internal Revenue Code), and each insurance company or other person which is the issuer of a contract purchased by such a trust, or purchased under a plan described in Section 403(a) of the Internal Revenue Code, contributions for which have been paid on behalf of any owner-employee, shall file the returns (in the form and at the times), keep the records, make the identification of contracts and funds (and accounts within the funds), and supply the information, as the Franchise Tax Board shall by forms or regulations prescribe.",
    "(b) Every individual on whose behalf contributions have been paid as an owner-employee (as defined in Section 401(c)(3) of the Internal Revenue Code)—",
    "(1) To a trust described in Section 401(a) of the Internal Revenue Code which is exempt from tax under Section 17631, or",
    "(2) To an insurance company or other person under a plan described in Section 403(a) of the Internal Revenue Code,",
    "shall furnish the trustee, insurance company, or other person, as the case may be, the information at the times and in the form and manner as the Franchise Tax Board shall prescribe by forms or regulations."]
  -- CA:19523@RTC19523.19933126
  | .ca19523 =>
    ["If the Secretary of the Treasury has, under the authority of Section 330(c) of Title 31 of the United States Code:",
    "(a) Assessed a penalty under Section 6701(a) of the Internal Revenue Code, and",
    "(b) Provided that appraisals by an appraiser shall not have any probative effect in any administrative proceeding before the Department of the Treasury or the Internal Revenue Service, and",
    "(c) Barred that appraiser from presenting evidence or testimony in that proceeding, then appraisals by that person shall be presumed to have no probative effect in any administrative proceeding before the State Board of Equalization or the Franchise Tax Board."]
  -- CA:19523.5@RTC19523.5.20057471
  | .ca19523x5 =>
    ["(a) If the United States Secretary of the Treasury has, under the authority of Section 330(b) of Subchapter II of Chapter 3 of Subtitle 1 of Title 31 of the United States Code, suspended or disbarred a person from practice before the United States Department of the Treasury, the Franchise Tax Board shall, after notice and opportunity for a proceeding, suspend or disbar that person from practice before the Franchise Tax Board during the period of federal suspension or disbarment, unless the action of the United State Secretary of the Treasury was clearly erroneous.",
    "(b) For purposes of this section, both of the following definitions apply:",
    "(1) “Practice” or “practices” means all matters connected with a presentation to the Franchise Tax Board or any of its officers or employees relating to a taxpayer’s rights, privileges, or liabilities under laws or regulations administered by the Franchise Tax Board.",
    "(2) “Presentations” means, but is not limited to, preparing and filing documents, corresponding and communicating with the Franchise Tax Board, and representing a client at conferences, hearings, and meetings.",
    "(c) (1) Every person who practices before the Franchise Tax Board and is suspended or disbarred from practice before the United States Department of the Treasury shall notify the Franchise Tax Board, in writing, within 45 days of the issuance of a final order disbarring or suspending the person pursuant to Section 10.80 of Subpart D of Part 10 of Subtitle A of Title 31 of the Code of Federal Regulations, revised as of July 26, 2002.",
    "(2) Any person that fails to notify the Franchise Tax Board pursuant to paragraph (1) shall be subject to a penalty of five thousand dollars ($5,000).",
    "(d) The written notice required by subdivision (c) shall concede the accuracy of the federal action, or state the reason or reasons why the federal action is clearly erroneous.",
    "(e) Any person that has been suspended or disbarred from practice before the Franchise Tax Board may seek review of that determination by bringing an action pursuant to Section 1085 of the Code of Civil Procedure.",
    "(f) The Franchise Tax Board may prescribe any regulations necessary to carry out the purposes of this section.",
    "(g) This section shall be effective for final federal orders of disbarment or suspension issued on or after the enactment date of this act."]
  -- CA:19528@RTC19528.2021615419
  | .ca19528 =>
    ["(a) Notwithstanding any other law, the Franchise Tax Board may require any board, as defined in Section 22 of the Business and Professions Code, and the State Bar, the Bureau of Real Estate, and the Insurance Commissioner (hereinafter referred to as licensing board) to provide to the Franchise Tax Board the following information with respect to every licensee:",
    "(1) Name.",
    "(2) Address or addresses of record.",
    "(3) Federal employer identification number, if the licensee is a partnership, or the licensee’s individual taxpayer identification number or social security number of all other licensees.",
    "(4) Type of license.",
    "(5) Effective date of license or renewal.",
    "(6) Expiration date of license.",
    "(7) Whether license is active or inactive, if known.",
    "(8) Whether license is new or renewal.",
    "(b) The Franchise Tax Board may do the following:",
    "(1) Send a notice to any licensee failing to provide the federal employer identification number, individual taxpayer identification number, or social security number as required by subdivision (a) of Section 30 of the Business and Professions Code and subdivision (a) of Section 1666.5 of the Insurance Code, describing the information that was missing, the penalty associated with not providing it, and that failure to provide the information within 30 days will result in the assessment of the penalty.",
    "(2) After 30 days following the issuance of the notice described in paragraph (1), assess a one-hundred-dollar ($100) penalty, due and payable upon notice and demand, for any licensee failing to provide either its federal employer identification number (if the licensee is a partnership) or the licensee’s individual taxpayer identification number or social security number (for all others) as required in Section 30 of the Business and Professions Code and Section 1666.5 of the Insurance Code.",
    "(c) Notwithstanding Division 10 (commencing with Section 7920.000) of Title 1 of the Government Code, the information furnished to the Franchise Tax Board pursuant to Section 30 of the Business and Professions Code or Section 1666.5 of the Insurance Code shall not be deemed to be a public record and shall not be open to the public for inspection."]
  -- CA:19532@RTC19532.1994146208
  | .ca19532 =>
    ["(a) The Franchise Tax Board may charge fees for its “Tax News” publication and its “California Package X.” The fees shall include preparation and production costs and other related costs, including, but not limited to, the handling of requests, printing, and postage.",
    "(b) This section shall not apply to documents distributed to public distribution sites.",
    "(c) Fees received under this section shall be handled in accordance with Section 19605."]
  -- CA:19533@RTC19533.20262328
  | .ca19533 =>
    ["(a) In the event the debtor has more than one debt being collected by the Franchise Tax Board and the amount collected by the Franchise Tax Board is insufficient to satisfy the total amount owing, the amount collected shall be applied in the following priority:",
    "(1) Payment of any taxes, additions to tax, penalties, interest, fees, or other amounts due and payable under Part 7.5 (commencing with Section 13201), Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), Part 32 (commencing with Section 61000), or this part, amounts authorized to be collected under Section 19722 of this code, or payment of advanced premium subsides in excess of the amount allowed under Title 25 (commencing with Section 100800) of the Government Code.",
    "(2) Payment of delinquencies collected under Section 10878.",
    "(3) Payment of any amounts due that are referred for collection under Article 5.5 (commencing with Section 19280) of Chapter 5.",
    "(4) Payment of any delinquencies referred for collection under Article 7 (commencing with Section 19291) of Chapter 5.",
    "(5) Payment of any taxes imposed under Part 10.8 (commencing with Section 22000).",
    "(b) Notwithstanding the payment priority established by this section, voluntary payments designated by the taxpayer as payment for a personal income tax liability or as a payment on amounts authorized to be collected under Section 19722, shall not be applied pursuant to this priority, but shall instead be applied as designated."]
  -- CA:19802@RTC19802.19933126
  | .ca19802 =>
    ["(a) In the determination of any case arising under this part, the rule of res judicata is applicable only if the liability involved is for the same year as was involved in another case previously determined.",
    "(b) Notwithstanding the holding in Pope Estate Company v. Johnson, 43 Cal. App. 2d 170, in any action filed pursuant to Section 19382 (relating to taxpayer suits for refund), in addition to the defenses or relief sought in the action, the Franchise Tax Board shall assert in defense only those unpaid liabilities of the taxpayer for the same year which are evidenced by any of the following:",
    "(1) A final proposed assessment.",
    "(2) A notice of tax due.",
    "(3) A final notice of action.",
    "In addition, any refund claim of a taxpayer for the same year resulting from a federal audit adjustment made subsequent to the filing of the action need not be asserted by the taxpayer in that action."]
  -- CA:19582@RTC19582.19933126
  | .ca19582 =>
    ["For taxable years beginning on or after January 1, 1987, the Franchise Tax Board shall make available to taxpayers tax forms that are as simple as possible for taxpayers to prepare. These forms shall be designed to provide for taxpayers to copy figures from, or attach a copy of, their federal return or portions thereof, or both, and to make any necessary adjustments.",
    "The Franchise Tax Board shall, in preparing tax forms, make every effort to ease taxpayers’ compliance burden, including, but not limited to, (a) designing forms so that, to the maximum extent possible, items already entered on the federal return may be copied to the state form, (b) reducing the number of state schedules by attaching copies of comparable federal schedules to the state return, where appropriate, and (c) choosing a weight and quality of paper, color of ink, and general form design which will facilitate the preparation of returns."]
  -- CA:19582.5@RTC19582.5.20048441
  | .ca19582x5 =>
    ["(a) Notwithstanding any other law, a taxpayer filing as either a single taxpayer or as a head of household whose total income for the taxable year is one hundred thousand dollars ($100,000) or less, and taxpayers filing a joint return or a taxpayer filing as a qualifying widow or widower whose total income is two hundred thousand dollars ($200,000) or less, shall have the option to use Form 540 2EZ, or its successor form, as prepared by the Franchise Tax Board, to reflect the provisions of this section.",
    "(b) For purposes of this section, “total income” means taxable wages, dividends, interest, and pension income.",
    "(c) The Legislative Analyst, in consultation with the Franchise Tax Board, shall conduct a study on the impact of the revised Form 540 2EZ and shall report to the Legislature, no later than January 1, 2008, on the following:",
    "(1) The number of filers using the revised Form 540 2EZ.",
    "(2) The effectiveness of the revised Form 540 2EZ in the simplification of tax preparation for the taxpayers eligible to use that form.",
    "(3) The impact the revised Form 540 2EZ has on the Franchise Tax Board’s administration of the Personal Income Tax Law (Part 10 (commencing with Section 17001))."]
  -- CA:19585@RTC19585.20202304
  | .ca19585 =>
    ["(a) The Franchise Tax Board shall revise the California resident income tax return to include a space for the taxpayer’s address of their principal residence and their county of principal residence.",
    "(b) For purposes of this section, “county of principal residence” means the county in which the taxpayer has their principal residence on the date that the taxpayer filed their California resident income tax return.",
    "(c) For the purposes of this section, “principal residence” is used in the same manner it is used in Section 121 of Title 26 of the United States Code."]
  -- CA:19586@RTC19586.2023131210
  | .ca19586 =>
    ["(a) (1) Beginning January 1, 2023, the Franchise Tax Board shall notify all potential eligible individuals of available paperless filing options offered through the Franchise Tax Board, including the CalFile program and free tax preparation services, including the Volunteer Income Tax Assistance program. Notifications shall contain information about available paperless filing options and information about the CalEITC.",
    "(2) Notifications shall be in any form and manner, including electronic communication, determined by the Franchise Tax Board to incentivize potential eligible individuals to timely file federal and state tax returns.",
    "(3) The Franchise Tax Board may coordinate the notifications with other government entities and nonprofit organizations to improve the efficacy and impact of the notifications.",
    "(b) A negative inference shall not be drawn from a taxpayer’s decision not to file a return using the CalFile program or to file a return under a different method.",
    "(c) For purposes of this section, the following definitions shall apply:",
    "(1) “CalEITC” means the California Earned Income Tax Credit allowed under Section 17052.",
    "(2) “Potential eligible individual” means a taxpayer that was an eligible individual for purposes of the CalEITC in any of the three previous taxable years based on the information available to the Franchise Tax Board.",
    "(d) On or before January 1, 2026, the Franchise Tax Board shall submit, pursuant to Section 9795 of the Government Code, a report to the Legislature that contains all of the following information organized by taxable year for taxable years beginning on or after January 1, 2023, and before January 1, 2025:",
    "(1) The cost to administer and implement the notification requirement under this section.",
    "(2) The total number of tax returns filed using paperless filing options offered through the Franchise Tax Board, including the CalFile program.",
    "(3) An analysis of the discernible efficacy and impact of the notification required under this section.",
    "(4) The number of tax returns filed using paperless filing options offered through the Franchise Tax Board that claimed the CalEITC.",
    "(5) The estimated cost savings potential eligible individuals realized by using paperless filing options offered through the Franchise Tax Board.",
    "(e) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:19590@RTC19590.200422610
  | .ca19590 =>
    ["The Legislature finds and declares all of the following:",
    "(a) In addition to standard services that the Franchise Tax Board provides to all taxpayers and the public, the board also, upon request, provides specialized taxpayer services to individuals and entities.",
    "(b) The provision of specialized taxpayer services imposes additional costs on the agency which are borne by all taxpayers.",
    "(c) The full cost of administering specialized taxpayer services should be paid by the individual or entity that requests and receives the specialized taxpayer services, rather than by all taxpayers.",
    "(d) Establishing a specialized service fee is the most efficient and convenient way to recover the full costs of administering and providing specialized taxpayer services.",
    "(e) The amount of the specialized service fee imposed on an individual or an entity pursuant to this article shall be reasonably related to the actual costs incurred by the board to provide the specialized taxpayer service.",
    "(f) The revenues derived from the fees imposed pursuant to this article are not the proceeds of taxes within the meaning Section 3 of Article XIIIA of the California Constitution."]
  -- CA:19591@RTC19591.20132395
  | .ca19591 =>
    ["(a) Specialized tax services fees shall be imposed upon the following services provided by the board:",
    "(1) Installment payment programs.",
    "(2) Expedited services for:",
    "(A) Corporation revivor requests.",
    "(B) Tax-exempt status requests.",
    "(C) Limited partnership revival confirmation letter requests.",
    "(b) (1) For periods on or after the effective date of this section and prior to January 1, 2006, the Franchise Tax Board shall publish by notice a schedule of specialized tax services fees to be imposed, which notice shall be exempt from the requirements of Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code. The amounts of these fees under this paragraph shall be calculated in the same general manner as required under paragraph (2).",
    "(2) Commencing on January 1, 2006, the amount of the specialized tax services fees shall be established by the board through regulations adopted pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and shall be established in the manner and in the amounts necessary to reimburse the board for the costs of administering the specialized services, including the board’s direct and indirect costs for providing specialized tax services.",
    "(3) For periods on or after the effective date of this section, and prior to January 1, 2011, the amount of the specialized tax service fee for limited partnership revival confirmation letter requests shall be one hundred dollars ($100). Commencing on January 1, 2011, the specialized tax service fee for limited partnership revival confirmation letter requests shall be calculated in the same general manner as required under paragraph (2)."]
  -- CA:19602.5@RTC19602.5.20237908
  | .ca19602x5 =>
    ["(a) There is in the State Treasury the Behavioral Health Services (BHS) Fund. The estimated revenue from the additional tax imposed under Section 17043 for the applicable fiscal year, as determined under subparagraph (B) of paragraph (3) of subdivision (c), shall be deposited to the BHS Fund on a monthly basis, subject to an annual adjustment as described in this section.",
    "(b) (1) Each fiscal year, the Controller shall deposit on a monthly basis in the BHS Fund an amount equal to the applicable percentage of net personal income tax receipts as defined in paragraph (4).",
    "(2) The applicable percentage referred to in paragraph (1) shall be 1.76 percent.",
    "(3) Monthly deposits to the BHS Fund pursuant to this subdivision are subject to suspension pursuant to subdivision (f).",
    "(4) For purposes of this subdivision, “net personal income tax receipts” refers to amounts received by the Franchise Tax Board and the Employment Development Department under the Personal Income Tax Law, as reported by the Franchise Tax Board to the Department of Finance pursuant to law, regulation, procedure, and practice (commonly referred to as the “102 Report”) in effect on the effective date of the act establishing this section.",
    "(c) No later than March 1, 2006, and each March 1 thereafter, the Department of Finance, in consultation with the Franchise Tax Board, shall determine the annual adjustment amount for the following fiscal year.",
    "(1) The “annual adjustment amount” for a fiscal year shall be an amount equal to the amount determined by subtracting the “revenue adjustment amount” for the applicable revenue adjustment fiscal year, as determined by the Franchise Tax Board under paragraph (3), from the “tax liability adjustment amount” for applicable tax liability adjustment tax year, as determined by the Franchise Tax Board under paragraph (2).",
    "(2) (A) (i) The “tax liability adjustment amount” for a tax year is equal to the amount determined by subtracting the estimated tax liability increase from the additional tax imposed under Section 17043 for the applicable year under subparagraph (B) from the amount of the actual tax liability increase from the additional tax imposed under Section 17043 for the applicable tax year, based on the returns filed for that tax year.",
    "(ii) For purposes of the determinations required under this paragraph, actual tax liability increase from the additional tax means the increase in tax liability resulting from the tax of 1 percent imposed under Section 17043 as reflected on the original returns filed by October 15 of the year after the close of the applicable tax year.",
    "(iii) The applicable tax year referred to in this paragraph means the 12-calendar month taxable year beginning on January 1 of the year that is two years before the beginning of the fiscal year for which an annual adjustment amount is calculated.",
    "(B) The “estimated tax liability increase from the additional tax” for each tax year shall be determined by applying an annual growth rate of 7 percent to the “estimated tax liability increase from additional tax” of the immediately preceding tax year.",
    "(3) (A) The “revenue adjustment amount” is equal to the amount determined by subtracting the “estimated revenue from the additional tax” for the applicable fiscal year, as determined under subparagraph (B), from the actual amount transferred for the applicable fiscal year.",
    "(B) (i) The “estimated revenue from the additional tax” for each applicable fiscal year shall be determined by applying an annual growth rate of 7 percent to the “estimated revenue from the additional tax” of the immediately preceding applicable fiscal year.",
    "(ii) The applicable fiscal year referred to in this paragraph means the fiscal year that is two years before the fiscal year for which an annual adjustment amount is calculated.",
    "(d) The Department of Finance shall notify the Legislature and the Controller of the results of the determinations required under subdivision (c) no later than 10 business days after the determinations are final.",
    "(e) If the annual adjustment amount for a fiscal year is a positive number, the Controller shall transfer that amount from the General Fund to the BHS Fund on July 1 of that fiscal year.",
    "(f) If the annual adjustment amount for a fiscal year is a negative number, the Controller shall suspend monthly transfers to the BHS Fund for that fiscal year, as otherwise required by paragraph (1) of subdivision (b), until the total amount of suspended deposits for that fiscal year equals the amount of the negative annual adjustment amount for that fiscal year.",
    "(g) To the extent that there are moneys remaining in the Mental Health Services Fund on the date this section becomes operative, those moneys shall be transferred to the Behavioral Health Services Fund. Amounts owed or encumbered at the time of transfer shall be used in the manner required by the MHSA. Any funds not owed or encumbered by the MHSA may be used in the same manner as any other moneys in the BHS Fund.",
    "(h) This section shall become operative on January 1, 2025, if amendments to the Mental Health Services Act are approved by the voters at the March 5, 2024, statewide primary election."]
  -- CA:19604@RTC19604.200154316
  | .ca19604 =>
    ["(a) Except for fees received for services under Section 23305e, all moneys and remittances received by the Franchise Tax Board as amounts imposed under Part 11 (commencing with Section 23001), and related penalties, additions to tax, fees, and interest imposed under this part, shall be deposited in a special fund in the State Treasury, to be designated the Corporation Tax Fund. The moneys in the fund shall, upon the order of the Controller, be drawn therefrom for the purpose of making refunds under this part or be transferred into the General Fund. All undelivered refund warrants shall be redeposited into the Corporation Tax Fund upon receipt by the Controller. Fees received for services under Section 23305e shall be treated as reimbursement of the Franchise Tax Board’s costs and shall be deposited into the General Fund.",
    "(b) Notwithstanding Section 13340 of the Government Code, all moneys in the Corporation Tax Fund are hereby continuously appropriated, without regard to fiscal year, to the Franchise Tax Board for purposes of making all payments as provided in this section."]
  -- CA:19611@RTC19611.19933126
  | .ca19611 =>
    ["(a) The Tax Relief and Refund Account is hereby created in the General Fund. Notwithstanding Section 13340 of the Government Code, all moneys in the Tax Relief and Refund Account are hereby continuously appropriated, without regard to fiscal year, to the Franchise Tax Board for purposes of making all payments as provided in this section.",
    "(b) Notwithstanding any other provision of law, all payments required to be made to taxpayers or other persons from the Personal Income Tax Fund shall be paid from the Tax Relief and Refund Account.",
    "(c) The Controller shall transfer, as needed, to the Tax Relief and Refund Account:",
    "(1) From the unexpended balance of the annual Budget Act appropriation for Item 9100-101-001, Schedule 80-Renter’s Tax Relief, an amount determined by the Franchise Tax Board to be equivalent to the total amount of renters’ assistance credits and refunds allowed under Section 17053.5.",
    "(A) If there is no unexpended balance of the appropriation, as provided for in paragraph (1), the Controller shall transfer sufficient moneys from the Personal Income Tax Fund to make the renters’ assistance credits and refunds until there is an unexpended balance.",
    "(B) Subsequent to there being no unexpended balance of the appropriation, as provided for in paragraph (1), and there being a transfer of moneys from the Personal Income Tax Fund to make the renters’ assistance credits and refunds, reimbursement shall be made from the unexpended balance of the appropriation as provided for in paragraph (1) to the Personal Income Tax Fund. However, if no such appropriation is subsequently made, reimbursement shall be made from the General Fund.",
    "(2) From the disability fund, the amount transferable to the General Fund pursuant to subdivision (a) of Section 1176.5 of the Unemployment Insurance Code.",
    "(3) From the Personal Income Tax Fund, such additional amounts as determined by the Franchise Tax Board to be necessary to make the payments required under this section."]
  -- CA:19701@RTC19701.20057472
  | .ca19701 =>
    ["Any person who does any of the following is liable for a penalty of not more than five thousand dollars ($5,000):",
    "(a) With or without intent to evade any requirement of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part or any lawful requirement of the Franchise Tax Board, repeatedly over a period of two years or more, fails to file any return or to supply any information required, or who, with or without that intent, makes, renders, signs, or verifies any false or fraudulent return or statement, or supplies any false or fraudulent information, resulting in an estimated delinquent tax liability of at least fifteen thousand dollars ($15,000).",
    "(b) Aids, abets, advises, encourages, or counsels any person to evade the tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) by not filing any return or supplying any information required under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, or, by making, rendering, signing, or verifying any false or fraudulent return or statement, or by supplying false or fraudulent information.",
    "(c) Under this part, is required to pay any estimated tax or tax, who willfully fails to pay that estimated tax or tax, at the time or times required by law or regulations.",
    "The penalty shall be recovered in the name of the people in any court of competent jurisdiction. Counsel for the Franchise Tax Board may, upon request of the district attorney or other prosecuting attorney, assist the prosecuting attorney in presenting the law or facts to recover the penalty at the trial of a criminal proceeding for violation of this section.",
    "That person is also guilty of a misdemeanor and shall upon conviction be fined not to exceed five thousand dollars ($5,000) or be imprisoned not to exceed one year, or both, at the discretion of the court, together with costs of investigation and prosecution. The preceding sentence shall not apply to any person who is mentally incompetent, or suffers from dementia, Alzheimer’s disease, or similar condition.",
    "(d) For purposes of subdivision (a), the president of a corporation, or the chief operating officer, is the person presumed to be responsible for filing any return or supplying information required from that corporation."]
  -- CA:19701.5@RTC19701.5.201650111
  | .ca19701x5 =>
    ["(a) Any person who signs his or her spouse’s name on any income tax return, or any schedules or attachments thereto, or who files electronically pursuant to Section 18621.5, without the consent of the spouse as provided in subdivision (b), is guilty of a misdemeanor and shall upon conviction be fined an amount not to exceed five thousand dollars ($5,000) or be imprisoned for a term not to exceed one year, or both, at the discretion of the court, together with costs of investigation and prosecution.",
    "(b) Notwithstanding subdivision (a), any person who signs his or her spouse’s name shall not be guilty of a misdemeanor when one spouse is physically unable by reason of disease or injury to sign a joint return, and the other spouse, with the oral consent of the one who is incapacitated, signs the incapacitated spouse’s name in the proper place on the return followed by the words “By ____, Spouse (or Husband or Wife),” and by the signature of the signing spouse in his or her own right, provided that a dated statement signed by the spouse who is signing the return is attached to and made a part of the return stating each of the following:",
    "(1) The name of the return being filed.",
    "(2) The taxable year.",
    "(3) The reason for the inability of the spouse who is incapacitated to sign the return.",
    "(4) That the spouse who is incapacitated consented to the signing of the return and that the taxpayer and his or her agent, if any, are responsible for the return as made and incur liability for the penalties provided for erroneous, false, or fraudulent returns.",
    "(c) The penalties provided by this section are cumulative and shall not be construed as restricting any other penalty provided by law based upon the same facts, including any penalty under Section 470 of the Penal Code. However, an act or omission which is made punishable in different ways by this section and different provisions of the Penal Code shall not be punished under more than one provision."]
  -- CA:19705@RTC19705.201115572
  | .ca19705 =>
    ["(a) Any person who does any of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Willfully makes and subscribes any return, statement, or other document, that contains or is verified by a written declaration that it is made under penalty of perjury, and he or she does not believe to be true and correct as to every material matter.",
    "(2) Willfully aids or assists in, or procures, counsels, or advises the preparation or presentation under, or in connection with any matter arising under, the Personal Income Tax Law or the Corporation Tax Law, of a return, affidavit, claim, or other document, that is fraudulent or is false as to any material matter, whether or not that falsity or fraud is with the knowledge or consent of the person authorized or required to present that return, affidavit, claim, or document.",
    "(3) Simulates or falsely or fraudulently executes or signs any bond, permit, entry, or other document required by the provisions of the Personal Income Tax Law or the Corporation Tax Law, or by any regulation pursuant to that law, or procures the same to be falsely or fraudulently executed or advises, aids in, or connives at that execution.",
    "(4) Removes, deposits, or conceals, or is concerned in removing, depositing, or concealing, any goods or commodities for or in respect whereof any tax is or shall be imposed, or any property upon which levy is authorized by Chapter 5 (commencing with Section 19201); or Chapter 8 (commencing with Section 688.010) of Division 1 of, and Chapter 5 (commencing with Section 706.010) of Division 2 of, Title 9 of the Code of Civil Procedure, with intent to evade or defeat the assessment or collection of any tax, additions to tax, penalty, or interest imposed by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part.",
    "(5) In connection with any settlement under Section 19442, or offer of that settlement, or in connection with any closing agreement under Section 19441 or offer to enter into that agreement, or compromise under Section 19443, or offer of that compromise, willfully does any of the following:",
    "(A) Conceals from any officer or employee of this state any property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(B) Receives, withholds, destroys, mutilates, or falsifies any book, document, or record, or makes any false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(b) In the case of a corporation, the fifty thousand dollars ($50,000) limitation specified in subdivision (a) shall be increased to two hundred thousand dollars ($200,000).",
    "(c) The fact that an individual’s name is signed to a return, statement, or other document filed, including a return, statement, or other document filed using electronic technology pursuant to Section 18621.5, shall be prima facie evidence for all purposes that the return, statement, or other document was actually signed by him or her.",
    "(d) For purposes of this section, “person” means the taxpayer, any member of the taxpayer’s family, any corporation, agent, fiduciary, or representative of, or any other individual or entity acting on behalf of, the taxpayer, or any other corporation or entity owned or controlled by the taxpayer, directly or indirectly, or which owns or controls the taxpayer, directly or indirectly.",
    "(e) The changes made to this section by the act adding this subdivision apply to offers made on or after January 1, 1999."]
  -- CA:19169@RTC19169.19933126
  | .ca19169 =>
    ["(a) In addition to the criminal penalty provided by Section 19712, any tax preparer who endorses or otherwise negotiates (directly or through an agent) any warrant made in respect of the taxes imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) which is issued to a taxpayer (other than the tax preparer) shall pay a penalty of two hundred fifty dollars ($250) with respect to each warrant. The preceding sentence shall not apply with respect to the deposit by a bank (as defined by Section 581 of the Internal Revenue Code) of the full amount of the warrant in the taxpayer’s account in that bank for the benefit of the taxpayer.",
    "(b) For purposes of subdivision (a), “tax preparer” means any person who prepares for compensation, or who employs one or more persons to prepare for compensation, any return of tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) or any claim for refund of tax imposed by Part 10 or Part 11. For purposes of the preceding sentence, the preparation of a substantial portion of a return or claim for refund shall be treated as if it were the preparation of that return or claim for refund.",
    "A person shall not be a “tax preparer” merely because the person does any of the following:",
    "(1) Furnishes typing, reproducing, or other mechanical assistance.",
    "(2) Prepares a return or claim for refund of the employer (or of an officer or employee of the employer) by whom that person is regularly and continuously employed.",
    "(3) Prepares as a fiduciary a return or claim for refund for any person.",
    "(c) This section shall not apply where the tax preparer has advanced the taxpayer an amount of money equal to or greater than the amount of the taxpayer’s refund."]
  -- CA:19712@RTC19712.19933126
  | .ca19712 =>
    ["Any tax preparer, as defined in subdivision (b) of Section 19169, who endorses or otherwise negotiates (directly or through an agent) any warrant made in respect of the taxes imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) which is issued to a taxpayer (other than the tax preparer) shall, in addition to other penalties provided by law, be guilty of a misdemeanor, and upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned not more than one year, or both, together with the costs of prosecution.",
    "This section shall not apply where the tax preparer has advanced the taxpayer an amount of money equal to or greater than the amount of the taxpayer’s tax refund."]
  -- CA:19713@RTC19713.19933126
  | .ca19713 =>
    ["(a) Any person or employer who fails to comply with subdivision (b) of Section 19009 shall, in addition to any other penalties provided by law, be guilty of a misdemeanor, and, upon conviction thereof, shall be fined no more than five thousand dollars ($5,000), or imprisoned not more than one year, or both, together with the costs of prosecution.",
    "(b) This section shall not apply:",
    "(1) To any person or employer, if that person or employer shows that there was reasonable doubt as to (A) whether the law required collection of the tax, or (B) who was required by law to collect the tax.",
    "(2) To any person or employer, if that person or employer shows that the failure to comply with the provisions of subdivision (b) of Section 19009 was due to circumstances beyond his or her control.",
    "(c) For purposes of paragraph (2), a lack of funds existing immediately after the payment of wages (whether or not created by the payment of the wages) shall not be considered to be circumstances beyond the control of a person or employer."]
  -- CA:19720@RTC19720.20041631
  | .ca19720 =>
    ["(a) Any person who does any of the following is liable for a penalty of not more than five thousand dollars ($5,000):",
    "(1) Utters, passes, or negotiates a state-issued income tax refund warrant generated as a result of the filing of a return knowing that the recipient is not entitled to the refund.",
    "(2) Procures a state-issued income tax refund, in any form, generated as a result of the filing of a return knowing that the recipient is not entitled to the refund.",
    "(3) Aids, abets, advises, encourages, or counsels any individual to utter, pass, or negotiate a state-issued income tax refund warrant, or to procure a state-issued income tax refund, in any form, generated as a result of the filing of a return, knowing that the recipient is not entitled to a refund.",
    "(b) The fact that an individual’s name is endorsed to a state-issued refund warrant shall be prima facie evidence for all purposes that the refund warrant was actually signed by him or her.",
    "(c) The penalty shall be recovered in the name of the people in any court of competent jurisdiction. Counsel for the Franchise Tax Board may, upon request of the district attorney or other prosecuting attorney, assist the prosecuting attorney in presenting the law or facts to recover the penalty at the trial of a criminal proceeding for violation of this section.",
    "(d) The person is also guilty of a misdemeanor and upon conviction shall be punishable by a fine not to exceed ten thousand dollars ($10,000) or by imprisonment not to exceed one year, or both, at the discretion of the court, together with costs of investigation and prosecution.",
    "(e) Any individual guilty under this part shall be subject to Section 502.01 of the Penal Code."]
  -- CA:19721@RTC19721.20041632
  | .ca19721 =>
    ["(a) Any person who, with intent to defraud, does any of the following is liable for a penalty of not more than ten thousand dollars ($10,000):",
    "(1) Willfully utters, passes, or negotiates a state-issued income tax refund warrant generated as a result of the filing of a return knowing that the recipient is not entitled to the refund.",
    "(2) Willfully procures a state-issued income tax refund, in any form, generated as a result of the filing of a return knowing that the recipient is not entitled to the refund.",
    "(3) Willfully aids, abets, advises, encourages, or counsels any individual to utter, pass, or negotiate a state-issued income tax refund warrant, or to procure a state-issued income tax refund, in any form, generated as a result of the filing of a return, knowing the recipient is not entitled to the refund.",
    "(b) The person is also punishable by imprisonment in a county jail not to exceed one year, or in the state prison, or by a fine not to exceed fifty thousand dollars ($50,000), or by both that fine and imprisonment, at the discretion of the court, together with the costs of investigation and prosecution.",
    "(c) The fact that an individual’s name is endorsed to a state-issued refund warrant shall be prima facie evidence for all purposes that the refund warrant was actually signed by him or her.",
    "(d) The penalty shall be recovered in the name of the people in any court of competent jurisdiction. Counsel for the Franchise Tax Board may, upon request of the district attorney or other prosecuting attorney, assist the prosecuting attorney in presenting the law or facts to recover the penalty at the trial or a criminal proceeding for violation of this section.",
    "(e) Any individual guilty under this part shall be subject to Section 502.01 of the Penal Code."]
  -- CA:19707@RTC19707.2002784585
  | .ca19707 =>
    ["The place of trial for the offenses enumerated in this chapter shall be in the county of residence or principal place of business of the defendant or defendants at the time of commission of the offense. However, if the defendant or defendants had no residence or principal place of business in this state at the time of commission of the offense, the trial shall be held in the County of Sacramento.",
    "In a criminal case charging a defendant or defendants with committing an offense enumerated in this chapter, the place of trial may be as set forth in this section, or as provided for in Section 1462.2 or Chapter 1 (commencing with Section 777) of Title 3 of Part 2 of the Penal Code."]
  -- CA:19715@RTC19715.200365612
  | .ca19715 =>
    ["(a) A civil action in the name of the State of California to enjoin any person from further engaging in specified conduct may be commenced at the request of the Franchise Tax Board. Any action under this section shall be brought in accordance with Section 19707. The court may exercise its jurisdiction over that action separate and apart from any other action brought by the State of California against that person.",
    "(b) In any action under subdivision (a), the court may enjoin the person from engaging in the specified conduct or in any other activity subject to penalty under this part, if the court finds both of the following:",
    "(1) That the person has engaged in any specified conduct.",
    "(2) That injunctive relief is appropriate to prevent recurrence of that specified conduct.",
    "(c) For purposes of this section, the term “specified conduct” means any action, or failure to take action, subject to penalty under Section 19173, 19174, 19177, or 19178."]
  -- CA:19718@RTC19718.19933126
  | .ca19718 =>
    ["Any employer or agent of an employer who provides a wage statement or similar document to any undocumented worker or former undocumented worker at that person’s request for the purpose of documenting that person’s eligibility for legalization pursuant to the federal Immigration Reform and Control Act (Public Law 99-603), shall not be liable for any penalty or criminal or civil violation under this part relative to the undocumented worker or former undocumented worker based on any facts disclosed in the wage statement or similar document so provided.",
    "Nothing in this section shall be construed to limit the liability under any provision of law of any person who engages in the procurement or production of false or fraudulent wage statements or similar documents to any person for purposes of legalization under the federal Immigration Reform and Control Act.",
    "This section does not apply to penalties assessed or criminal actions filed prior to May 1, 1987.",
    "This section does not apply where the Employment Development Department, through independent means, discovers that an employer has withheld personal income tax and disability insurance contributions from workers’ paychecks and has not remitted those moneys to the department.",
    "The immunity from liability pursuant to this section shall apply only to facts disclosed in the wage statement or similar document provided on or after the effective date of this section and only until the date of the termination of the legalization provisions for agricultural and nonagricultural workers of the federal Immigration Reform and Control Act. However, the immunity from liability pursuant to this section shall continue until the cause of action is tolled by the applicable statute of limitations."]
  -- CA:19719@RTC19719.19988562
  | .ca19719 =>
    ["(a) Any person who attempts or purports to exercise the powers, rights, and privileges of a corporation that has been suspended pursuant to Section 23301 or who transacts or attempts to transact intrastate business in this state on behalf of a foreign corporation, the rights and privileges of which have been forfeited pursuant to the section, is punishable by a fine of not less than two hundred fifty dollars ($250) and not exceeding one thousand dollars ($1,000), or by imprisonment not exceeding one year, or both fine and imprisonment.",
    "(b) This section shall not apply to any insurer, or to counsel retained by an insurer on behalf of the suspended corporation, who provides a defense for a suspended corporation in a civil action based upon a claim for personal injury, property damage, or economic losses against the suspended corporation, and, in conjunction with this defense, prosecutes subrogation, contribution, or indemnity rights against persons or entities in the name of the suspended corporation.",
    "(c) Nothing in this section shall create or limit any obligation upon an insurer to defend a suspended corporation."]
  -- CA:7072@RTC7072.20042266
  | .ca7072 =>
    ["(a) For any taxpayer who meets the requirements of Section 7073:",
    "(1) The board shall waive all penalties imposed by this part, for the tax reporting periods for which tax amnesty is allowed for the nonreporting or underreporting of tax liabilities or the nonpayment of any taxes previously determined or proposed to be determined.",
    "(2) Except as provided in subdivision (b), no criminal action shall be brought against the taxpayer, for the tax reporting periods for which tax amnesty is requested, for the nonreporting or underreporting of tax liabilities.",
    "(b) This section does not apply to violations of this part for which, as of the first day of the amnesty period specified in Section 7071, (1) the taxpayer is on notice of a criminal investigation by a complaint having been filed against him or her or by written notice having been mailed to him or her that he or she is under criminal investigation, or (2) a court proceeding has already been initiated.",
    "(c) No refund or credit shall be granted of any penalty paid prior to the time the taxpayer makes a request for tax amnesty pursuant to Section 7073."]
  -- CA:7073@RTC7073.20042266
  | .ca7073 =>
    ["(a) This article shall apply to any taxpayer who, during the amnesty period specified in Section 7071, meets all of the following:",
    "(1) Is eligible to participate in the tax amnesty program.",
    "(2) Files a completed amnesty application with the board, signed under penalty of perjury, to participate in the tax amnesty program.",
    "(3) Within 60 days after the conclusion of the tax amnesty period, does all of the following:",
    "(A) Files completed tax returns for all tax reporting periods for which he or she has not previously filed a tax return and files completed amended returns for all tax reporting periods for which he or she underreported his or her tax liability.",
    "(B) Pays in full the taxes and interest due for all periods for which amnesty is requested, or applies for an installment agreement under subdivision (b).",
    "(C) For taxpayers who have not paid in full any tax liabilities due and payable for tax reporting periods beginning before January 1, 2003, pays in full the taxes and interest due for each period for that portion of the proposed determination for each period for which amnesty is requested or applies for an installment payment agreement under subdivision (b).",
    "(4) In the case of any taxpayer that has filed for bankruptcy protection under Title 11 of the United States Code, submits an order from a Federal Bankruptcy Court allowing the taxpayer to participate in the amnesty program.",
    "(b) The board may enter into an installment payment agreement in lieu of the complete payment required under subparagraph (B) of paragraph (3) of subdivision (a), but only if final payment under the terms of that installment payment agreement is due and is paid no later than June 30, 2006. The installment payment agreement shall include interest on the outstanding amount due at the rate prescribed by law. Failure by the taxpayer to fully comply with the terms of the installment payment agreement shall render the waiver of penalties null and void, unless the board determines that the failure was due to reasonable causes, and the total amount of tax, interest, and all penalties shall be immediately due and payable.",
    "(c) If, subsequent to the amnesty period specified in Section 7071, the board issues a deficiency determination upon a return filed pursuant to subdivision (a), or upon any other nonreporting or underreporting of tax liability by any person who could have otherwise been eligible for amnesty, the board shall impose penalties at a rate that is double the rate of penalties described in law and criminal action may be brought under this part only with respect to the difference between the amount shown on that return and the correct amount of tax, or the amount of unreported or underreported tax, whichever the case may be. This action may not invalidate any waivers granted under Section 7072.",
    "(d) If the board issues a deficiency determination under conditions described in subdivision (c), the board may issue that deficiency determination within 10 years from the last day of the calendar month following the quarterly period for which the amount is proposed to be determined.",
    "(e) The application required under paragraph (2) of subdivision (a) shall be in the form and manner specified by the board, but in no case shall a mere payment of any taxes and interest due, in whole or in part, for any period otherwise eligible for amnesty under this part, be deemed to constitute an acceptable amnesty application under this part. For purposes of the preceding sentence, the application of a refund from one period to offset a tax liability for another period otherwise eligible for amnesty shall not be allowed without the filing of an amnesty application under this part."]
  -- CA:19732@RTC19732.20053984
  | .ca19732 =>
    ["(a) For any taxpayer who meets each of the requirements of Section 19733 both of the following apply:",
    "(1) The Franchise Tax Board shall waive all unpaid penalties and fees imposed by this part for each taxable year for which tax amnesty is allowed, but only to the extent of the amount of any penalty or fee that is owed as a result of previous nonreporting or underreporting of tax liabilities or prior nonpayment of any taxes previously assessed or proposed to be assessed for that taxable year.",
    "(2) Except as provided in subdivision (b), no criminal action shall be brought against the taxpayer for the taxable years for which tax amnesty is allowed for the nonreporting or underreporting of tax liabilities or the nonpayment of any taxes previously assessed or proposed to be assessed.",
    "(b) This chapter shall not apply to violations of this part, for which, as of February 1, 2005, any of the following applies:",
    "(1) The taxpayer is on notice of a criminal investigation by a complaint having been filed against the taxpayer.",
    "(2) The taxpayer is under criminal investigation.",
    "(3) A court proceeding has already been initiated.",
    "(c) This section shall not apply to any nonreported or underreported tax liability amounts attributable to tax shelter items that could have been reported under either the voluntary compliance initiative under Chapter 9.5 (commencing with Section 19751) or the Internal Revenue Service’s Offshore Voluntary Compliance Initiative described in Revenue Procedure 2003–11.",
    "(d) No refund or credit shall be granted with respect to any penalty or fee paid with respect to a taxable year prior to the time the taxpayer makes a request for tax amnesty for that taxable year pursuant to Section 19733.",
    "(e) Notwithstanding Chapter 6 (commencing with Section 19301), a taxpayer may not file a claim for refund or credit for any amounts paid in connection with the tax amnesty program under this chapter."]
  -- CA:19733@RTC19733.20053985
  | .ca19733 =>
    ["(a) This chapter shall apply to any taxpayer who satisfies all of the following requirements:",
    "(1) During the tax amnesty program period specified in Section 19731, is eligible to participate in the tax amnesty program.",
    "(2) During the tax amnesty program period specified in Section 19731, files a completed amnesty application with the Franchise Tax Board, signed under penalty of perjury, electing to participate in the tax amnesty program.",
    "(3) Within 60 days after the conclusion of the tax amnesty period, does the following:",
    "(A) (i) For any taxable year eligible for the tax amnesty program where the taxpayer has not filed any required return, files a completed original tax return for that year, or",
    "(ii) For any taxable year eligible for the tax amnesty program where the taxpayer filed a return but underreported tax liability on that return, files an amended return for that year.",
    "(B) Pays in full any taxes and interest due for each taxable year described in clauses (i) and (ii) of subparagraph (A), as applicable, for which amnesty is requested, or applies for an installment payment agreement under subdivision (b). For taxpayers who have not paid in full any taxes previously proposed to be assessed, pays in full the taxes and interest due for that portion of the proposed assessment for each taxable year for which amnesty is requested or applies for an installment payment agreement under subdivision (b).",
    "(4) For purposes of complying with the full payment provisions of paragraph (3) of subdivision (a), if the full amount due is paid within the period set forth in paragraph (3) of subdivision (c) of Section 19101 after the date the Franchise Tax Board mails a notice resulting from the filing of an amnesty application or the full amount is paid within 60 days after the conclusion of the tax amnesty period, the full amount due shall be treated as paid during the amnesty period.",
    "(5) In the case of any taxpayer that has filed for bankruptcy protection under Title 11 of the United States Code, submits an order from a Federal Bankruptcy Court allowing the taxpayer to participate in the amnesty program.",
    "(b) (1) For purposes of complying with the full payment provisions of subparagraph (B) of paragraph (3) of subdivision (a), the Franchise Tax Board may enter into an installment payment agreement, but only if final payment under the terms of that installment payment agreement is due and is paid no later than June 30, 2006.",
    "(2) Any installment payment agreement authorized by this subdivision shall include interest on the outstanding amount due at the rate prescribed in Section 19521.",
    "(3) Failure by the taxpayer to fully comply with the terms of an installment payment agreement under this subdivision shall render the waiver of penalties and fees under Section 19732 null and void, unless the Franchise Tax Board determines that the failure was due to reasonable cause and not due to willful neglect.",
    "(4) In the case of any failure described under paragraph (3), the total amount of tax, interest, fees, and all penalties shall become immediately due and payable.",
    "(c) (1) The application required under paragraph (2) of subdivision (a) shall be in the form and manner specified by the Franchise Tax Board, but in no case shall a mere payment of any taxes and interest due, in whole or in part, for any taxable year otherwise eligible for amnesty under this part, be deemed to constitute an acceptable amnesty application under this part. For purposes of the prior sentence, the application of a refund from one taxable year to offset a tax liability from another taxable year otherwise eligible for amnesty shall not, without the filing of an amnesty application, be deemed to constitute an acceptable amnesty application under this part.",
    "(2) The Legislature specifically intends that the Franchise Tax Board, in administering the amnesty application requirement under this part, make the amnesty application process as streamlined as possible to ensure participation in the amnesty program will be available to as many taxpayers as possible without otherwise compromising the Franchise Tax Board’s ability to enforce and collect the taxes imposed under Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001).",
    "(d) Upon the conclusion of the tax amnesty program period, the Franchise Tax Board may propose a deficiency upon any return filed pursuant to subparagraph (A) of paragraph (3) of subdivision (a), impose penalties and fees, or initiate criminal action under this part with respect to the difference between the amount shown on that return and the correct amount of tax. This action shall not invalidate any waivers previously granted under Section 19732.",
    "(e) All revenues derived pursuant to subdivision (c) shall be subject to Sections 19602 and 19604."]
  -- CA:19735@RTC19735.200422611
  | .ca19735 =>
    ["(a) The Franchise Tax Board may issue forms, instructions, notices, rules, or guidelines, and take any other necessary actions, needed to implement this chapter, specifically including any forms, instructions, notices, rules, or guidelines that specify the form and manner of any acceptable form of amnesty application described in Section 19733.",
    "(b) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this chapter."]
  -- CA:19736@RTC19736.200422611
  | .ca19736 =>
    ["(a) The Franchise Tax Board shall conduct a public outreach program and adequately publicize the tax amnesty program so as to maximize public awareness and to make taxpayers aware of the program. In addition, the Franchise Tax Board shall make taxpayers aware of the new and increased penalties associated with taxpayer failure to participate in the tax amnesty program.",
    "(b) The Franchise Tax Board shall make reasonable efforts to identify taxpayer liabilities and, to the extent practicable, will send written notice to taxpayers of their eligibility for the tax amnesty program. However, failure of the Franchise Tax Board to notify a taxpayer of the existence or correct amount of a tax liability eligible for amnesty shall not preclude the taxpayer from participating in the tax amnesty program, nor shall such failure be grounds for abating the penalty imposed under Section 19777.5."]
  -- CA:7074@RTC7074.20053982
  | .ca7074 =>
    ["(a) Except for taxpayers who have entered into an installment payment agreement pursuant to subdivision (b) of Section 7073, there shall be added to the tax for each period for which amnesty could have been requested:",
    "(1) For amounts that are due and payable on the last date of the amnesty period, an amount equal to 50 percent of the accrued interest payable under Section 6591 for the period beginning on the date in which the tax was due and ending on the last day of the amnesty period specified in Section 7071.",
    "(2) An amount equal to 50 percent of the interest computed under Section 6591 on any final amount, including final deficiencies and self-assessed amounts, for the period beginning on the date in which the tax was due and ending on the last day of the amnesty period specified in Section 7071.",
    "(b) The penalty imposed by this section is in addition to any other penalty imposed under this part.",
    "(c) Article 2 (commencing with Section 6481) does not apply with respect to the assessment or collection of any penalty imposed by subdivision (a)."]
  -- CA:19777.5@RTC19777.5.20053988
  | .ca19777x5 =>
    ["(a) There shall be added to the tax for each taxable year for which amnesty could have been requested:",
    "(1) For amounts that are due and payable on the last day of the amnesty period, an amount equal to 50 percent of the accrued interest payable under Section 19101 for the period beginning on the last date prescribed by law for the payment of that tax (determined without regard to extensions) and ending on the last day of the amnesty period specified in Section 19731.",
    "(2) For amounts that become due and payable after the last date of the amnesty period, an amount equal to 50 percent of the interest computed under Section 19101 on any final amount, including final deficiencies and self-assessed amounts, for the period beginning on the last date prescribed by law for the payment of the tax for the year of the deficiency (determined without regard to extensions) and ending on the last day of the amnesty period specified in Section 19731.",
    "(3) For purposes of paragraph (2), Sections 19107, 19108, 19110, and 19113 shall apply in determining the amount computed under Section 19101.",
    "(b) The penalty imposed by this section is in addition to any other penalty imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part.",
    "(c) This section does not apply to any amounts that are treated as paid during the amnesty program period under paragraph (4) of subdivision (a) of Section 19733 or paragraph (1) of subdivision (b) of Section 19733.",
    "(d) Article 3 (commencing with Section 19031), (relating to deficiency assessments) shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a).",
    "(e) (1) Notwithstanding Chapter 6 (commencing with Section 19301), a taxpayer may not file a claim for refund or credit for any amounts paid in connection with the penalty imposed in subdivision (a), except as provided in paragraph (2).",
    "(2) A taxpayer may file a claim for refund for any amounts paid to satisfy a penalty imposed under subdivision (a) on the grounds that the amount of the penalty was not properly computed by the Franchise Tax Board.",
    "(f) Notwithstanding Section 18415, the amendments made to this section by the act adding this subdivision shall apply to penalties imposed under paragraph (2) of subdivision (a) after March 31, 2005."]
  -- CA:19751@RTC19751.20111411
  | .ca19751 =>
    ["(a) The Franchise Tax Board shall develop and administer a voluntary compliance initiative for taxpayers subject to Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001), as provided in this article.",
    "(b) The voluntary compliance initiative shall be conducted during the period from January 1, 2004, to April 15, 2004, inclusive, pursuant to Section 19754. This initiative shall apply to tax liabilities attributable to the use of abusive tax avoidance transactions for taxable years beginning before January 1, 2003.",
    "(c) The Franchise Tax Board shall issue forms and instructions and may take any other actions necessary, including the use of closing agreements, to implement this article.",
    "(d) The Franchise Tax Board shall publicize the voluntary compliance initiative so as to maximize public awareness of and participation in the initiative. The Franchise Tax Board shall coordinate to the highest degree possible its publicity efforts and other actions taken in implementing this article.",
    "(e) Any correspondence mailed by the Franchise Tax Board to a taxpayer at the taxpayer’s last known address outlining the voluntary compliance initiative under this article constitutes “contact” within the meaning of Treasury Regulation Section 1.6664-2(c)(3), relating to qualified amended returns, and paragraph (3) of the former subdivision (e) of Section 19773 and Section 19777."]
  -- CA:19761@RTC19761.20111421
  | .ca19761 =>
    ["(a) The Franchise Tax Board shall develop and administer a voluntary compliance initiative for taxpayers subject to Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001), as provided in this article.",
    "(b) The voluntary compliance initiative shall be conducted during the period from August 1, 2011, to October 31, 2011, inclusive, pursuant to Section 19764. This initiative shall apply to tax liabilities attributable to the use of abusive tax avoidance transactions and to unreported income from the use of offshore financial arrangements for taxable years beginning before January 1, 2011.",
    "(c) The Franchise Tax Board shall issue forms and instructions and may take any other actions necessary, including the use of closing agreements, to implement this article.",
    "(d) The Franchise Tax Board shall publicize the voluntary compliance initiative so as to maximize public awareness of and participation in the initiative. The Franchise Tax Board shall coordinate to the highest degree possible its publicity efforts and other actions taken in implementing this article.",
    "(e) Any correspondence mailed by the Franchise Tax Board to a taxpayer at the taxpayer’s last known address outlining the voluntary compliance initiative under this article constitutes “contact” within the meaning of Treasury Regulation Section 1.6664-2(c)(3), relating to qualified amended returns, and Sections 19164.5 and 19777."]
  -- CA:19753@RTC19753.20111415
  | .ca19753 =>
    ["(a) This article does not apply to violations of this part for which, as of December 31, 2003, any of the following applies:",
    "(1) A criminal complaint was filed against the taxpayer in connection with an abusive tax avoidance transaction or transactions.",
    "(2) The taxpayer is the subject of a criminal investigation in connection with an abusive tax avoidance transaction or transactions.",
    "(b) No refund or credit shall be granted with respect to any penalty paid prior to the time the taxpayer participates in the voluntary compliance initiative authorized by this article.",
    "(c) For purposes of this article, an “abusive tax avoidance transaction” means a plan or arrangement devised for the principal purpose of avoiding tax. Abusive tax avoidance transactions include, but are not limited to, “listed transactions” as described in paragraph (4) of subdivision (a) of Section 18407."]
  -- CA:19763@RTC19763.20111421
  | .ca19763 =>
    ["(a) This article does not apply to violations of this part for which, as of July 31, 2011, any of the following applies:",
    "(1) A criminal complaint was filed against the taxpayer in connection with an abusive tax avoidance transaction, transactions, or unreported income from the use of an offshore financial arrangement or arrangements.",
    "(2) The taxpayer is the subject of a criminal investigation in connection with an abusive tax avoidance transaction, transactions, or unreported income from the use of an offshore financial arrangement or arrangements.",
    "(b) No refund or credit shall be allowed with respect to any penalty paid prior to the time the taxpayer participates in the voluntary compliance initiative authorized by this article.",
    "(c) For purposes of this article, an “abusive tax avoidance transaction” has the same meaning as in Section 19777, as amended by the act adding this section."]
  -- CA:19754@RTC19754.20111417
  | .ca19754 =>
    ["(a) The voluntary compliance initiative described in this article applies to any taxpayer who was not eligible to participate in the Internal Revenue Service’s Offshore Voluntary Compliance Initiative described in Revenue Procedure 2003–11, and during the period from January 1, 2004, to April 15, 2004, does both of the following:",
    "(1) Files an amended tax return under this part for each taxable year for which the taxpayer has previously filed a tax return using an abusive tax avoidance transaction to underreport the taxpayer’s tax liability for that taxable year. Each amended return shall report all income from all sources, without regard to the abusive tax avoidance transaction.",
    "(2) Except as provided in subdivision (b), pays in full all taxes and interest due.",
    "(b) The Franchise Tax Board may enter into an installment payment agreement in lieu of the full payment required under paragraph (2) of subdivision (a). Any installment payment agreement authorized by this subdivision shall include interest on the unpaid amount at the rate prescribed in Section 19521. Failure by the taxpayer to fully comply with the terms of the installment payment agreement shall render the waiver of penalties null and void, and the total amount of tax, interest, and all penalties shall be immediately due and payable.",
    "(c) After April 15, 2004, the Franchise Tax Board may issue a deficiency assessment upon an amended return filed pursuant to subdivision (a), impose penalties, or initiate criminal action under this part with respect to the difference between the amount shown on that return and the correct amount of tax. This action shall not invalidate any waivers granted under Section 19752.",
    "(d) In addition to any other authority to examine returns, for the purpose of improving state tax administration, the Franchise Tax Board may inquire into the facts and circumstances related to the use of abusive tax avoidance transactions to underreport the tax liabilities for which a taxpayer has participated in the voluntary compliance initiative under this article. Taxpayers shall cooperate fully with inquiries described in this subdivision. Failure by a taxpayer to fully cooperate in an inquiry described in this subdivision shall render the waiver of penalties under this article null and void and the taxpayer may be assessed any penalties that may apply."]
  -- CA:19764@RTC19764.20111421
  | .ca19764 =>
    ["(a) The voluntary compliance initiative described in this article applies to any taxpayer who, during the period from August 1, 2011, to October 31, 2011, makes an election as described in Section 19762 and does both of the following:",
    "(1) (A) Files an amended tax return under this part for each taxable year for which the taxpayer has previously filed a tax return using an abusive tax avoidance transaction or an offshore financial arrangement to underreport the taxpayer’s tax liability for that taxable year or failed to include income from the offshore financial arrangement. Each amended return shall report all income from all sources, without regard to the abusive tax avoidance transaction, including all income from offshore financial arrangements. No deduction shall be allowed for transaction costs associated with an abusive tax avoidance transaction or for transaction or other costs associated with unreported income from the use of an offshore financial arrangement.",
    "(B) For purposes of this article, an “offshore financial arrangement” means any transaction involving financial arrangements that in any manner rely on the use of offshore payment cards, including credit, debit, or charge cards, issued by banks in foreign jurisdictions or offshore financial arrangements, including arrangements with foreign banks, financial institutions, corporations, partnerships, trusts, or other entities to avoid or evade income or franchise tax.",
    "(2) Except as provided in subdivision (b), pays in full all taxes and interest due.",
    "(b) The Franchise Tax Board may enter into an installment payment agreement in lieu of the full payment required by paragraph (2) of subdivision (a), but only if final payment under the terms of that installment payment agreement is due and paid no later than June 15, 2012. Any installment payment agreement authorized by this subdivision shall include interest on the unpaid amount at the rate prescribed in Section 19521. Failure by the taxpayer to fully comply with the terms of the installment payment agreement shall render the waiver of penalties null and void, and the total amount of tax, interest, and all penalties shall be immediately due and payable.",
    "(c) After October 31, 2011, the Franchise Tax Board may issue a deficiency assessment upon an amended return filed pursuant to subdivision (a), impose penalties, or initiate criminal action under this part with respect to the difference between the amount shown on that return and the correct amount of tax. This action shall not invalidate any waivers granted under Section 19762.",
    "(d) In addition to any other authority to examine returns, for the purpose of improving state tax administration, the Franchise Tax Board may inquire into the facts and circumstances related to the use of abusive tax avoidance transactions or offshore financial arrangements to underreport the tax liabilities for which a taxpayer has participated in the voluntary compliance initiative under this article. Taxpayers shall cooperate fully with inquiries described in this subdivision. Failure by a taxpayer to fully cooperate in an inquiry described in this subdivision shall render the waiver of penalties under this article null and void and the taxpayer may be assessed any penalties that may apply."]
  -- CA:19762@RTC19762.20111421
  | .ca19762 =>
    ["(a) Any taxpayer who meets the requirements of Section 19764 may elect to participate in the voluntary compliance initiative under this article.",
    "(b) For taxpayers electing to participate in the voluntary compliance initiative under this article, all of the following shall apply:",
    "(1) (A) Except as provided in subparagraph (B), the Franchise Tax Board shall waive or abate all penalties imposed by this part, for all taxable years where the taxpayer elects to participate in the initiative, as a result of the unreported tax liabilities attributable to the use of abusive tax avoidance transactions and to unreported income from the use of offshore financial arrangements.",
    "(B) The penalties imposed under Section 19138 or 19777.5 may not be waived.",
    "(2) Except as provided in Section 19763, no criminal action shall be brought against the taxpayer for the taxable years with respect to issues for which the taxpayer voluntarily complies under this article.",
    "(3) No penalty assessed after July 31, 2011, may be waived or abated under this article if the penalty imposed is attributable to an assessment of taxes that became final prior to July 31, 2011. For purposes of this paragraph, assessment of taxes does not include taxes self-assessed on an original or amended return filed before August 1, 2011.",
    "(4) Notwithstanding Chapter 6 (commencing with Section 19301) of this part, no refund or credit shall be allowed for amounts paid in connection with abusive tax avoidance transactions or unreported income from the use of offshore financial arrangements under this article."]
  -- CA:19752@RTC19752.20111413
  | .ca19752 =>
    ["Any taxpayer who meets the requirements of Section 19754 may elect the application of either, but not both, of the following:",
    "(a) Voluntary compliance without appeal. If this option is elected, then each of the following shall apply:",
    "(1) The Franchise Tax Board shall waive or abate all penalties imposed by this part, for all taxable years where the taxpayer elects to participate in the initiative, as a result of the underreporting of tax liabilities attributable to the use of abusive tax avoidance transactions.",
    "(2) Except as provided in Section 19753, no criminal action shall be brought against the taxpayer for the taxable years with respect to issues for which the taxpayer voluntarily complies under this article.",
    "(3) No penalty may be waived or abated under this article if the penalty imposed is attributable to an assessment of taxes that became final prior to December 31, 2003.",
    "(4) Notwithstanding Chapter 6 (commencing with Section 19301) of this part, the taxpayer may not file a claim for refund for the amounts paid in connection with abusive tax avoidance transactions under this article.",
    "(b) Voluntary compliance with appeal. If this option is elected, then each of the following shall apply:",
    "(1) The Franchise Tax Board shall waive or abate all penalties, except the accuracy related penalty under Section 19164 (as in effect immediately before enactment of the act adding this section), imposed by this part, for each of the taxable years for which the taxpayer elects to participate in the initiative, that are owed as a result of the underreporting of tax liabilities attributable to the use of abusive tax avoidance transactions.",
    "(2) Except as provided in Section 19753, no criminal action may be brought against the taxpayer for each of the taxable years for which the taxpayer voluntarily complies under this section.",
    "(3) No penalty may be waived under this article if the penalty imposed is attributable to an assessment of taxes that became due and payable prior to December 31, 2003.",
    "(4) The taxpayer may file a claim for refund under Chapter 6 (commencing with Section 19301) of this part. Notwithstanding Section 19331, the taxpayer may not file an appeal to the board until after either of the following:",
    "(A) The date the Franchise Tax Board takes action on the claim for refund for the tax year to which this article applies.",
    "(B) The later of either of the following dates:",
    "(i) The date that is 180 days after the date of a final determination by the Internal Revenue Service with respect to the transaction or transactions to which this article applies.",
    "(ii) The date that is four years after the date the claim for refund was filed or one year after full payment of all tax, including penalty and interest was made, whichever date is later.",
    "(5) The taxpayer shall be subject to the accuracy related penalty under Section 19164.",
    "(A) The penalty may be assessed:",
    "(i) When the Franchise Tax Board takes action on the claim for refund.",
    "(ii) When a federal determination becomes final for the same issue, in which case the penalty shall be assessed (and may not be abated) if the penalty was assessed at the federal level.",
    "(B) In determining the amount of the underpayment of tax, Treasury Regulation Section 1.6664-2(c)(2), as promulgated under Section 6664 of the Internal Revenue Code, relating to qualified amended returns, shall not apply. The amount of the underpayment is the difference between the amount of tax shown on the original return and the correct amount of tax for the taxable year. The underpayment amount shall not be less than the amount of the claim for refund filed by the taxpayer under paragraph (4) that was denied.",
    "(C) The penalty is due and payable upon notice and demand pursuant to Section 19049. Only after the taxpayer has paid all amounts due, including the penalty, and the claim is denied in whole or in part, may the taxpayer file an appeal under Chapter 6 (commencing with Section 19301), of this part in conjunction with the appeal filed under paragraph (4).",
    "(c) A taxpayer’s election under this section shall be made for all taxable years of the taxpayer governed by this article. A separate election for each taxable year governed by this article is not allowed."]
  -- CA:19755@RTC19755.20111420
  | .ca19755 =>
    ["(a) (1) Notwithstanding Section 19057, and except as provided in paragraph (2), with respect to proposed deficiency assessments related to an abusive tax avoidance transaction, a notice of a proposed deficiency assessment may be mailed to the taxpayer within eight years after the return was filed, or within the period otherwise provided in Article 3 (commencing with Section 19031) of Chapter 4 of this part, whichever expires later.",
    "(2) For notices mailed on or after August 1, 2011, with respect to proposed deficiency assessments related to an abusive tax avoidance transaction, a notice of a proposed deficiency assessment may be mailed to the taxpayer within 12 years after the return was filed, or within the period otherwise provided in Article 3 (commencing with Section 19031) of Chapter 4 of this part, whichever expires later.",
    "(b) This section shall apply to any return filed under this part on or after January 1, 2000. Paragraph (2) of subdivision (a) shall apply to taxable years that have not been closed by a statute of limitations, res judicata, or otherwise, as of August 1, 2011."]
  -- CA:19777@RTC19777.202228148
  | .ca19777 =>
    ["(a) If a taxpayer has been contacted by the Franchise Tax Board regarding an abusive tax avoidance transaction, and has a deficiency attributable to an abusive tax avoidance transaction, there shall be added to the tax an amount equal to 100 percent of the interest payable under Section 19101 for the period beginning on the last date prescribed by law for the payment of that tax, determined without regard to extensions, and ending on the date the notice of proposed assessment is mailed.",
    "(b) For purposes of this section, “abusive tax avoidance transaction” means any of the following:",
    "(1) A tax shelter as defined in Section 6662(d)(2)(C) of the Internal Revenue Code, relating to reduction not to apply to tax shelters. For purposes of this chapter, Section 6662(d)(2)(C) of the Internal Revenue Code is modified by substituting the phrase “income or franchise tax” for “Federal income tax.”",
    "(2) A reportable transaction, as defined in Section 6707A(c)(1) of the Internal Revenue Code, relating to reportable transaction, with respect to which the requirements of Section 6664(d)(3)(A) of the Internal Revenue Code are not met.",
    "(3) A listed transaction, as defined in Section 6707A(c)(2) of the Internal Revenue Code, relating to listed transaction.",
    "(4) A gross misstatement, within the meaning of Section 6404(g)(2)(D) of the Internal Revenue Code.",
    "(5) Any transaction to which Section 19774 applies.",
    "(c) The penalty imposed by this section is in addition to any other penalty imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part.",
    "(d) (1) If a taxpayer files an amended return reporting an abusive tax avoidance transaction, described in subdivision (b), after the taxpayer is contacted by the Franchise Tax Board regarding that abusive tax avoidance transaction but before a notice of proposed assessment is issued under Section 19033, then the amount of the penalty under this section shall be 50 percent of the interest payable under Section 19101 with respect to the amount of any additional tax reflected in the amended return attributable to that abusive tax avoidance transaction.",
    "(2) If a notice of proposed assessment under Section 19033, with respect to an abusive tax avoidance transaction as described in subdivision (a), is issued after the amended return described in paragraph (1) is filed, the penalty imposed pursuant to subdivision (a) shall be applicable to the additional tax reflected in the notice of proposed assessment attributable to that abusive tax avoidance transaction in excess of the additional tax shown on the amended return.",
    "(e) The amendments made to this section by Chapter 14 of the Statutes of 2011 shall apply to notices mailed on or after the effective date of that act and to amended returns filed more than 90 days after that effective date with respect to taxable years for which the statute of limitations for mailing a notice of proposed assessment has not expired as of that date."]
  -- CA:19161@RTC19161.201686285
  | .ca19161 =>
    ["(a) An addition to tax shall not be made under Section 19132, 19136, or 19142 for failure to make timely payment of tax with respect to a period during which a case is pending under Title 11 of the United States Code in either of the following situations:",
    "(1) If that tax was incurred by the estate and the failure occurred pursuant to an order of the court finding probable insufficiency of funds of the estate to pay administrative expenses.",
    "(2) If:",
    "(A) That tax was incurred by the debtor before the earlier of the order for relief or (in the involuntary case) the appointment of a trustee, and",
    "(B) (i) The petition was filed before the due date prescribed by law (including extensions) for filing a return of that tax, or",
    "(ii) The date for making the addition to the tax occurs on or after the day on which the petition was filed.",
    "(b) Subdivision (a) does not apply to any liability for an addition to the tax which arises from the failure to pay or deposit a tax withheld or collected from others and required to be paid to the State of California."]
  -- CA:19180@RTC19180.20023746
  | .ca19180 =>
    ["(a) In any proceeding involving the issue of whether or not any person is liable for a penalty under Section 19177, 19178, or 19179, the burden of proof with respect to that issue shall be on the Franchise Tax Board.",
    "(b) Sections 19041 to 19049, inclusive, (relating to deficiency procedures) shall not apply with respect to the assessment or collection of the penalties provided by Section 19177, 19178, or 19179.",
    "(c) (1) If, within 30 days after the day on which notice and demand of any penalty under Section 19177 or 19178 is made against any person, that person pays an amount which is not less than 15 percent of the amount of that penalty and files a claim for refund of the amount so paid, no levy or proceeding in court for the collection of the remainder of that penalty shall be made, begun, or prosecuted until the final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding Section 19381, the beginning of that proceeding or levy during the time that prohibition is in force may be enjoined by a proceeding in the superior court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of that penalty in a proceeding begun as provided in paragraph (2).",
    "(2) If, within 30 days after the day on which the claim for refund of any partial payment of any penalty under Section 19177 or 19178 is denied (or, if earlier, within 30 days after the expiration of six months after the day on which a claim for refund was filed), the person fails to begin a proceeding in the superior court for the determination of the liability for that penalty, paragraph (1) shall cease to apply with respect to that penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.",
    "(3) The running of the period of limitations provided in Section 19371 on the collection by levy or by a proceeding in court in respect of any penalty described in paragraph (1) shall be suspended for the period during which the Franchise Tax Board is prohibited from collecting by levy or a proceeding in court."]
  -- CA:19187@RTC19187.20243430
  | .ca19187 =>
    ["(a) The Franchise Tax Board shall include with each notice imposing a penalty under this part information that contains the name of the penalty, the section of this part under which the penalty is imposed, and a description of the computation of the penalty. Upon the request of the taxpayer, the Franchise Tax Board shall also provide a computation of the penalty imposed.",
    "(b) (1) No penalty under this part shall be imposed unless the initial determination of the imposition of the penalty is personally approved in writing by the immediate supervisor of the individual making that determination or a higher level official as designated by the executive officer, or the officer’s delegee.",
    "(2) Paragraph (1) shall not apply to any of the following:",
    "(A) Any addition to tax under Sections 19131, 19132, 19136, or 19142.",
    "(B) Any addition to tax imposed pursuant to subdivision (b) of Section 19164.",
    "(C) Any other penalty automatically calculated through electronic means.",
    "(D) Any penalty resulting from a change or correction by the Commissioner of Internal Revenue or other officer of the United States or other competent authority required to be reported under subdivision (a) of Section 18622.",
    "(c) For purposes of this section, “penalty” includes any addition to tax or any additional amount.",
    "(d) This section shall apply to notices issued and penalties imposed after December 31, 2001.",
    "(e) The amendments made to this section by the act adding this subdivision shall apply for additions to tax imposed on or after January 1, 2024."]
  -- CA:19166@RTC19166.20101447
  | .ca19166 =>
    ["(a) A penalty shall be imposed for understatement of any taxpayer’s liability by a tax return preparer and shall be determined in accordance with Section 6694 of the Internal Revenue Code, relating to understatement of taxpayer’s liability by tax return preparer, except as otherwise provided.",
    "(b) (1) Except as provided in paragraph (2), Section 6694(a)(1) of the Internal Revenue Code is modified to substitute “$250” for “$1,000.”",
    "(2) For taxpayers that have a reportable transaction, as defined in Section 6707A(c)(1) of the Internal Revenue Code, with respect to which the requirements of Section 6664(d)(2)(A) of the Internal Revenue Code are not met, any listed transaction, as defined in Section 6707A(c)(2) of the Internal Revenue Code, or a gross misstatement within the meaning of Section 6404(g)(2)(D) of the Internal Revenue Code, paragraph (1) shall not apply.",
    "(c) Section 6694(c) of the Internal Revenue Code shall not apply and, in lieu thereof, the following shall apply:",
    "(1) If, within 30 days after the day on which notice and demand of any penalty under Section 6694(a) or 6694(b) of the Internal Revenue Code is made against any person who is an income tax return preparer, that person pays an amount which is not less than 15 percent of the amount of that penalty and files a claim for refund of the amount so paid, no levy or proceeding in court for the collection of the remainder of that penalty shall be made, begun, or prosecuted until the final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding Section 19381, the beginning of that proceeding or levy during the time that prohibition is in force may be enjoined in a proceeding in the superior court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of that penalty in a proceeding begun as provided in paragraph (2).",
    "(2) If, within 30 days after the day on which a claim for refund of any partial payment of any penalty under Section 6694(a) or 6694(b) of the Internal Revenue Code is denied (or, if earlier, within 30 days after the expiration of six months after the day on which the claim for refund has been filed), the income tax return preparer fails to begin a proceeding in the superior court for the determination of his or her liability for that penalty, paragraph (1) shall cease to apply with respect to that penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.",
    "(3) The running of the period of limitations provided in Section 19371 on the collection by levy or by a proceeding in court in respect of any penalty described in paragraph (1) shall be suspended for the period during which the Franchise Tax Board is prohibited from collecting by levy or a proceeding in court.",
    "(d) The amendments made to this section by the act adding this subdivision shall apply to returns prepared after the effective date of the act adding this subdivision."]
  -- CA:19167@RTC19167.202523170
  | .ca19167 =>
    ["(a) A penalty shall be imposed under this section for any of the following:",
    "(1) In accordance with Section 6695(a) of the Internal Revenue Code, for failure to furnish a copy of the return to the taxpayer, as required by Section 18625.",
    "(2) In accordance with Section 6695(c) of the Internal Revenue Code, for failure to furnish an identifying number, as required by Section 18624.",
    "(3) In accordance with Section 6695(d) of the Internal Revenue Code, for failure to retain a copy or list, as required by Section 18625 or for failure to retain an electronic filing declaration, as required by Section 18621.5.",
    "(4) Failure to register as a tax preparer with the California Tax Education Council, as required by Section 22253 of the Business and Professions Code, unless it is shown that the failure was due to reasonable cause and not due to willful neglect.",
    "(A) The amount of the penalty under this paragraph for the first failure to register is two thousand five hundred dollars ($2,500). This penalty shall be waived if proof of registration is provided to the Franchise Tax Board within 90 days from the date notice of the penalty is mailed to the tax preparer.",
    "(B) The amount of the penalty under this paragraph for a failure to register, other than the first failure to register, is five thousand dollars ($5,000).",
    "(C) The Franchise Tax Board shall not impose the penalties authorized by this paragraph until either one of the following has occurred:",
    "(i) Commencing January 1, 2006, and continuing each year thereafter, there is an appropriation in the Franchise Tax Board’s annual budget to fund the costs associated with the penalty authorized by this paragraph.",
    "(ii) (I) An agreement has been executed between the California Tax Education Council and the Franchise Tax Board that provides that an amount equal to all first year costs associated with the penalty authorized by this paragraph shall be received by the Franchise Tax Board. For purposes of this subclause, first year costs include, but are not limited to, costs associated with the development of processes or systems changes, if necessary, and labor.",
    "(II) An agreement has been executed between the California Tax Education Council and the Franchise Tax Board that provides that the annual costs incurred by the Franchise Tax Board associated with the penalty authorized by this paragraph shall be reimbursed by the California Tax Education Council to the Franchise Tax Board.",
    "(III) Pursuant to the agreement described in subclause (I), the Franchise Tax Board has received an amount equal to the first year costs described in that subclause.",
    "(5) In accordance with Section 6695(g) of the Internal Revenue Code, relating to failure to be diligent in determining eligibility for certain tax benefits.",
    "(b) Section 6695(h) of the Internal Revenue Code, relating to adjustment for inflation, shall not apply."]
  -- CA:19168@RTC19168.19933126
  | .ca19168 =>
    ["The following rules shall apply to any penalty imposed under Section 19166 or 19167:",
    "(a) The penalties shall be in addition to any other penalties provided by law.",
    "(b) Article 3 (commencing with Section 19031) of this chapter (relating to deficiency assessments) shall not be applicable."]
  -- CA:19170@RTC19170.20042673
  | .ca19170 =>
    ["(a) An income tax preparer that is subject to Section 18621.9 is liable for a penalty in the amount of fifty dollars ($50) for each acceptable individual income tax return prepared by that income tax preparer that is not electronically filed, unless it is shown that the failure to electronically file that acceptable individual income tax return is due to reasonable cause and not due to willful neglect.",
    "(b) For purposes of this section, reasonable cause includes, but is not limited to, a taxpayer’s election not to electronically file an acceptable individual income tax return in compliance with Section 18621.9.",
    "(c) This section shall apply to acceptable individual income tax returns required to be filed on or after January 1, 2005."]
  -- CA:19171@RTC19171.20144786
  | .ca19171 =>
    ["(a) A business entity required to electronically file a return pursuant to Section 18621.10 that files a return in a manner that fails to comply with Section 18621.10, shall be subject to a penalty in the amount of one hundred dollars ($100) for an initial failure and a penalty in the amount of five hundred dollars ($500) for each subsequent failure unless the failure is due to reasonable cause, and not willful neglect.",
    "(b) If a group return is filed on behalf of eligible electing taxpayer members of a combined reporting group, the penalties described in subdivision (a) shall apply to the combined reporting group and not to a taxpayer member of the combined reporting group.",
    "(c) This section shall apply to returns filed for taxable years beginning on or after January 1, 2017."]
  -- CA:19175@RTC19175.20071562
  | .ca19175 =>
    ["(a) In addition to the penalty imposed by Section 19183 (relating to failure to file information returns), if any person or entity fails to report amounts paid as remuneration for personal services as required under Section 13050 of the Unemployment Insurance Code or Section 18631 on the date prescribed therefor (determined with regard to any extension of time for filing), that person or entity may be liable for a penalty determined under subdivision (b).",
    "(b) For purposes of subdivision (a), the amount determined under this subdivision is the maximum rate under Section 17041 multiplied by the unreported amounts paid as remuneration for personal services.",
    "(c) The penalty imposed by subdivision (a) shall be assessed against that person or entity required to file a return under Section 13050 of the Unemployment Insurance Code or Section 18631.",
    "(d) Article 3 (commencing with Section 19031) of this chapter (relating to deficiency assessments) shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a).",
    "(e) The penalty imposed under subdivision (a) shall be in lieu of the penalty imposed under Section 13052.5 of the Unemployment Insurance Code (relating to unreported compensation). In the event that a penalty is imposed under this section and Section 13052.5 of the Unemployment Insurance Code, only the penalty imposed under Section 13052.5 of the Unemployment Insurance Code shall apply."]
  -- CA:19176@RTC19176.19933126
  | .ca19176 =>
    ["(a) In addition to any criminal penalty provided by law if:",
    "(1) Any individual makes a statement under Section 13040, 13041, or 13042 of the Unemployment Insurance Code which results in a decrease in the amounts deducted and withheld under Division 6 (commencing with Section 13000) of the Unemployment Insurance Code; and",
    "(2) As of the time the statement was made, there was no reasonable basis for the statement, the individual shall pay a penalty of five hundred dollars ($500) for the statement. Any penalty so imposed shall be paid upon notice and demand from the Franchise Tax Board and shall be collected as a tax.",
    "(b) The Franchise Tax Board may waive (in whole or in part) the penalty imposed under subdivision (a) if the taxes imposed under Part 10 (commencing with Section 17001) with respect to the individual for the taxable year are equal to or less than the sum of both of the following:",
    "(1) The credits against those taxes allowed by Chapter 2 (commencing with Section 17041) of Part 10 and Section 19002.",
    "(2) The payments of estimated tax which are considered payments on account of those taxes.",
    "(c) This section supersedes Section 13101 of the Unemployment Insurance Code and shall apply to acts and failures to act after December 31, 1981."]
  -- CA:19183@RTC19183.202523171
  | .ca19183 =>
    ["(a) (1) A penalty shall be imposed for failure to file correct information returns, as required by this part, and that penalty shall be determined in accordance with Section 6721 of the Internal Revenue Code, relating to failure to file correct information returns.",
    "(2) Section 6721(e) of the Internal Revenue Code, relating to penalty in case of intentional disregard, is modified to the extent that the reference to Section 6041A(b) of the Internal Revenue Code, relating to direct sales of five thousand dollars ($5,000) or more, does not apply.",
    "(b) (1) A penalty shall be imposed for failure to furnish correct payee statements as required by this part, and that penalty shall be determined in accordance with Section 6722 of the Internal Revenue Code, relating to failure to furnish correct payee statements.",
    "(2) Section 6722(c) of the Internal Revenue Code, relating to exception for de minimis failures, is modified to the extent that the references to Sections 6041A(b) and 6041A(e) of the Internal Revenue Code, relating to direct sales of five thousand dollars ($5,000) or more, and statements to be furnished to persons with respect to whom information is required to be furnished, does not apply.",
    "(c) A penalty shall be imposed for failure to comply with other information reporting requirements under this part, and that penalty shall be determined in accordance with Section 6723 of the Internal Revenue Code, relating to failure to comply with other information reporting requirements.",
    "(d) (1) The provisions of Section 6724 of the Internal Revenue Code, relating to waiver; definitions, and special rules, apply, except as otherwise provided.",
    "(2) Section 6724(d)(1) of the Internal Revenue Code, relating to information return, is modified as follows:",
    "(A) The following references are substituted:",
    "(i) Subdivision (a) of Section 18640, in lieu of Section 6044(a)(1) of the Internal Revenue Code.",
    "(ii) Subdivision (a) of Section 18644, in lieu of Section 6050A(a) of the Internal Revenue Code, relating to reports.",
    "(B) References to Sections 4101(d), 6041(b), 6041A(b), 6045(d), 6051(d), and 6053(c)(1) of the Internal Revenue Code do not apply.",
    "(C) The term “information return” also includes both of the following:",
    "(i) The return required by paragraph (1) of subdivision (g) of Section 18662.",
    "(ii) The return required by subdivision (a) of Section 18631.7.",
    "(3) Section 6724(d)(2) of the Internal Revenue Code, relating to payee statement, is modified as follows:",
    "(A) The following references are substituted:",
    "(i) Subdivision (b) of Section 18640, in lieu of Section 6044(e) of the Internal Revenue Code, relating to statements to be furnished to persons with respect to whom information is required.",
    "(ii) Subdivision (b) of Section 18644, in lieu of Section 6050A(b) of the Internal Revenue Code, relating to written statement.",
    "(B) References to Sections 6031(b), 6037(b), 6041A(e), 6045(d), 6051(d), 6053(b), and 6053(c) of the Internal Revenue Code shall not apply.",
    "(C) The term “payee statement” shall also include the statement required by paragraph (2) of subdivision (g) of Section 18662.",
    "(e) In the case of each failure to provide a written explanation as required by Section 402(f) of the Internal Revenue Code, relating to written explanation to recipients of distributions eligible for rollover treatment, at the time prescribed therefor, unless it is shown that the failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Franchise Tax Board and in the same manner as tax, by the person failing to provide that written explanation, an amount equal to ten dollars ($10) for each failure, but the total amount imposed on that person for all those failures during any calendar year shall not exceed five thousand dollars ($5,000).",
    "(f) Any penalty imposed by this part shall be paid on notice and demand by the Franchise Tax Board and in the same manner as tax.",
    "(g) The amendments made to this section by Chapter 359 of the Statutes of 2015 apply to information returns required to be filed on or after January 1, 2016.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to information returns required to be filed on or after January 1, 2026."]
  -- CA:19184@RTC19184.200569148
  | .ca19184 =>
    ["(a) A penalty of fifty dollars ($50) shall be imposed for each failure, unless it is shown that the failure is due to reasonable cause, by any person required to file who fails to file a report at the time and in the manner required by any of the following provisions:",
    "(1) Subdivision (c) of Section 17507, relating to individual retirement accounts.",
    "(2) Section 220(h) of the Internal Revenue Code, relating to medical savings accounts for taxable years beginning on or after January 1, 1997.",
    "(3) Subdivision (b) of Section 17140.3 or subdivision (b) of Section 23711 relating to qualified tuition programs.",
    "(4) Subdivision (e) of Section 23712, relating to Coverdell education savings accounts.",
    "(b) (1) Any individual who:",
    "(A) Is required to furnish information under Section 17508 as to the amount designated nondeductible contributions made for any taxable year, and",
    "(B) Overstates the amount of those contributions made for that taxable year, shall pay a penalty of one hundred dollars ($100) for each overstatement unless it is shown that the overstatement is due to reasonable cause.",
    "(2) Any individual who fails to file a form required to be filed by the Franchise Tax Board under Section 17508 shall pay a penalty of fifty dollars ($50) for each failure unless it is shown that the failure is due to reasonable cause.",
    "(c) Article 3 (commencing with Section 19031) of this chapter (relating to deficiency assessments) shall not apply in respect of the assessment or collection of any penalty imposed under this section."]
  -- CA:19185@RTC19185.20101451
  | .ca19185 =>
    ["(a) Section 6695A of the Internal Revenue Code, relating to substantial and gross valuation misstatements attributable to incorrect appraisals, shall apply, except as otherwise provided.",
    "(b) This section shall apply to appraisals with respect to returns or submissions filed on or after January 1, 2011."]
  -- CA:19186@RTC19186.20101452
  | .ca19186 =>
    ["(a) Section 6720B of the Internal Revenue Code, relating to the fraudulent identification of exempt use property, shall apply, except as otherwise provided.",
    "(b) This section shall apply to identifications made after January 1, 2011."]
  -- CA:19191@RTC19191.20172881
  | .ca19191 =>
    ["(a) The Franchise Tax Board may enter into a voluntary disclosure agreement with any qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner, as defined in Section 19192, that is binding on both the Franchise Tax Board and the qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner.",
    "(b) The Franchise Tax Board shall do all of the following:",
    "(1) Provide guidelines and establish procedures for qualified entities and their qualified shareholders, qualified members, qualified beneficiaries, or qualified partners to apply for voluntary disclosure agreements.",
    "(2) Accept applications on an anonymous basis from qualified entities and their qualified shareholders, qualified members, qualified beneficiaries, or qualified partners for voluntary disclosure agreements.",
    "(3) Implement procedures for accepting applications for voluntary disclosure agreements through the National Nexus Program administered by the Multistate Tax Commission.",
    "(4) For purposes of considering offers from qualified entities and their qualified shareholders, qualified members, qualified beneficiaries, or qualified partners to enter into voluntary disclosure agreements, take into account the following criteria:",
    "(A) The nature and magnitude of the qualified entity’s previous presence and activity in this state and the facts and circumstances by which the nexus of the qualified entity or qualified shareholder, qualified member, qualified beneficiary, or qualified partner was established.",
    "(B) The extent to which the weight of the factual circumstances demonstrates that a prudent business person exercising reasonable care would conclude that the previous activities and presence in this state were or were not immune from taxation by this state by reason of Public Law 86-272 or otherwise.",
    "(C) Reasonable reliance on the advice of a person in a fiduciary position or other competent advice that the qualified entity or qualified shareholder, qualified member, qualified beneficiary, or qualified partner activities were immune from taxation by this state.",
    "(D) Lack of evidence of willful disregard or neglect of the tax laws of this state on the part of the qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner.",
    "(E) Demonstrations of good faith on the part of the qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner.",
    "(F) Benefits that will accrue to the state by entering into a voluntary disclosure agreement.",
    "(5) Act on any application of a voluntary disclosure agreement within 120 days of receipt.",
    "(6) Enter into voluntary disclosure agreements with qualified entities, qualified shareholders, qualified members, qualified beneficiaries, or qualified partners, as authorized in subdivision (a) and based on the criteria set forth in paragraph (4).",
    "(c) Before any voluntary disclosure agreement becomes binding, the Franchise Tax Board, itself, shall approve the agreement in the following manner:",
    "(1) The Executive Officer and Chief Counsel of the Franchise Tax Board shall recommend and submit the voluntary disclosure agreement to the Franchise Tax Board for approval.",
    "(2) Each voluntary disclosure agreement recommendation shall be submitted in a manner as to maintain the anonymity of the taxpayer applying for the voluntary disclosure agreement.",
    "(3) A recommendation for approval of a voluntary disclosure agreement shall be approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of that recommendation to the board.",
    "(4) A recommendation of a voluntary disclosure agreement that is not either approved or disapproved by the board within 45 days of the submission of that recommendation shall be deemed approved.",
    "(5) Disapproval of a recommendation of a voluntary disclosure agreement shall be made only by a majority vote of the Franchise Tax Board.",
    "(6) The members of the Franchise Tax Board shall not participate in any voluntary disclosure agreement except as provided in this subdivision.",
    "(d) The voluntary disclosure agreement entered into by the Franchise Tax Board and the qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner as provided for in subdivision (a) shall to the extent applicable specify that:",
    "(1) The Franchise Tax Board shall with respect to a qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner, except as provided in paragraph (4), (6), (9), or (11) of subdivision (a) of Section 19192:",
    "(A) (i) Waive its authority under this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001) to assess or propose to assess taxes, additions to tax, fees, or penalties with respect to each taxable year ending prior to six years from the signing date of the voluntary disclosure agreement.",
    "(ii) The waiver of authority to assess or propose to assess taxes, additions to tax, fees, or penalties under clause (i) with respect to the income of a trust for a taxable year ending prior to six years from the signing date of the voluntary disclosure agreement shall not prevent the taxation of income of a beneficiary of a trust pursuant to Section 17745.",
    "(B) With respect to each of the six taxable years ending immediately preceding the signing date of the voluntary disclosure agreement, based on its discretion, agree to waive any or all of the following:",
    "(i) A penalty related to a failure to make and file a return, as provided in Section 19131.",
    "(ii) A penalty related to a failure to pay any amount due by the date prescribed for payment, as provided in Section 19132.",
    "(iii) An addition to tax related to an underpayment of estimated tax, as provided in Section 19136.",
    "(iv) A penalty related to Section 6810 or subdivision (a) of Section 8810 of the Corporations Code, as provided in Section 19141 of this code.",
    "(v) A penalty related to a failure to furnish information or maintain records, as provided in Section 19141.5.",
    "(vi) An addition to tax related to an underpayment of tax imposed under Part 11 (commencing with Section 23001), as provided in Section 19142.",
    "(vii) A penalty related to a partnership required to file a return under Section 18633 or 18633.5, as provided in Section 19172.",
    "(viii) A penalty related to an “S” corporation required to file a return under Section 18601, as provided in Section 19172.5.",
    "(ix) A penalty related to a failure to file information returns, as provided in Section 19183.",
    "(x) A penalty related to relief from contract voidability, as provided in Section 23305.1.",
    "(2) The qualified entity, qualified shareholder, qualified member, qualified beneficiary, or qualified partner shall:",
    "(A) With respect to each of the six taxable years ending immediately preceding the signing date of the written agreement:",
    "(i) Voluntarily and fully disclose on the qualified entity’s application all material facts pertinent to the qualified entity’s, shareholder’s, member’s, beneficiary’s, or partner’s liability for any taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(ii) Except as provided in paragraph (3), within 30 days from the signing date of the voluntary disclosure agreement:",
    "(I) File all returns required under this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001).",
    "(II) Pay in full any tax, interest, fee, and penalties, other than those penalties specifically waived by the Franchise Tax Board under the terms of the voluntary disclosure agreement, imposed under this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001) in a manner as may be prescribed by the Franchise Tax Board. Paragraph (1) of subdivision (f) of Section 23153 shall not apply to qualified entities admitted into the voluntary disclosure program.",
    "(B) Agree to comply with all franchise and income tax laws of this state in subsequent taxable years by filing all returns required and paying all amounts due under this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001).",
    "(3) The Franchise Tax Board may extend the time for filing returns and paying amounts due to 120 days from the signing date of the voluntary disclosure agreement or to the latest extended due date of the return for a taxable year for which relief is granted, whichever is later.",
    "(e) An addition to tax under Section 19136 or 19142 shall not be made for any underpayment of estimated tax attributable to the underpayment of an installment of estimated tax due before the signing date of the voluntary disclosure agreement.",
    "(f) The amendments to this section made by Chapter 954 of the Statutes of 1996 shall apply to taxable years beginning on or after January 1, 1997.",
    "(g) The amendments to this section made by Chapter 543 of the Statutes of 2001 shall apply to voluntary disclosure agreements entered into on or after January 1, 2002.",
    "(h) The amendments to this section made by Chapter 354 of the Statutes of 2004 shall apply to voluntary disclosure agreements entered into on or after January 1, 2005.",
    "(i) The amendments to this section made by Chapter 296 of the Statutes of 2011 shall apply to voluntary disclosure agreements entered into on or after January 1, 2011.",
    "(j) The amendments to this section made by the act adding this subdivision shall apply to voluntary disclosure agreements entered into on or after January 1, 2018."]
  -- CA:19192@RTC19192.20172882
  | .ca19192 =>
    ["For purposes of this article, the following terms have the following meanings:",
    "(a) (1) “Qualified entity” means an entity that is all of the following:",
    "(A) A corporation, as defined in Section 23038, a limited liability company, as defined in subdivision (d) of Section 17941, a qualified trust, as defined in paragraph (7), or a qualified partnership, as defined in paragraph (12).",
    "(B) An entity, including any predecessors to the entity, that previously has never filed a return with the Franchise Tax Board pursuant to this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23011).",
    "(C) An entity, including any predecessors to the entity, that previously has not been the subject of an inquiry by the Franchise Tax Board with respect to liability for any of the taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(D) An entity that voluntarily comes forward prior to any unilateral contact from the Franchise Tax Board, makes application for a voluntary disclosure agreement in a form and manner prescribed by the Franchise Tax Board, and makes a full and accurate statement of its activities in this state for the six immediately preceding taxable years.",
    "(2) (A) Notwithstanding paragraph (1), a qualified entity does not include any of the following:",
    "(i) An entity that is organized and existing under the laws of this state.",
    "(ii) An entity that is qualified or registered with the office of the Secretary of State.",
    "(iii) An entity that maintains and staffs a permanent facility in this state.",
    "(B) For purposes of this paragraph, the storing of materials, goods, or products in a public warehouse pursuant to a public warehouse contract does not constitute maintaining a permanent facility in this state.",
    "(3) “Qualified shareholder” means an individual that is all of the following:",
    "(A) A nonresident on the signing date of the voluntary disclosure agreement.",
    "(B) A shareholder of an “S” corporation (defined in Section 23800) that has applied for a voluntary disclosure agreement under this article under which all material facts pertinent to the shareholder’s liability would be disclosed on that “S” corporation’s voluntary disclosure agreement as required under clause (i) of subparagraph (A) of paragraph (2) of subdivision (d) of Section 19191.",
    "(4) Notwithstanding paragraph (3), subparagraph (B) of paragraph (1) of subdivision (d) of Section 19191 shall not apply to any of the six taxable years immediately preceding the signing date that the qualified shareholder was a California resident required to file a California tax return, nor to any penalties or additions to tax attributable to income other than the California source income from the “S” corporation that filed an application under this article.",
    "(5) “Qualified member” means an individual, corporation, or limited liability company that is all of the following:",
    "(A) (i) In the case of an individual, is a nonresident on the signing date of the voluntary disclosure agreement.",
    "(ii) In the case of a corporation or limited liability company, is not either of the following:",
    "(I) Organized under the laws of this state.",
    "(II) Qualified or registered with the office of the Secretary of State.",
    "(B) A member of a limited liability company that has applied for a voluntary disclosure agreement under this article under which all material facts pertinent to the member’s liability would be disclosed on that limited liability company’s voluntary disclosure agreement as required under clause (i) of subparagraph (A) of paragraph (2) of subdivision (d) of Section 19191.",
    "(6) Notwithstanding paragraph (5), in the case of a qualified member who is an individual, subparagraph (B) of paragraph (1) of subdivision (d) of Section 19191 shall not apply to any of the six taxable years immediately preceding the signing date that the qualified member was a California resident required to file a California tax return, nor to any penalties or additions to tax attributable to income other than the California source income from the limited liability company that filed an application under this article.",
    "(7) “Qualified trust” means a trust, the administration of which has never been performed in California. For purposes of this paragraph, administrative activities performed in California would be deemed to be performed outside of California if those activities were inconsequential to the overall administration of the trust.",
    "(8) “Qualified beneficiary” means an individual who is all of the following:",
    "(A) A nonresident on the signing date of the voluntary disclosure agreement and a nonresident during each of the six taxable years ending immediately preceding the signing date of the voluntary disclosure agreement.",
    "(B) A beneficiary with a contingent or noncontingent interest in the qualified trust. A beneficiary’s trust interest for a taxable year is not contingent if the trust has made any distribution to that beneficiary.",
    "(C) A beneficiary of a qualified trust that has applied for a voluntary disclosure agreement under this article under which all material facts pertinent to the beneficiary’s liability would be disclosed on that trust’s voluntary disclosure agreement as required under clause (i) of subparagraph (A) of paragraph (2) of subdivision (d) of Section 19191.",
    "(9) Notwithstanding paragraph (8), subparagraph (B) of paragraph (1) of subdivision (d) of Section 19191 shall not apply to any penalties or additions to tax attributable to income other than income from the trust that filed an application under this article.",
    "(10) “Qualified partner” means an individual that is both of the following:",
    "(A) A nonresident of this state as of the signing date of the voluntary disclosure agreement.",
    "(B) A partner of a qualified partnership that has applied for a voluntary disclosure agreement under this article under which all material facts pertinent to the partner’s liability would be disclosed on the partnership’s voluntary disclosure agreement as required under clause (i) of subparagraph (A) of paragraph (2) of subdivision (d) of Section 19191.",
    "(11) Notwithstanding paragraph (10), in the case of a qualified partner, subparagraph (B) of paragraph (1) of subdivision (d) of Section 19191 shall not apply to any of the six taxable years immediately preceding the signing date that the qualified partner was a California resident required to file a California tax return, nor to any penalties or additions to tax attributable to income other than the California source income from the partnership that filed an application under this article.",
    "(12) “Qualified partnership” means a partnership, as defined in Section 17008, a limited partnership, as defined in subdivision (d) of Section 17935, or a limited liability partnership, within the meaning of Section 17948.",
    "(b) “Signing date” of the voluntary disclosure agreement means the date on which a person duly authorized by the Franchise Tax Board signs the agreement.",
    "(c) The amendments to this section made by Chapter 954 of the Statutes of 1996 shall apply to taxable years beginning on or after January 1, 1997.",
    "(d) The amendments to this section made by Chapter 543 of the Statutes of 2001 shall apply to voluntary disclosure agreements entered into on or after January 1, 2002.",
    "(e) The amendments to this section made by the act adding this subdivision shall apply to voluntary disclosure agreements entered into on or after January 1, 2005.",
    "(f) The amendments to this section made by the act adding this subdivision shall apply to voluntary disclosure agreements entered into on or after January 1, 2018."]
  -- CA:19194@RTC19194.2011296280
  | .ca19194 =>
    ["(a) Notwithstanding any other provision of this article, a voluntary disclosure agreement shall be null and void in the event that the Franchise Tax Board finds that with respect to the agreement any of the following circumstances exist:",
    "(1) The qualified entity has misrepresented any material fact in applying for the voluntary disclosure agreement or in entering into the agreement.",
    "(2) The qualified entity fails to file any returns for any taxable year covered by the voluntary disclosure period agreed upon on or before the due date prescribed under the terms of the agreement in accordance with paragraph (2) of subdivision (d) of Section 19191.",
    "(3) (A) The qualified entity fails to pay in full any tax, fee, penalty, or interest due within the time prescribed under the terms of the voluntary disclosure agreement in accordance with paragraph (2) of subdivision (d) of Section 19191 or to pay any installments thereof due within the time prescribed under the terms of an installment payment arrangement in accordance with subparagraph (B).",
    "(B) The Franchise Tax Board may enter into an installment payment arrangement, which shall include provisions for interest, in lieu of the full payment required under paragraph (2) of subdivision (d) of Section 19191. Failure by the qualified entity to comply with the terms of the installment payment arrangement shall also render the voluntary disclosure agreement null and void.",
    "(C) Notwithstanding subparagraphs (A) and (B), an applicant applying for an installment payment arrangement shall have the same time periods as identified in paragraphs (1) and (2) of subdivision (d) of Section 19008 to pay in full any tax, fee, penalty, or interest due.",
    "(4) The tax shown by the qualified entity on its tax return filed for any taxable year covered by the voluntary disclosure agreement, including any amount shown on a qualified amended return, as defined in Section 1.6664-2(c)(3) of Title 26 of the Code of Federal Regulations, understates by 10 percent or more the tax imposed under either Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) and the qualified entity cannot demonstrate to the satisfaction of the Franchise Tax Board that a good faith effort was made to accurately compute the tax.",
    "(5) The qualified entity fails to begin to prospectively comply with all franchise and income tax laws of this state as agreed upon under the terms of the voluntary disclosure agreement in accordance with paragraph (2) of subdivision (d) of Section 19191.",
    "(b) In the event that the Franchise Tax Board finds that the qualified entity has failed to comply under any of the circumstances which render the voluntary disclosure agreement null and void as set forth in subdivision (a), the limitation on assessment for any taxable years and the waiver of any penalties as provided for in paragraph (1) of subdivision (d) and subdivision (h) of Section 19191 shall not be binding on the Franchise Tax Board.",
    "(c) The amendments to this section made by the act adding this subdivision shall apply to voluntary disclosure agreements entered into on or after January 1, 2011."]
  -- CA:19141.2@RTC19141.2.200086221
  | .ca19141x2 =>
    ["(a) Section 6038 of the Internal Revenue Code, relating to information with respect to certain foreign corporations, shall apply, except as otherwise provided.",
    "(b) Section 6038(a) is modified as follows:",
    "(1) The information required to be filed with the Franchise Tax Board under this section shall be a copy of the information required to be filed with the Internal Revenue Service.",
    "(2) The term “United States person,” as defined in Section 7701(a)(30) of the Internal Revenue Code, shall be limited to a domestic corporation, as defined in Section 7701(a) of the Internal Revenue Code, or a bank, as defined in Section 23039, that is subject to the tax imposed under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501), of Part 11.",
    "(c) (1) Unless it is shown that the failure is due to reasonable cause and not due to willful neglect, a penalty shall be imposed under this part for failure to furnish information and that penalty shall be determined in accordance with Section 6038 of the Internal Revenue Code, except as otherwise provided.",
    "(A) Section 6038(b) of the Internal Revenue Code shall be modified by substituting “$1,000” for “$10,000” in each place it appears.",
    "(B) Section 6038(b)(2) of the Internal Revenue Code shall be modified by substituting “$24,000” for “$50,000.”",
    "(2) No penalty shall be imposed under paragraph (1) if the copy of the information required to be filed with the Internal Revenue Service was not attached to the taxpayer’s return as originally filed but the taxpayer does both of the following:",
    "(A) Furnishes the copy of the information required to be filed with the Internal Revenue Service either upon its own initiative or within 90 days of notification by the Franchise Tax Board of the requirements of this section.",
    "(B) Agrees to attach a copy of the information required to be filed with the Internal Revenue Service to the taxpayer’s original return filed for subsequent taxable years.",
    "(3) All or any portion of the penalty imposed under paragraph (1) may be waived by the Franchise Tax Board when the taxpayer has entered into a voluntary disclosure agreement under Article 8 (commencing with Section 19191) of Chapter 4.",
    "(4) The penalty imposed under this subdivision shall not apply to returns required to be filed for taxable years beginning before January 1, 1998.",
    "(d) This section shall apply to returns required to be filed for taxable years beginning on or after January 1, 1997."]
  -- CA:19141.5@RTC19141.5.202523168
  | .ca19141x5 =>
    ["(a) (1) Section 6038A of the Internal Revenue Code, relating to information with respect to certain foreign-owned corporations, shall apply.",
    "(2) A penalty shall be imposed under this part for failure to furnish information or maintain records and that penalty shall be determined in accordance with Section 6038A of the Internal Revenue Code, except as otherwise provided.",
    "(3) The penalty amounts in Section 6038A(d) of the Internal Revenue Code, relating to penalty for failure to furnish information or maintain records, are modified by substituting “$10,000” in lieu of “$25,000.”",
    "(4) Section 6038A(e) of the Internal Revenue Code, relating to enforcement of requests for certain records, is modified as follows:",
    "(A) Each reference to Section 7602, 7603, or 7604 of the Internal Revenue Code shall instead refer to Section 19504.",
    "(B) Each reference to “summons” shall instead refer to “subpoena duces tecum.”",
    "(C) Section 6038A(e)(4)(C) of the Internal Revenue Code shall refer to “superior courts of the State of California for the Counties of Los Angeles, Sacramento, and San Diego, and for the City and County of San Francisco,” instead of “United States district court for the district in which the person (to whom the summons is issued) resides or is found.”",
    "(b) In the case of a corporation, each of the following shall apply:",
    "(1) Section 6038B of the Internal Revenue Code, relating to notice of certain transfers to foreign persons, shall apply, except as otherwise provided.",
    "(2) The information required to be filed with the Franchise Tax Board under this subdivision shall be a copy of the information required to be filed with the Internal Revenue Service.",
    "(3) (A) A penalty shall be imposed under this part for failure to furnish information and that penalty shall be determined in accordance with Section 6038B of the Internal Revenue Code, except as otherwise provided.",
    "(B) Subparagraph (A) shall not apply to any transfer described in Section 6038B(a)(1)(B) of the Internal Revenue Code.",
    "(c) (1) Section 6038C of the Internal Revenue Code, relating to information with respect to foreign corporations engaged in United States business, shall apply.",
    "(2) A penalty shall be imposed under this part for failure to furnish information or maintain records and that penalty shall be determined in accordance with Section 6038C of the Internal Revenue Code.",
    "(3) Section 6038C(d) of the Internal Revenue Code, relating to enforcement of requests for certain records, is modified as follows:",
    "(A) Each reference to Section 7602, 7603, or 7604 of the Internal Revenue Code shall instead refer to Section 19504.",
    "(B) Each reference to “summons” shall instead refer to “subpoena duces tecum.”",
    "(d) (1) Section 6038D of the Internal Revenue Code, relating to information with respect to foreign financial assets, shall apply.",
    "(2) A penalty shall be imposed under this part for failure to furnish information and that penalty shall be determined in accordance with Section 6038D of the Internal Revenue Code.",
    "(e) For purposes of this part, the information required to be filed with the Franchise Tax Board pursuant to this section shall be a copy of the information filed with the Internal Revenue Service.",
    "(f) For purposes of this section, each of the following shall apply:",
    "(1) Section 7701(a)(4) of the Internal Revenue Code, relating to the term “domestic,” shall apply.",
    "(2) Section 7701(a)(5) of the Internal Revenue Code, relating to the term “foreign,” shall apply.",
    "(3) Section 7701(a)(30) of the Internal Revenue Code, relating to the term “United States person,” shall apply. However, the term “United States person” shall not include any corporation that is not subject to the tax imposed under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501), of Part 11.",
    "(g) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 2016."]
  -- CA:19141.6@RTC19141.6.200086222
  | .ca19141x6 =>
    ["(a) Each taxpayer determining its income subject to tax pursuant to Section 25101 or electing to file pursuant to Section 25110 shall, for taxable years beginning on or after January 1, 1994, maintain (in the location, in the manner, and to the extent prescribed in regulations promulgated by the Franchise Tax Board on or before December 31, 1995) and make available upon request all of the following:",
    "(1) Any records as may be appropriate to determine the correct treatment of the components that are a part of one or more unitary businesses for purposes of determining the income derived from or attributable to this state pursuant to Section 25101 or 25110.",
    "(2) Any records as may be appropriate to determine the correct treatment of amounts that are attributable to the classification of an item as business or nonbusiness income for purposes of Article 2 (commencing with Section 25120) of Chapter 17 of Part 11.",
    "(3) Any records as may be appropriate to determine the correct treatment of the apportionment factors for purposes of Article 2 (commencing with Section 25120) of Chapter 17 of Part 11.",
    "(4) Documents and information, including any questionnaires completed and submitted to the Internal Revenue Service, that are necessary to audit issues involving attribution of income to the United States or foreign jurisdictions under Section 882 of, or Subpart F of Part III of Subchapter N of, or similar provisions of, the Internal Revenue Code.",
    "(b) For purposes of this section:",
    "(1) Information for any year shall be retained for that period of time in which the taxpayers’ income or franchise tax liability to this state may be subject to adjustment, including all periods in which additional income or franchise taxes may be assessed, not to exceed eight years from the due date or extended due date of the return, or during which a protest is pending before the Franchise Tax Board, or an appeal is pending before the State Board of Equalization, or a lawsuit is pending in the courts of this state or the United States with respect to California franchise or income tax.",
    "(2) “Related party” means corporations that are related because one owns or controls, directly or indirectly, more than 50 percent of the stock of the other or because more than 50 percent of the voting stock of each is owned or controlled, directly or indirectly, by the same interests.",
    "(3) “Records” includes any books, papers, or other data.",
    "(c) (1) If a corporation subject to this section fails to maintain or fails to cause another to maintain records as required by subdivision (a), that corporation shall pay a penalty of ten thousand dollars ($10,000) for each taxable year with respect to which the failure occurs.",
    "(2) If any failure described in paragraph (1) continues for more than 90 days after the day on which the Franchise Tax Board mails notice of the failure to the corporation, that corporation shall pay a penalty (in addition to the amount required under paragraph (1)) of ten thousand dollars ($10,000) for each 30-day period (or fraction thereof) during which the failure continues after the expiration of the 90-day period. The additional penalty imposed by this subdivision shall not exceed a maximum of fifty thousand dollars ($50,000) if the failure to maintain or the failure to cause another to maintain is not willful. This maximum shall apply with respect to taxable years beginning on or after January 1, 1994, and before the earlier of the first day of the month following the month in which regulations are adopted pursuant to this section or December 31, 1995.",
    "(3) For purposes of this section, the time prescribed by regulations to maintain records (and the beginning of the 90-day period after notice by the Franchise Tax Board) shall be treated as not earlier than the last day on which (as shown to the satisfaction of the Franchise Tax Board) reasonable cause existed for failure to maintain the records.",
    "(d) (1) The Franchise Tax Board may apply the rules of paragraph (2) whether or not the board begins a proceeding to enforce a subpoena, or subpoena duces tecum, if subparagraphs (A), (B), and (C) apply:",
    "(A) For purposes of determining the correct treatment under Part 11 (commencing with Section 23001) of the items described in subdivision (a), the Franchise Tax Board issues a subpoena or subpoena duces tecum to a corporation to produce (either directly or as agent for the related party) any records or testimony.",
    "(B) The subpoena or subpoena duces tecum is not quashed in a proceeding begun under paragraph (3) and is not determined to be invalid in a proceeding begun under Section 19504 to enforce the subpoena or subpoena duces tecum.",
    "(C) The corporation does not substantially comply in a timely manner with the subpoena or subpoena duces tecum and the Franchise Tax Board has sent by certified or registered mail a notice to that corporation that it has not substantially complied.",
    "(D) If the corporation fails to maintain or fails to cause another to maintain records as required by subdivision (a), and by reason of that failure, the subpoena, or subpoena duces tecum, is quashed in a proceeding described in subparagraph (B) or the corporation is not able to provide the records requested in the subpoena or subpoena duces tecum, the Franchise Tax Board may apply the rules of paragraph (2) to any of the items described in subdivision (a) to which the records relate.",
    "(2) (A) All of the following shall be determined by the Franchise Tax Board in the Franchise Tax Board’s sole discretion from the Franchise Tax Board’s own knowledge or from information the Franchise Tax Board may obtain through testimony or otherwise:",
    "(i) The components that are a part of one or more unitary businesses for purposes of determining the income derived from or attributable to this state pursuant to Section 25101 or 25110.",
    "(ii) Amounts that are attributable to the classification of an item as business or nonbusiness income for purposes of Article 2 (commencing with Section 25120) of Chapter 17 of Part 11.",
    "(iii) The apportionment factors for purposes of Article 2 (commencing with Section 25120) of Chapter 17 of Part 11.",
    "(iv) The correct amount of income under Section 882 of, or Subpart F of Part III of Subchapter N of, or similar provisions of, the Internal Revenue Code.",
    "(B) This paragraph shall apply to determine the correct treatment of the items described in subdivision (a) unless the corporation is authorized by its related parties (in the manner and at the time as the Franchise Tax Board shall prescribe) to act as the related parties’ limited agent solely for purposes of applying Section 19504 with respect to any request by the Franchise Tax Board to examine records or produce testimony related to any item described in subdivision (a) or with respect to any subpoena or subpoena duces tecum for the records or testimony. The appearance of persons or the production of records by reason of the corporation being an agent shall not subject those persons or records to legal process for any purpose other than determining the correct treatment under Part 11 of the items described in subdivision (a).",
    "(C) Determinations made in the sole discretion of the Franchise Tax Board pursuant to this paragraph may be appealed to the State Board of Equalization, in the manner and at the time prescribed by Section 19045 or 19324, or may be the subject of an action to recover tax, in the manner and at a time prescribed by Section 19382. The review of determinations by the board or the court shall be limited to whether the determinations were arbitrary or capricious, or are not supported by substantial evidence.",
    "(3) (A) Notwithstanding any other law or rule of law, any reporting corporation to which the Franchise Tax Board issues a subpoena or subpoena duces tecum referred to in subparagraph (A) of paragraph (1) shall have the right to begin a proceeding to quash the subpoena or subpoena duces tecum not later than the 90th day after the subpoena or subpoena duces tecum was issued. In that proceeding, the Franchise Tax Board may seek to compel compliance with the subpoena or subpoena duces tecum.",
    "(B) Notwithstanding any other law or rule of law, any reporting corporation that has been notified by the Franchise Tax Board that it has determined that the corporation has not substantially complied with a subpoena or subpoena duces tecum referred to in paragraph (1) shall have the right to begin a proceeding to review the determination not later than the 90th day after the day on which the notice referred to in subparagraph (C) of paragraph (1) was mailed. If the proceeding is not begun on or before the 90th day, the determination by the Franchise Tax Board shall be binding and shall not be reviewed by any court.",
    "(C) The superior courts of the State of California for the Counties of Los Angeles, Sacramento, and San Diego, and for the City and County of San Francisco, shall have jurisdiction to hear any proceeding brought under subparagraphs (A) and (B). Any order or other determination in the proceeding shall be treated as a final order that may be appealed.",
    "(D) If any corporation takes any action as provided in subparagraphs (A) and (B), the running of any period of limitations under Sections 19057 to 19064, inclusive (relating to the assessment and collection of tax), or under Section 19704 (relating to criminal prosecutions) with respect to that corporation shall be suspended for the period during which the proceedings, and appeals therein, are pending. In no event shall any period expire before the 90th day after the day on which there is a final determination in the proceeding."]
end TaxLaw.StateProcedureCriminalCourtRulemakingLaw
