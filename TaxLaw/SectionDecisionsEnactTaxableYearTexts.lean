import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactTaxableYearLaw
open Lean

inductive Code where
  | readCA_19506
  | readCA_19520
  | readCA_19526
  | readCA_19529
  | readCA_19581
  | readCA_19602
  | readCA_19605
  | readCA_19607
  | readCA_41001
  | readCA_41004
  | readCA_41040
  | readCA_41143_4
  | readCA_41143
  | readCA_41144
  | readCA_42107
  | readCA_481
  | readCA_485
  | readCA_62_11
  | readCA_67
  | readUS_5721
  | readUS_5722
  | readUS_5741
  | readUS_7524
  | readCA_19730
  | readCA_7070
  | readCA_7080
  | readCA_7153_5
  | readCA_6272
  | readCA_6281
  | readCA_17734
  | readCA_17745_1
  | readCA_17755
  | readCA_3103
  | readCA_3104
  | readCA_38101
  | readCA_38105
  | readCA_38110
  | readCA_38115
  | readCA_38803
  | readCA_40001
  | readCA_40003
  | readCA_40005
  | readCA_40006
  | readCA_40018
  | readCA_40019_1
  | readCA_40019
  | readCA_40022
  | readCA_40024
  | readCA_40035
  | readCA_40041_5
  | readCA_40041
  | readCA_40043
  | readCA_40044
  | readCA_40181
  | readCA_40187
  | readCA_6204
  | readCA_182_5
  | readCA_184
  | readCA_187_5
  | readCA_187
  | readCA_188_5
  | readCA_188
  | readCA_190
  | readCA_191
  | readCA_196_93_RTC196_93_199533
  | readCA_196_93_RTC196_93_199543
  | readCA_196_93_RTC196_93_199553
  | readCA_197_2
  | readCA_197_3
  | readCA_197_4
  | readCA_197_5
  | readCA_197_6
  | readCA_197_8
  | readCA_197_9
  | readCA_198
  | readCA_214_10
  | readUS_1444
  | readUS_1464
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_19506 => "19506"
  | .readCA_19520 => "19520"
  | .readCA_19526 => "19526"
  | .readCA_19529 => "19529"
  | .readCA_19581 => "19581"
  | .readCA_19602 => "19602"
  | .readCA_19605 => "19605"
  | .readCA_19607 => "19607"
  | .readCA_41001 => "41001"
  | .readCA_41004 => "41004"
  | .readCA_41040 => "41040"
  | .readCA_41143_4 => "41143.4"
  | .readCA_41143 => "41143"
  | .readCA_41144 => "41144"
  | .readCA_42107 => "42107"
  | .readCA_481 => "481"
  | .readCA_485 => "485"
  | .readCA_62_11 => "62.11"
  | .readCA_67 => "67"
  | .readUS_5721 => "US:5721"
  | .readUS_5722 => "US:5722"
  | .readUS_5741 => "US:5741"
  | .readUS_7524 => "US:7524"
  | .readCA_19730 => "19730"
  | .readCA_7070 => "7070"
  | .readCA_7080 => "7080"
  | .readCA_7153_5 => "7153.5"
  | .readCA_6272 => "6272"
  | .readCA_6281 => "6281"
  | .readCA_17734 => "17734"
  | .readCA_17745_1 => "17745.1"
  | .readCA_17755 => "17755"
  | .readCA_3103 => "3103"
  | .readCA_3104 => "3104"
  | .readCA_38101 => "38101"
  | .readCA_38105 => "38105"
  | .readCA_38110 => "38110"
  | .readCA_38115 => "38115"
  | .readCA_38803 => "38803"
  | .readCA_40001 => "40001"
  | .readCA_40003 => "40003"
  | .readCA_40005 => "40005"
  | .readCA_40006 => "40006"
  | .readCA_40018 => "40018"
  | .readCA_40019_1 => "40019.1"
  | .readCA_40019 => "40019"
  | .readCA_40022 => "40022"
  | .readCA_40024 => "40024"
  | .readCA_40035 => "40035"
  | .readCA_40041_5 => "40041.5"
  | .readCA_40041 => "40041"
  | .readCA_40043 => "40043"
  | .readCA_40044 => "40044"
  | .readCA_40181 => "40181"
  | .readCA_40187 => "40187"
  | .readCA_6204 => "6204"
  | .readCA_182_5 => "182.5"
  | .readCA_184 => "184"
  | .readCA_187_5 => "187.5"
  | .readCA_187 => "187"
  | .readCA_188_5 => "188.5"
  | .readCA_188 => "188"
  | .readCA_190 => "190"
  | .readCA_191 => "191"
  | .readCA_196_93_RTC196_93_199533 => "CA:196.93@RTC196.93.199533"
  | .readCA_196_93_RTC196_93_199543 => "CA:196.93@RTC196.93.199543"
  | .readCA_196_93_RTC196_93_199553 => "CA:196.93@RTC196.93.199553"
  | .readCA_197_2 => "197.2"
  | .readCA_197_3 => "197.3"
  | .readCA_197_4 => "197.4"
  | .readCA_197_5 => "197.5"
  | .readCA_197_6 => "197.6"
  | .readCA_197_8 => "197.8"
  | .readCA_197_9 => "197.9"
  | .readCA_198 => "198"
  | .readCA_214_10 => "214.10"
  | .readUS_1444 => "US:1444"
  | .readUS_1464 => "US:1464"

def Code.words : Code → List String
  -- CA:19506@RTC19506.19933126
  | .readCA_19506 =>
    ["The Franchise Tax Board may appoint one or more deputies or assistants to conduct hearings, prescribe regulations, or perform any other duty imposed by this part or other laws of the state upon the Franchise Tax Board."]
  -- CA:19520@RTC19520.20034556
  | .readCA_19520 =>
    ["Unless otherwise specifically provided, if a provision of law, including Section 1088.5 and Section 1088.8 of the Unemployment Insurance Code, authorizes the use of information for tax enforcement purposes, the term “tax enforcement” includes the collection of any amount referred to the Franchise Tax Board for collection under a provision of law that authorizes the Franchise Tax Board to collect that amount in the same manner as an unpaid tax liability is collected by the Franchise Tax Board."]
  -- CA:19526@RTC19526.19933126
  | .readCA_19526 =>
    ["The Franchise Tax Board shall develop and maintain a taxpayer cross-reference file which shall be used as a part of a nonwage earner filing enforcement program. The taxpayer cross-reference file may include information from taxpayer identification information available from tax returns, application forms, other documents, and any other files as already exist and are maintained by the state’s major revenue agencies. The taxpayer cross-reference file shall only be used for the purposes of tax law enforcement and administration."]
  -- CA:19529@RTC19529.20054282
  | .readCA_19529 =>
    ["The Franchise Tax Board shall notify the Registrar of Contractors of the Contractors State License Board, the Director of Employment Development, the Economic and Employment Enforcement Coalition, and the Joint Enforcement Strike Force on the Underground Economy upon the arraignment of or the filing of criminal charges against any individual for a violation of Chapter 9 (commencing with Section 19701) of this Part if that individual engages in the business or acts in the capacity of a contractor within this state pursuant to a license issued by the Contractors State License Board or if that individual unlawfully engages in the business or acts in the capacity of a contractor within this state without having a license therefor."]
  -- CA:19581@RTC19581.19933126
  | .readCA_19581 =>
    ["In enacting the California Personal Income Tax Fairness, Simplification, and Conformity Act of 1987, the Legislature finds and declares that for most taxpayers in most ordinary circumstances, the burden of preparing tax returns could be greatly reduced by the availability of state tax forms which would allow taxpayers to copy numbers from the federal return, make simple adjustments, look up the tax in published tax tables, subtract state tax credits, and either pay the amount due or file for a refund."]
  -- CA:19602@RTC19602.200413
  | .readCA_19602 =>
    ["Except for amounts collected or accrued under Sections 17935, 17941, 17948, 19532, and 19561, and revenues deposited pursuant to Section 19602.5, all moneys and remittances received by the Franchise Tax Board as amounts imposed under Part 10 (commencing with Section 17001), and related penalties, additions to tax, and interest imposed under this part, shall be deposited, after clearance of remittances, in the State Treasury and credited to the Personal Income Tax Fund."]
  -- CA:19605@RTC19605.199695228
  | .readCA_19605 =>
    ["All moneys and remittances received by the Franchise Tax Board as fees imposed under Section 19532 or 19561 shall be treated as reimbursement of the Franchise Tax Board’s costs and shall be deposited into the General Fund."]
  -- CA:19607@RTC19607.200154317
  | .readCA_19607 =>
    ["All moneys and remittances received by the Franchise Tax Board as amounts imposed under Sections 17935, 17941, and 17948 and related penalties, additions to tax, interest, and other related amounts imposed under this part, shall be deposited, after clearance of remittances, in the State Treasury and credited to the Corporation Tax Fund."]
  -- CA:41001@RTC41001.1976443
  | .readCA_41001 =>
    ["This part is known and may be cited as the “Emergency Telephone Users Surcharge Act”."]
  -- CA:41004@RTC41004.2019542
  | .readCA_41004 =>
    ["“Department” means the California Department of Tax and Fee Administration."]
  -- CA:41040@RTC41040.202143261
  | .readCA_41040 =>
    ["Every service supplier or seller in this state shall register with the department upon a form prescribed by the department and shall set forth the name under which it transacts or intends to transact business and other information as the department may require."]
  -- CA:41143.4@RTC41143.4.202274736
  | .readCA_41143_4 =>
    ["Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the director or their designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court."]
  -- CA:41143@RTC41143.2021432135
  | .readCA_41143 =>
    ["Any person who fails or refuses to file a return or report required to be made or who fails or refuses to furnish a supplemental report or other data required by the department, or who renders a false or fraudulent report is guilty of a misdemeanor and may be punished by a fine not exceeding five hundred dollars ($500) for each offense."]
  -- CA:41144@RTC41144.2021432136
  | .readCA_41144 =>
    ["A certificate by the department or an employee of the department stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing of personal service in accordance with any requirement of this part for the giving of notice. Unless otherwise specifically required, any notice required by this part to be mailed or served may be given by mailing or personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:42107@RTC42107.202017913
  | .readCA_42107 =>
    ["A local jurisdiction or local agency shall pay to the department its pro rata share of the department’s cost of collection and administration."]
  -- CA:481@RTC481.19852003
  | .readCA_481 =>
    ["All information requested by the assessor or the board pursuant to this article or furnished in the change in ownership statement shall be held secret by the assessor and the board. All information furnished in either the preliminary change in ownership statement or the change in ownership statement shall be held secret by those authorized by law to receive or have access to this information. These statements are not public documents and are not open to inspection, except as provided in Section 408."]
  -- CA:485@RTC485.1981714399
  | .readCA_485 =>
    ["If, after written request by the assessor, any person fails to comply with any provision of law for furnishing information required by Section 480, the assessor, based upon information in his possession, shall estimate the value of the property and, based upon this estimate, promptly assess the property."]
  -- CA:62.11@RTC62.11.20072772
  | .readCA_62_11 =>
    ["Change in ownership does not include the recordation of a certificate of sale pursuant to subdivision (a) of Section 729.040 of the Code of Civil Procedure, relating to property sold subject to the right of redemption, for the period in which the right of redemption exists."]
  -- CA:67@RTC67.1979242
  | .readCA_67 =>
    ["“Purchased” or “purchase” means a change in ownership for consideration."]
  -- US:5721
  | .readUS_5721 =>
    ["Every manufacturer or importer of tobacco products, processed tobacco, or cigarette papers and tubes, and every export warehouse proprietor, shall make a true and accurate inventory at the time of commencing business, at the time of concluding business, and at such other times, in such manner and form, and to include such items, as the Secretary shall by regulation prescribe. Such inventories shall be subject to verification by any internal revenue officer."]
  -- US:5722
  | .readUS_5722 =>
    ["Every manufacturer or importer of tobacco products, processed tobacco, or cigarette papers and tubes, and every export warehouse proprietor, shall make reports containing such information, in such form, at such times, and for such periods as the Secretary shall by regulation prescribe."]
  -- US:5741
  | .readUS_5741 =>
    ["Every manufacturer of tobacco products, processed tobacco, or cigarette papers and tubes, every importer, and every export warehouse proprietor shall keep such records in such manner as the Secretary shall by regulation prescribe. The records required under this section shall be available for inspection by any internal revenue officer during business hours."]
  -- US:7524
  | .readUS_7524 =>
    ["Not less often than annually, the Secretary shall send a written notice to each taxpayer who has a tax delinquent account of the amount of the tax delinquency as of the date of the notice."]
  -- CA:19730@RTC19730.200422611
  | .readCA_19730 =>
    ["The Franchise Tax Board shall administer a tax amnesty program for taxpayers subject to Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001), as provided in this chapter."]
  -- CA:7070@RTC7070.20042266
  | .readCA_7070 =>
    ["The board shall develop and administer a tax amnesty program for taxpayers subject to Part 1 (commencing with Section 6001), as provided in this article."]
  -- CA:7080@RTC7080.198815741
  | .readCA_7080 =>
    ["This article shall be known and may be cited as “The Harris-Katz California Taxpayers’ Bill of Rights.”"]
  -- CA:7153.5@RTC7153.5.199490310
  | .readCA_7153_5 =>
    ["Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the reporting, assessment, or payment of a tax or an amount due required by law to be made is guilty of a felony when the amount of unreported tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, two years, or three years, or both the fine and imprisonment in the discretion of the court."]
  -- CA:6272@RTC6272.19711816
  | .readCA_6272 =>
    ["“Vehicle” is as defined in Section 670 of the Vehicle Code and shall include off-highway motor vehicles subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code."]
  -- CA:6281@RTC6281.198197527
  | .readCA_6281 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, a mobilehome or commercial coach required to be annually registered under the Health and Safety Code, or a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vessel or aircraft, when such property is included in any transfer of all or substantially all the property held or used in the course of business activities of the person selling the property and when after such transfer the real or ultimate ownership of such property is substantially similar to that which existed before such transfer. For the purposes of this section, stockholders, bondholders, partners, or other persons holding an interest in a corporation or other entity are regarded as having the “real or ultimate ownership” of the property of that corporation or other entity."]
  -- CA:17734@RTC17734.200192016
  | .readCA_17734 =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, in the case of a nonresident beneficiary, income and deduction derived through an estate or trust shall be included in that computation only to the extent that the income or deduction is derived by the estate or trust from sources within this state."]
  -- CA:17745.1@RTC17745.1.198348859
  | .readCA_17745_1 =>
    ["The amendments of Sections 17742 and 17745 made at the 1963 Regular Session of the Legislature shall be applicable only with respect to taxable years beginning after December 31, 1962. Whether or not the income of a trust which is or was accumulated or is or was accumulated and distributed or accumulated and distributable is taxable by California for the years prior to 1963 shall be determined as if Sections 17742 and 17745 had not been amended at the 1963 Regular Session of the Legislature and without inferences drawn from the fact that such amendments were not made applicable with respect to taxable years beginning before January 1, 1963."]
  -- CA:17755@RTC17755.20144784
  | .readCA_17755 =>
    ["For taxable years beginning on or after January 1, 2014, Section 664(c)(2) of the Internal Revenue Code, relating to excise tax, shall not apply and, in lieu thereof, the unrelated business taxable income, as defined in Section 23732, of every charitable remainder annuity trust or charitable remainder unitrust shall be subject to tax under Section 17651."]
  -- CA:3103@RTC3103.199153227
  | .readCA_3103 =>
    ["An abstract or a copy of the judgment with respect to unsecured taxes shall be recorded, without fee, in the office of the county recorder of any county. From the time of the recording, the amount of the tax, penalty, and interest set forth constitutes a lien upon all property of the assessee in the county, owned by him or her or afterward, and before the lien expires, acquired by him or her. The lien has the force, effect, and priority of a judgment lien and continues for 10 years from the date of the recording unless sooner released or otherwise discharged. The lien imposed by this section shall not be valid insofar as personal property is concerned as against a purchaser for value without actual knowledge of the lien."]
  -- CA:3104@RTC3104.1968911
  | .readCA_3104 =>
    ["Notwithstanding any other provisions of law relating to interest authorized or allowed as a result of any judgment duly entered, the additional penalty provided for in this division shall be imposed in lieu of any such judgment interest."]
  -- CA:38101@RTC38101.1976176
  | .readCA_38101 =>
    ["This part is known and may be cited as the “Timber Yield Tax Law.”"]
  -- CA:38105@RTC38105.1976176
  | .readCA_38105 =>
    ["“Rate adjustment county” means the following counties: Alpine, Del Norte, El Dorado, Glenn, Humboldt, Lassen, Mendocino, Modoc, Nevada, Placer, Plumas, Shasta, Sierra, Siskiyou, Tehama, Trinity, and Yuba."]
  -- CA:38110@RTC38110.1976176
  | .readCA_38110 =>
    ["“Yield tax” means the dollar amount derived by multiplying the net volume of harvested timber by the appropriate immediate harvest value per unit and by the yield tax rate."]
  -- CA:38115@RTC38115.198194716
  | .readCA_38115 =>
    ["A timber yield tax is hereby imposed on every timber owner who harvests his timber or causes it to be harvested on or after April 1, 1977, and on every timber owner of felled or downed timber who acquires title to such felled or downed timber in this state from an exempt person or agency described in Section 38104 on or after that date, and on every person who, without authorization, intentionally or unintentionally harvests or causes to be harvested timber owned by another, at the rate of 6 percent of the total immediate harvest value of that timber or at such other rate as may be fixed pursuant to Chapter 3 (commencing with Section 38202) of this part. The immediate harvest value shall be determined as of the scaling date."]
  -- CA:38803@RTC38803.198749841
  | .readCA_38803 =>
    ["Any violation of this part by any person is a misdemeanor. Each offense shall be punished by a fine of not less than one thousand dollars ($1,000) and not more than five thousand dollars ($5,000), or imprisonment not exceeding one year in the county jail, or both the fine and imprisonment."]
  -- CA:40001@RTC40001.1974991
  | .readCA_40001 =>
    ["This part is known and may be cited as the “Energy Resources Surcharge Law.”"]
  -- CA:40003@RTC40003.1974991
  | .readCA_40003 =>
    ["“Surcharge” means a tax levied by this state."]
  -- CA:40005@RTC40005.202449964
  | .readCA_40005 =>
    ["“Board” or “department” means the California Department of Tax and Fee Administration."]
  -- CA:40006@RTC40006.1974991
  | .readCA_40006 =>
    ["“In this state” means within the exterior limits of the State of Caliornia and includes all territory within those limits owned by or ceded to the United States of America."]
  -- CA:40018@RTC40018.1977624
  | .readCA_40018 =>
    ["Every person consuming electrical energy in this state purchased from an electric utility, or the United States or an agency thereof, is liable for the surcharge. His liability is not extinguished until the surcharge has been paid to this state, except that payment to an electric utility registered under this part is sufficient to relieve the consumer from further liability for the surcharge."]
  -- CA:40019.1@RTC40019.1.1977624
  | .readCA_40019_1 =>
    ["Notwithstanding the provisions of Section 40019, an electric utility may collect the surcharge from another electric utility under such terms and conditions as are agreed upon by the electric utilities involved and the board."]
  -- CA:40019@RTC40019.1974991
  | .readCA_40019 =>
    ["Every electric utility making sales of electrical energy to consumers in this state shall collect the surcharge from each consumer, other than a consumer that is an electric utility, at the time it collects its billings from the consumer for the electrical energy sold; provided, the duty to collect the surcharge from a consumer shall commence with the beginning of the first regular billing period applicable to that person which starts on or after the operative date of this part."]
  -- CA:40022@RTC40022.1974991
  | .readCA_40022 =>
    ["Any amounts collected by an electric utility from a consumer on account of the purchase of electrical energy the consumption of which is subject to the surcharge shall be applied proportionately between the liability of the consumer on account of the purchase of the electrical energy and the liability of the consumer for the surcharge."]
  -- CA:40024@RTC40024.1977940
  | .readCA_40024 =>
    ["Notwithstanding any other provision of law to the contrary, persons subject to the jurisdiction of the Public Utilities Commission need not obtain any authorization from the commission to comply with the provisions of this part."]
  -- CA:40035@RTC40035.1974991
  | .readCA_40035 =>
    ["Every electric utility selling electrical energy for consumption in this state shall register with the board upon a form prescribed by the board and shall set forth the name under which the utility transacts or intends to transact business and such other information as the board may require."]
  -- CA:40041.5@RTC40041.5.1974991
  | .readCA_40041_5 =>
    ["In any instances where an exemption is claimed by reason of the provisions of Section 40041, an electric utility or a consumer may request the board to issue a ruling as to the validity of the exemption, accompanying the request with a statement showing the facts and basis for the claim. The board shall issue its ruling within 30 days of receipt of the request. Pending issuance of the ruling, the electric utility shall not be obligated to collect the surcharge from the claimant."]
  -- CA:40041@RTC40041.1974991
  | .readCA_40041 =>
    ["The consumption of electrical energy which this state is prohibited from taxing under the Constitution of the United States or under the Constitution of this state is exempt from the surcharge."]
  -- CA:40043@RTC40043.1974991
  | .readCA_40043 =>
    ["The consumption by an electric utility of purchased electrical energy that is used directly, lost by dissipation or unaccounted for in accordance with generally accepted accounting principles by the electric utility in the process of generation, transmission and distribution of electrical energy is exempt from the surcharge."]
  -- CA:40044@RTC40044.1974991
  | .readCA_40044 =>
    ["When an electric utility purchases electrical energy and pools in its system the energy with electrical energy generated by it, the consumption of electrical energy in this state from the pool by the utility during any quarter shall be deemed to be a consumption of energy generated by it to the extent that the kilowatt-hours of the electrical energy generated by it during the quarter exceeds the kilowatt-hours consumed by the electric utility."]
  -- CA:40181@RTC40181.1974991
  | .readCA_40181 =>
    ["All amounts required to be paid to the state under this part shall be paid to the board in the form of remittances payable to State Board of Equalization of the State of California. The board shall transmit the payments to the State Treasurer to be deposited in the State Treasury to the credit of the Energy Resources Surcharge Fund, which fund is hereby created."]
  -- CA:40187@RTC40187.199555551
  | .readCA_40187 =>
    ["Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court."]
  -- CA:6204@RTC6204.1968501
  | .readCA_6204 =>
    ["The tax required to be collected by the retailer and any amount unreturned to the customer which is not tax but was collected from the customer under the representation by the retailer that it was tax constitutes debts owed by the retailer to this state."]
  -- CA:182.5@RTC182.5.1986163
  | .readCA_182_5 =>
    ["If an eligible county has adopted an ordinance in accordance with Section 191, the tax collector shall certify to the Director of Finance on or before May 1, 1986, the total amount of supplemental roll property tax deferral claims submitted pursuant to Section 191 to the county by 5 p.m. on April 10, 1986."]
  -- CA:184@RTC184.1986163
  | .readCA_184 =>
    ["If the tax collector of an eligible county has certified to the Director of Finance the information specified in Section 182.5, the Director of Finance shall certify this amount to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:187.5@RTC187.5.1986163
  | .readCA_187_5 =>
    ["On or before December 31, 1986, each eligible county which has adopted an ordinance in accordance with Section 191, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 184, less the amount of its supplemental roll property tax revenue lost in the 1985–86 fiscal year as the result of reassessment pursuant to Section 170 of that property which was damaged or destroyed by the storms and floods of February 1986 and for which a deferral of supplemental roll property taxes was claimed pursuant to the ordinance adopted in accordance with Section 191."]
  -- CA:187@RTC187.1986163
  | .readCA_187 =>
    ["On or before December 31, 1986, each eligible county shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 183, less the amount of its property tax revenue lost in the 1985–86 fiscal year as a result of the reassessment pursuant to Section 170 of that property which was damaged or destroyed by the storms and floods of February 1986. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:188.5@RTC188.5.1986163
  | .readCA_188_5 =>
    ["The Department of Finance and the Controller shall establish guidelines in carrying out the provisions of this chapter. These guidelines shall include a procedure for the review of claims submitted by an eligible county to the Department of Finance for allocations under this chapter. Notwithstanding Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, these standards shall not be subject to the review and approval of the Office of Administrative Law."]
  -- CA:188@RTC188.198611105
  | .readCA_188 =>
    ["The allocation of funds to and the repayment of funds by counties made pursuant to this chapter shall be subject to review and audit by the Controller."]
  -- CA:190@RTC190.198611106
  | .readCA_190 =>
    ["It is the intent of this chapter to provide immediate tax relief where property was damaged during the February 1986 storms and floods and to ensure that local governments receive the property tax revenues necessary to carry out their operations in the 1985–86 fiscal year."]
  -- CA:191@RTC191.198611107
  | .readCA_191 =>
    ["Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0.5 which has sustained ten thousand dollars ($10,000) or more in damage as the result of floods or storms occurring in February 1986 if the owner files a claim for deferral on or before April 10, 1986, with the assessor. The corrected supplemental bill shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the second installment of the original bill, whichever is later."]
  -- CA:196.93@RTC196.93.199533
  | .readCA_196_93_RTC196_93_199533 =>
    ["On or before December 31, 1995, or as soon as possible thereafter, each eligible county, as described in Section 196.91, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.92, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.93@RTC196.93.199543
  | .readCA_196_93_RTC196_93_199543 =>
    ["On or before December 31, 1995, or as soon as possible thereafter, each eligible county, as described in Section 196.91, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.92, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.93@RTC196.93.199553
  | .readCA_196_93_RTC196_93_199553 =>
    ["On or before June 30, 1996, each eligible county, as described in Section 196.91, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.92, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:197.2@RTC197.2.1989167
  | .readCA_197_2 =>
    ["On or before January 15, 1990, the tax collector of an eligible county shall certify to the Director of Finance the total amount of the first installment of property taxes for all eligible property on both the regular secured roll and the supplemental roll for the 1989–90 fiscal year which were deferred pursuant to Section 197.1."]
  -- CA:197.3@RTC197.3.1989168
  | .readCA_197_3 =>
    ["If an eligible county has adopted an ordinance in accordance with Section 197.9, the tax collector shall certify to the Director of Finance on or before January 31, 1990, the total amount of supplemental roll property tax deferral claims submitted pursuant to Section 197.9 to the county by 5 p.m. on December 10, 1989."]
  -- CA:197.4@RTC197.4.198761
  | .readCA_197_4 =>
    ["After the tax collector of an eligible county has made the applicable certification to the Director of Finance pursuant to Section 197.2, the director shall, within 30 days and after verification, certify this amount to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:197.5@RTC197.5.1989169
  | .readCA_197_5 =>
    ["On or before December 31, 1990, each eligible county shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 197.4, less the amount of its property tax revenue lost in the 1989–90 fiscal year with respect to eligible properties as a result of the reassessment pursuant to Section 170 of that property. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:197.6@RTC197.6.19891610
  | .readCA_197_6 =>
    ["On or before December 31, 1990, each eligible county which has adopted an ordinance in accordance with Section 197.9, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 197.4, less the amount of its supplemental roll property tax revenue lost in the 1989–90 fiscal year with respect to eligible properties as the result of reassessment pursuant to Section 170 of that property. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:197.8@RTC197.8.198761
  | .readCA_197_8 =>
    ["The allocation of funds to, and the repayment of funds by, counties made pursuant to this chapter shall be subject to review and audit by the Controller."]
  -- CA:197.9@RTC197.9.19891611
  | .readCA_197_9 =>
    ["Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent 1989–90 fiscal year supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0. 5 if the owner files a claim for deferral on or before December 10, 1989, with the assessor. Taxes deferred pursuant to this section shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the first installment of the original bill, whichever is later."]
  -- CA:198@RTC198.198761
  | .readCA_198 =>
    ["The Department of Finance shall establish guidelines in carrying out this chapter. These guidelines shall include a procedure for the review of claims submitted by an eligible county to the Department of Finance. Notwithstanding Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, these standards shall not be subject to the review and approval of the Office of Administrative Law."]
  -- CA:214.10@RTC214.10.19791161
  | .readCA_214_10 =>
    ["For purposes of Section 214, any nonprofit corporation organized and operated for the advancement of education, improvement of social conditions, and improvement of the job opportunities of low-income, unemployed and underemployed citizens of the communities in which they operate, and otherwise meeting all the requirements of Section 214, shall not be disqualified from receiving the welfare exemption solely because such organization receives all its funds from governmental agencies."]
  -- US:1444
  | .readUS_1444 =>
    ["For purposes of determining the withholding tax liability incurred in the Virgin Islands pursuant to this title (as made applicable to the Virgin Islands) with respect to amounts received from sources within the Virgin Islands by citizens and resident alien individuals of the United States, and corporations organized in the United States, the rate of withholding tax under sections 1441 and 1442 on income subject to tax under section 871(a)(1) or 881 shall not exceed the rate of tax on such income under section 871(a)(1) or 881, as the case may be."]
  -- US:1464
  | .readUS_1464 =>
    ["Where there has been an overpayment of tax under this chapter, any refund or credit made under chapter 65 shall be made to the withholding agent unless the amount of such tax was actually withheld by the withholding agent."]
end TaxLaw.SectionDecisionsEnactTaxableYearLaw
