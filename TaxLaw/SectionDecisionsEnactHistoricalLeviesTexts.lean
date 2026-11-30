import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactHistoricalLeviesLaw
open Lean

inductive Code where
  | readCA_36006
  | readCA_36011
  | readCA_36032
  | readCA_36033
  | readCA_36035
  | readCA_36037
  | readCA_36042
  | readUS_5822
  | readUS_5843
  | readUS_5847
  | readUS_5849
  | readCA_24355_5
  | readCA_24364
  | readCA_24373
  | readCA_17057_5
  | readCA_23610_4
  | readCA_12004
  | readCA_12006
  | readCA_12007
  | readCA_12008
  | readCA_12103
  | readCA_12107
  | readCA_12203
  | readCA_12255
  | readCA_12256
  | readCA_12281
  | readCA_12287
  | readCA_12289
  | readCA_12306
  | readCA_12414
  | readCA_12425
  | readCA_12426
  | readCA_12430
  | readCA_12432
  | readCA_12492
  | readCA_12633
  | readCA_12634
  | readCA_12635
  | readCA_12637
  | readCA_12676
  | readCA_12677
  | readCA_12678
  | readCA_12680
  | readCA_12691
  | readCA_12832
  | readCA_12980
  | readCA_12981
  | readCA_12982
  | readCA_12983_5
  | readCA_13105
  | readCA_13107
  | readCA_13153
  | readCA_13170
  | readCA_13221
  | readUS_4374
  | readCA_12205
  | readCA_17230
  | readUS_6688
  | readCA_6006_1
  | readCA_6010_1
  | readCA_6367
  | readCA_6390
  | readCA_13401
  | readCA_13403
  | readCA_13404
  | readCA_13405
  | readCA_13406
  | readCA_13407
  | readCA_13408
  | readCA_13409
  | readCA_13410
  | readCA_13503
  | readCA_13504
  | readCA_13510
  | readCA_13518
  | readCA_13519
  | readCA_13520
  | readCA_13532
  | readCA_13551
  | readCA_13555
  | readCA_13557
  | readCA_13617
  | readCA_13621
  | readCA_13681
  | readCA_13682
  | readCA_13684
  | readCA_13801
  | readCA_13810_1
  | readCA_13810_4
  | readCA_13820_10
  | readCA_13820_13
  | readCA_13820_1
  | readCA_13820_2
  | readCA_13820_3
  | readCA_13820_4
  | readCA_13820_5
  | readCA_13820_6
  | readCA_13820_8
  | readCA_13830_10
  | readCA_13830_11
  | readCA_13830_12
  | readCA_13830_2
  | readCA_13830_5
  | readCA_13830_6
  | readCA_13830_9
  | readCA_14010
  | readCA_14011
  | readCA_14012
  | readCA_14013
  | readCA_14204
  | readCA_14205
  | readCA_14206
  | readCA_14252
  | readCA_14301
  | readCA_16703
  | readCA_16704
  | readCA_16722
  | readCA_16732
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_36006 => "36006"
  | .readCA_36011 => "36011"
  | .readCA_36032 => "36032"
  | .readCA_36033 => "36033"
  | .readCA_36035 => "36035"
  | .readCA_36037 => "36037"
  | .readCA_36042 => "36042"
  | .readUS_5822 => "US:5822"
  | .readUS_5843 => "US:5843"
  | .readUS_5847 => "US:5847"
  | .readUS_5849 => "US:5849"
  | .readCA_24355_5 => "24355.5"
  | .readCA_24364 => "24364"
  | .readCA_24373 => "24373"
  | .readCA_17057_5 => "17057.5"
  | .readCA_23610_4 => "23610.4"
  | .readCA_12004 => "12004"
  | .readCA_12006 => "12006"
  | .readCA_12007 => "12007"
  | .readCA_12008 => "12008"
  | .readCA_12103 => "12103"
  | .readCA_12107 => "12107"
  | .readCA_12203 => "12203"
  | .readCA_12255 => "12255"
  | .readCA_12256 => "12256"
  | .readCA_12281 => "12281"
  | .readCA_12287 => "12287"
  | .readCA_12289 => "12289"
  | .readCA_12306 => "12306"
  | .readCA_12414 => "12414"
  | .readCA_12425 => "12425"
  | .readCA_12426 => "12426"
  | .readCA_12430 => "12430"
  | .readCA_12432 => "12432"
  | .readCA_12492 => "12492"
  | .readCA_12633 => "12633"
  | .readCA_12634 => "12634"
  | .readCA_12635 => "12635"
  | .readCA_12637 => "12637"
  | .readCA_12676 => "12676"
  | .readCA_12677 => "12677"
  | .readCA_12678 => "12678"
  | .readCA_12680 => "12680"
  | .readCA_12691 => "12691"
  | .readCA_12832 => "12832"
  | .readCA_12980 => "12980"
  | .readCA_12981 => "12981"
  | .readCA_12982 => "12982"
  | .readCA_12983_5 => "12983.5"
  | .readCA_13105 => "13105"
  | .readCA_13107 => "13107"
  | .readCA_13153 => "13153"
  | .readCA_13170 => "13170"
  | .readCA_13221 => "13221"
  | .readUS_4374 => "US:4374"
  | .readCA_12205 => "12205"
  | .readCA_17230 => "17230"
  | .readUS_6688 => "US:6688"
  | .readCA_6006_1 => "6006.1"
  | .readCA_6010_1 => "6010.1"
  | .readCA_6367 => "6367"
  | .readCA_6390 => "6390"
  | .readCA_13401 => "13401"
  | .readCA_13403 => "13403"
  | .readCA_13404 => "13404"
  | .readCA_13405 => "13405"
  | .readCA_13406 => "13406"
  | .readCA_13407 => "13407"
  | .readCA_13408 => "13408"
  | .readCA_13409 => "13409"
  | .readCA_13410 => "13410"
  | .readCA_13503 => "13503"
  | .readCA_13504 => "13504"
  | .readCA_13510 => "13510"
  | .readCA_13518 => "13518"
  | .readCA_13519 => "13519"
  | .readCA_13520 => "13520"
  | .readCA_13532 => "13532"
  | .readCA_13551 => "13551"
  | .readCA_13555 => "13555"
  | .readCA_13557 => "13557"
  | .readCA_13617 => "13617"
  | .readCA_13621 => "13621"
  | .readCA_13681 => "13681"
  | .readCA_13682 => "13682"
  | .readCA_13684 => "13684"
  | .readCA_13801 => "13801"
  | .readCA_13810_1 => "13810.1"
  | .readCA_13810_4 => "13810.4"
  | .readCA_13820_10 => "13820.10"
  | .readCA_13820_13 => "13820.13"
  | .readCA_13820_1 => "13820.1"
  | .readCA_13820_2 => "13820.2"
  | .readCA_13820_3 => "13820.3"
  | .readCA_13820_4 => "13820.4"
  | .readCA_13820_5 => "13820.5"
  | .readCA_13820_6 => "13820.6"
  | .readCA_13820_8 => "13820.8"
  | .readCA_13830_10 => "13830.10"
  | .readCA_13830_11 => "13830.11"
  | .readCA_13830_12 => "13830.12"
  | .readCA_13830_2 => "13830.2"
  | .readCA_13830_5 => "13830.5"
  | .readCA_13830_6 => "13830.6"
  | .readCA_13830_9 => "13830.9"
  | .readCA_14010 => "14010"
  | .readCA_14011 => "14011"
  | .readCA_14012 => "14012"
  | .readCA_14013 => "14013"
  | .readCA_14204 => "14204"
  | .readCA_14205 => "14205"
  | .readCA_14206 => "14206"
  | .readCA_14252 => "14252"
  | .readCA_14301 => "14301"
  | .readCA_16703 => "16703"
  | .readCA_16704 => "16704"
  | .readCA_16722 => "16722"
  | .readCA_16732 => "16732"

def Code.words : Code → List String
  -- CA:36006@RTC36006.20251725
  | .readCA_36006 =>
    ["This part shall be known and may be cited as the “California Firearm Excise Tax Law.”"]
  -- CA:36011@RTC36011.20232317
  | .readCA_36011 =>
    ["Commencing July 1, 2024, an excise tax is hereby imposed upon licensed firearms dealers, firearms manufacturers, and ammunition vendors, at the rate of 11 percent of the gross receipts from the retail sale in this state of any firearm, firearm precursor part, or ammunition."]
  -- CA:36032@RTC36032.20232317
  | .readCA_36032 =>
    ["The taxes imposed by this part are due and payable to the department quarterly on or before the last day of the month next succeeding each quarterly period of three months."]
  -- CA:36033@RTC36033.20232317
  | .readCA_36033 =>
    ["On or before the last day of the month following each quarterly period, a return for the preceding quarterly period shall be filed with the department using electronic media. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:36035@RTC36035.20232317
  | .readCA_36035 =>
    ["Each licensed firearms dealer, firearms manufacturer, or ammunition vendor subject to the excise tax imposed pursuant to this part shall register for a certificate of registration with the department using electronic media in a form prescribed by the department and shall set forth the name under which the applicant transacts or intends to transact business, the location of their place or places of business, and any other information as the department may require. An application for a certificate of registration shall be authenticated in a form or pursuant to methods as may be prescribed by the department. No fee shall be charged for the application for, or issuance of, the certificate of registration."]
  -- CA:36037@RTC36037.20232317
  | .readCA_36037 =>
    ["If the holder of a certificate of registration fails to comply with any provision of this part or any rule or regulation of the department prescribed and adopted under this part, the department shall provide notice in writing to the holder of the certificate of registration specifying the time and place of hearing and requiring the certificate holder to show cause why their certificate should not be revoked. The notice shall be provided no less than 10 days before the hearing and may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination. The department may, after notice and hearing, revoke a certificate of registration for any such violation or omission, and notify the Department of Justice of the revocation."]
  -- CA:36042@RTC36042.20232317
  | .readCA_36042 =>
    ["This part shall not be construed to preclude or preempt a local ordinance that imposes any additional requirements, fee, or surtax on the sale of firearms, ammunition, or firearm precursor parts. The tax imposed by this part shall be in addition to any other tax or fee imposed by the state, or a city, county, or city and county."]
  -- US:5822
  | .readUS_5822 =>
    ["No person shall make a firearm unless he has (a) filed with the Secretary a written application, in duplicate, to make and register the firearm on the form prescribed by the Secretary; (b) paid any tax payable on the making and such payment is evidenced by the proper stamp affixed to the original application form; (c) identified the firearm to be made in the application form in such manner as the Secretary may by regulations prescribe; (d) identified himself in the application form in such manner as the Secretary may by regulations prescribe, except that, if such person is an individual, the identification must include his fingerprints and his photograph; and (e) obtained the approval of the Secretary to make and register the firearm and the application form shows such approval. Applications shall be denied if the making or possession of the firearm would place the person making the firearm in violation of law."]
  -- US:5843
  | .readUS_5843 =>
    ["Importers, manufacturers, and dealers shall keep such records of, and render such returns in relation to, the importation, manufacture, making, receipt, and sale, or other disposition, of firearms as the Secretary may by regulations prescribe."]
  -- US:5847
  | .readUS_5847 =>
    ["Nothing in this chapter shall be construed as modifying or affecting the requirements of section 38 of the Arms Export Control Act ( 22 U.S.C. 2778 ), as amended, with respect to the manufacture, exportation, and importation of arms, ammunition, and implements of war."]
  -- US:5849
  | .readUS_5849 =>
    ["This chapter may be cited as the “National Firearms Act” and any reference in any other provision of law to the “National Firearms Act” shall be held to refer to the provisions of this chapter."]
  -- CA:24355.5@RTC24355.5.202623635
  | .readCA_24355_5 =>
    ["Section 197 of the Internal Revenue Code, relating to amortization of goodwill and certain other intangibles, shall apply."]
  -- CA:24364@RTC24364.2000862151
  | .readCA_24364 =>
    ["Notwithstanding Article 3 (commencing with Section 24421), all expenditures (other than expenditures for the purchase of land or depreciable property or for the acquisition of circulation through the purchase of any part of the business of another publisher of a newspaper, magazine, or other periodical) to establish, maintain, or increase the circulation of a newspaper, magazine, or other periodical shall be allowed as a deduction. However, the deduction shall not be allowed with respect to the portion of such expenditures as, under regulations prescribed by the Franchise Tax Board, is chargeable to capital account if the taxpayer elects, in accordance with those regulations, to treat that portion as so chargeable. The election, if made, shall be for the total amount of that portion of the expenditures which is so chargeable to capital account, and shall be binding for all subsequent taxable years unless, upon application by the taxpayer, the Franchise Tax Board permits a revocation of the election subject to such conditions as it deems necessary."]
  -- CA:24373@RTC24373.19891352111
  | .readCA_24373 =>
    ["Section 178 of the Internal Revenue Code, relating to the amortization of cost of acquiring a lease, shall apply."]
  -- CA:17057.5@RTC17057.5.199013496.1
  | .readCA_17057_5 =>
    ["It is the intent of the Legislature that the amount of the state low-income housing tax credit allocated to a project pursuant to Section 17058 shall not exceed an amount in addition to the federal tax credit that is necessary for the financial feasibility of the project and its viability throughout the extended use period."]
  -- CA:23610.4@RTC23610.4.1990134919.3
  | .readCA_23610_4 =>
    ["It is the intent of the Legislature that the amount of the state low-income housing tax credit allocated to a project pursuant to Section 23610.5 shall not exceed an amount in addition to the federal tax credit that is necessary for the financial feasibility of the project and its viability throughout the extended use period."]
  -- CA:12004@RTC12004.1941113
  | .readCA_12004 =>
    ["“Marine insurer” means an insurer transacting ocean marine insurance."]
  -- CA:12006@RTC12006.1961740
  | .readCA_12006 =>
    ["“Board” means the State Board of Equalization."]
  -- CA:12007@RTC12007.1961740
  | .readCA_12007 =>
    ["“Commissioner” means the State Insurance Commissioner."]
  -- CA:12008@RTC12008.1961740
  | .readCA_12008 =>
    ["“Controller” means the State Controller."]
  -- CA:12103@RTC12103.1961740
  | .readCA_12103 =>
    ["Except as otherwise provided in Section 12105, the tax shall be computed each year upon the average annual underwriting profit of the insurer from ocean marine insurance during the preceding three calendar years."]
  -- CA:12107@RTC12107.1969736
  | .readCA_12107 =>
    ["Whenever in this part the date, April 1st, is used as the beginning date for the computation of interest, attachment of penalties, or the fixing of periods of limitation, the date, June 15th, shall be substituted in lieu thereof with respect to taxes for ocean marine insurance."]
  -- CA:12203@RTC12203.1961740
  | .readCA_12203 =>
    ["The State Compensation Insurance Fund shall annually pay a tax computed on the same bases, at the same rates, and subject to the same deductions specified in this chapter, as those applicable to private insurers."]
  -- CA:12255@RTC12255.1982327165
  | .readCA_12255 =>
    ["The commissioner, for good cause shown, may extend for not to exceed 10 days the time for making a prepayment. The extension may be granted at any time, provided that a request therefor is filed with the commissioner within or prior to the period for which the extension may be granted. Interest at the rate prescribed by Section 12631 shall be paid for the period of time for which the extension is granted."]
  -- CA:12256@RTC12256.1974311
  | .readCA_12256 =>
    ["All amounts paid under this article, other than penalties and interest, shall be allowed as a credit on the annual tax imposed by Section 28 of Article XIII of the California Constitution and this part."]
  -- CA:12281@RTC12281.19907671
  | .readCA_12281 =>
    ["Annually, on or before April 1, each insurer subject to the imposition of retaliatory exactions shall file, in duplicate, with the Insurance Commissioner, in accordance with regulations promulgated by him or her, a retaliatory tax return in the form prescribed by the Insurance Commissioner. Annually, on or before June 15th, each insurer subject to the imposition of ocean marine taxes shall amend its retaliatory tax return by filing, in duplicate, with the Insurance Commissioner, an amended ocean marine retaliatory tax return in the form prescribed by the Insurance Commissioner."]
  -- CA:12287@RTC12287.19907677
  | .readCA_12287 =>
    ["Except for the retaliatory tax due on ocean marine insurance, the retaliatory tax shall be due and payable on or before April 1 and shall be paid by remittance made payable to the Controller. Any additional retaliatory tax due on account of ocean marine insurance shall be due and payable on or before June 15 and shall be paid by remittance made payable to the Controller. If not paid on or before the due date, the amount of retaliatory tax shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from April 1 (June 15 with respect to any additional ocean marine retaliatory tax) until the date of payment, and there shall be paid in addition to the tax and interest, a penalty of 10 percent of the amount of the retaliatory tax."]
  -- CA:12289@RTC12289.196144
  | .readCA_12289 =>
    ["All provisions of this part not in conflict with the provisions of this chapter shall apply to the assessment, levy, payment, collection and correction of retaliatory taxes, and the rights and remedies of the State and of insurers provided by this part shall apply to retaliatory taxes."]
  -- CA:12306@RTC12306.1965510
  | .readCA_12306 =>
    ["The commissioner, for good cause shown, may extend for not to exceed 30 days the time for filing a tax return or paying any amount required to be paid with the return. The extension may be granted at any time, provided that a request therefor is filed with the commissioner within or prior to the period for which the extension may be granted."]
  -- CA:12414@RTC12414.1961740
  | .readCA_12414 =>
    ["In making an initial assessment the board may offset an overpayment for one calendar year against an underpayment for another calendar year, against penalties, and against any interest on an underpayment."]
  -- CA:12425@RTC12425.1961740
  | .readCA_12425 =>
    ["One or more deficiency assessments may be proposed or made for the amount of tax due for one or for more than one calendar year."]
  -- CA:12426@RTC12426.1961740
  | .readCA_12426 =>
    ["In making a deficiency assessment the board may offset an overpayment for one calendar year against an underpayment for another calendar year, against penalties and against any interest on an underpayment."]
  -- CA:12430@RTC12430.1961740
  | .readCA_12430 =>
    ["The board may decrease or increase the amount of the deficiency assessment before the deficiency assessment becomes final, but the amount may be increased only if a claim for the increase is asserted by the commissioner or the board at or before the hearing."]
  -- CA:12432@RTC12432.1969736
  | .readCA_12432 =>
    ["Except for a notice given pursuant to Section 12430 or 12431, or in the case of fraud or the failure to file a return, every notice of a deficiency assessment shall be given within four years after April 1st of the year following the year for which the amount of tax is assessed or within four years after the return is filed, whichever period expires the later. In the case of failure to file a return the notice shall be given within eight years after April 1st of the year following the year for which the amount of tax is assessed."]
  -- CA:12492@RTC12492.1967818
  | .readCA_12492 =>
    ["Every lien attaches as of 12:01 a.m. on the first day of March of the calendar year in which the tax is levied."]
  -- CA:12633@RTC12633.1961740
  | .readCA_12633 =>
    ["When a deficiency assessment is made on the basis of a proposal submitted by the commissioner pursuant to Section 12423 a penalty of 10 percent of the amount of the deficiency assessment shall be added thereto."]
  -- CA:12634@RTC12634.1961740
  | .readCA_12634 =>
    ["When a deficiency assessment is made on the basis of a proposal submitted by the commissioner pursuant to Section 12422 and any part of the deficiency is due to negligence or intentional disregard of this part or rules and regulation adopted to implement this part but without intent to defraud, a penalty of 10 percent of the amount of the deficiency assessment shall be added thereto."]
  -- CA:12635@RTC12635.1961740
  | .readCA_12635 =>
    ["If any part of a deficiency for which a deficiency assessment is made is due to fraud, a penalty of 25 percent of the amount of the deficiency assessment in addition to any other penalties shall be added thereto."]
  -- CA:12637@RTC12637.1989146
  | .readCA_12637 =>
    ["If the board finds that a person’s failure to make a timely return or payment was due to disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of interest provided for by Sections 12258, 12287, 12307, 12631, and 12632. Any person seeking to be relieved of interest shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:12676@RTC12676.1961740
  | .readCA_12676 =>
    ["At any time within four years after any amount of tax becomes due and payable, and at any time within two years after any deficiency assessment of tax becomes due and payable, the Controller may bring an action in the name of the State in a court of competent jurisdiction in any county or city and county in this State in which the Attorney General has an office to collect the delinquent taxes, together with interest, and penalties."]
  -- CA:12677@RTC12677.1941113
  | .readCA_12677 =>
    ["The provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to an action brought pursuant to this article."]
  -- CA:12678@RTC12678.1941113
  | .readCA_12678 =>
    ["The Attorney General shall prosecute the action."]
  -- CA:12680@RTC12680.19741516
  | .readCA_12680 =>
    ["A writ of attachment may be issued in the action in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:12691@RTC12691.1961740
  | .readCA_12691 =>
    ["The Controller may recover any refund or part thereof which is erroneously made and any credit or part thereof which is erroneously allowed in an action brought in a court of competent jurisdiction in any county or city and county in this State in which the Attorney General has an office. The action shall be brought in the name of the State and the Attorney General shall prosecute the action."]
  -- CA:12832@RTC12832.19831092371
  | .readCA_12832 =>
    ["Every person who attempts or purports to exercise any of the rights, privileges or powers of a suspended domestic insurer or attempts to transact any intrastate business in this state in behalf of a forfeited foreign insurer is guilty of a misdemeanor. Upon conviction he shall be punished by a fine not exceeding two thousand dollars ($2,000), or by imprisonment in a county jail not exceeding one year, or by both such fine and imprisonment."]
  -- CA:12980@RTC12980.1961740
  | .readCA_12980 =>
    ["Failure to file a claim for refund or credit within the time prescribed in this article constitutes a waiver of any demand against the State on account of overpayment."]
  -- CA:12981@RTC12981.1961740
  | .readCA_12981 =>
    ["Within 30 days after disallowing any claim for refund or credit in whole or in part the board shall mail notice of its action to the claimant at its address as it appears in the records of the board."]
  -- CA:12982@RTC12982.1961740
  | .readCA_12982 =>
    ["If the claim for refund or credit is presented to the commissioner he shall forthwith transmit it to the board, together with a statement of any information he may have concerning the subject of the claim."]
  -- CA:12983.5@RTC12983.5.1982327167
  | .readCA_12983_5 =>
    ["If any overpayment of taxes imposed by this part is refunded or credited within 90 days after the due date of the tax for the year for which the overpayment was made, no interest shall be allowed on that overpayment."]
  -- CA:13105@RTC13105.1961740
  | .readCA_13105 =>
    ["Failure to bring a suit or an action within the time specified constitutes a waiver of all demands against the State on account of an alleged overpayment."]
  -- CA:13107@RTC13107.1984102029
  | .readCA_13107 =>
    ["In any judgment, interest shall be allowed, subject to the same limitations as are prescribed by Section 12984, at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the Controller."]
  -- CA:13153@RTC13153.2006538621
  | .readCA_13153 =>
    ["On or before April 1, the State Compensation Insurance Fund shall pay into the State Treasury to the credit of the Insurance Tax Fund the sum required under Section 12203."]
  -- CA:13170@RTC13170.19826841
  | .readCA_13170 =>
    ["The board, the Insurance Commissioner, and the Controller may each prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part for which the agency has a constitutional or statutory responsibility. Each agency may prescribe the extent to which any rule and regulation it has adopted shall be applied without retroactive effect."]
  -- CA:13221@RTC13221.1994146201
  | .readCA_13221 =>
    ["In the event that a person subject to tax is delinquent in the payment of any amount due under this part, and that person also has an amount imposed and due and payable under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), any amounts collected by the Franchise Tax Board shall be applied first to the payment of those taxes, additions to tax, penalties, interest, fees, or other amounts imposed and due and payable under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001)."]
  -- US:4374
  | .readUS_4374 =>
    ["The tax imposed by this chapter shall be paid, on the basis of a return, by any person who makes, signs, issues, or sells any of the documents and instruments subject to the tax, or for whose use or benefit the same are made, signed, issued, or sold. The United States or any agency or instrumentality thereof shall not be liable for the tax."]
  -- CA:12205@RTC12205.199312221
  | .readCA_12205 =>
    ["It is the intent of the Legislature that the amount of the state low-income housing tax credit allocated to a project pursuant to Section 12206 shall not exceed an amount in addition to the federal tax credit that is necessary for the financial feasibility of the project and its viability throughout the extended use period."]
  -- CA:17230@RTC17230.198348829
  | .readCA_17230 =>
    ["Payments made to the California Housing Finance Agency by the borrower pursuant to Section 52514 of the Health and Safety Code shall be considered payments of interest for purposes of Section 163 of the Internal Revenue Code."]
  -- US:6688
  | .readUS_6688 =>
    ["In addition to any criminal penalty provided by law, any person described in section 7654(a) who is required under section 937(c) or by regulations prescribed under section 7654 to furnish information and who fails to comply with such requirement at the time prescribed by such regulations unless it is shown that such failure is due to reasonable cause and not to willful neglect, shall pay (upon notice and demand by the Secretary and in the same manner as tax) a penalty of $1,000 for each such failure."]
  -- CA:6006.1@RTC6006.1.19652
  | .readCA_6006_1 =>
    ["The granting of possession of tangible personal property by a lessor to a lessee, or to another person at the direction of the lessee, is a continuing sale in this state by the lessor for the duration of the lease as respects any period of time the leased property is situated in this state, irrespective of the time or place of delivery of the property to the lessee or such other person."]
  -- CA:6010.1@RTC6010.1.19652
  | .readCA_6010_1 =>
    ["The possession of tangible personal property by a lessee, or by another person at the direction of the lessee, is a continuing purchase for use in this state by the lessee as respects any period of time the leased property is situated in this state, irrespective of the time or place of delivery of the property to the lessee or such other person."]
  -- CA:6367@RTC6367.20008616.4
  | .readCA_6367 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from occasional sales of tangible personal property and the storage, use, or other consumption in this state of tangible personal property, the transfer of which to the purchaser is an occasional sale. This exemption does not apply to the gross receipts from the sale of, or to the storage, use, or other consumption in this state of, a mobilehome or commercial coach required to be annually registered under the Health and Safety Code, a vessel or aircraft, as defined in Article 1 (commencing with Section 6271) of Chapter 3.5 of this part, or a vehicle required to be registered under the Vehicle Code or a vehicle required to be identified under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code. This section shall not preclude the exemption afforded under Section 6281."]
  -- CA:6390@RTC6390.19652
  | .readCA_6390 =>
    ["There are exempted from the computation of the amount of the sales tax the rentals payable under a lease of tangible personal property (a) when such rentals are required to be included in the measure of the use tax or (b) when such property is situated outside this state."]
  -- CA:13401@RTC13401.1982153515
  | .readCA_13401 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern construction of this part."]
  -- CA:13403@RTC13403.1982153515
  | .readCA_13403 =>
    ["“Personal representative” means the personal representative of the decedent or, if there is no personal representative appointed, qualified and acting within this state, any person who is in actual or constructive possession of any property included in the gross estate of the decedent."]
  -- CA:13404@RTC13404.20003634
  | .readCA_13404 =>
    ["“Transfer” means the inclusion of any property or other interest included in the gross estate of a decedent."]
  -- CA:13405@RTC13405.20003635
  | .readCA_13405 =>
    ["“Decedent” or “transferor” means any person whose death gives rise to a transfer."]
  -- CA:13406@RTC13406.1982153515
  | .readCA_13406 =>
    ["“Transferee” means any person to whom a transfer is made, and includes any legatee, devisee, heir, next of kin, grantee, donee, vendee, assignee, successor, survivor, or beneficiary."]
  -- CA:13407@RTC13407.1982153515
  | .readCA_13407 =>
    ["“Resident” or “resident decedent” means a decedent who was domiciled in California at his or her death."]
  -- CA:13408@RTC13408.1982153515
  | .readCA_13408 =>
    ["“Nonresident” or “nonresident decedent” means a decedent who was domiciled outside of California at his or her death."]
  -- CA:13409@RTC13409.1982153515
  | .readCA_13409 =>
    ["“Gross estate” means “gross estate” as defined in Section 2031 of the United States Internal Revenue Code of 1954, as amended or renumbered."]
  -- CA:13410@RTC13410.1982153515
  | .readCA_13410 =>
    ["“Taxable estate” means the “taxable estate” as defined in Section 2051 of the United States Internal Revenue Code of 1954, as amended or renumbered."]
  -- CA:13503@RTC13503.1982153515
  | .readCA_13503 =>
    ["If the personal representative files an amended federal estate tax return, he or she shall immediately file with the Controller an amended return with a true copy of the amended federal estate tax return. If the personal representative is required to pay an additional tax under this part pursuant to the amended return, he or she shall pay that additional tax, together with any interest as provided in Section 13550 at the same time the amended return is filed."]
  -- CA:13504@RTC13504.1982153515
  | .readCA_13504 =>
    ["Upon final determination of the federal estate tax due, the personal representative shall, within 60 days after that determination, give written notice of it to the Controller. If any additional tax is due under this part by reason of this determination, the personal representative shall pay the same, together with interest as provided in Section 13550, at the same time he or she files the notice."]
  -- CA:13510@RTC13510.1982153515
  | .readCA_13510 =>
    ["If the return provided for in Section 13501 is not filed within the time period specified therein or the extension specified in Section 13502, then the personal representative shall pay, in addition to the interest provided in Section 13550, a penalty equal to 5 percent of the tax due pursuant to this part, as finally determined, for each month, or portion thereof, during which that failure to file continues, not exceeding 25 percent in the aggregate, unless it is shown that such failure is due to reasonable cause. If a similar penalty for failure to timely file the federal estate tax return is waived, that waiver shall be deemed to constitute reasonable cause for purposes of this section."]
  -- CA:13518@RTC13518.1982153515
  | .readCA_13518 =>
    ["In any case in which a deficiency has been determined in an erroneous amount, the Controller may, within three years after the erroneous determination was made, set aside the determination or issue an amended determination in the correct amount."]
  -- CA:13519@RTC13519.1982153515
  | .readCA_13519 =>
    ["The Controller shall give notice of the deficiency determined, together with any penalty for failure to file a return, by personal service or by mail to the person filing the return at the address stated in the return, or, if no return is filed, to the person liable for the tax. Copies of the notice of deficiency may in like manner be given to such other persons as the Controller deems advisable."]
  -- CA:13520@RTC13520.1982153515
  | .readCA_13520 =>
    ["In any case in which it is claimed that a deficiency has been determined in an erroneous amount, any person who is liable for the tax may, within three years after the determination was made, bring an action against the state in the superior court having jurisdiction to have the tax modified in whole or in part."]
  -- CA:13532@RTC13532.1982153515
  | .readCA_13532 =>
    ["The tax imposed by this part is delinquent at the expiration of nine months from the date on which it becomes due and payable, if not paid within that time."]
  -- CA:13551@RTC13551.20032211
  | .readCA_13551 =>
    ["Every payment on the tax imposed by this part is applied, first, to any interest due on the tax, secondly, to any penalty imposed by this part, and then, if there is any balance, to the tax itself."]
  -- CA:13555@RTC13555.1982153515
  | .readCA_13555 =>
    ["If any personal representative fails to pay any tax imposed by this part for which he or she is liable prior to the delinquent date of the tax, he or she shall, on motion of the Controller, in his or her discretion, be required by the superior court having jurisdiction to execute a bond to the people of the State of California in a penalty of twice the amount of the tax with those sureties as the court may approve, conditioned for the payment of the tax, plus interest on the tax at the rate of 12 percent per annum commencing on the date that tax became delinquent, within a certain time to be fixed by the court and specified in the bond."]
  -- CA:13557@RTC13557.1982153515
  | .readCA_13557 =>
    ["If the bond is not filed within 20 days after the date of the filing of the order requiring it, the letters of the personal representative affected shall be revoked upon motion of the Controller."]
  -- CA:13617@RTC13617.1982153515
  | .readCA_13617 =>
    ["The fees, commissions, and expenses are obligations of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any manner provided in this part for the collection of the tax."]
  -- CA:13621@RTC13621.1982153515
  | .readCA_13621 =>
    ["The writ shall be executed against any property of the person liable for payment of the tax, or against any property subject to the lien of the tax."]
  -- CA:13681@RTC13681.1982153515
  | .readCA_13681 =>
    ["In any proceeding for the enforcement of the estate tax a certificate by the Controller showing the amount due is prima facie evidence of the imposition of the tax, of the fact that it is due, and of compliance by the Controller with all the provisions of this part in relation to the computation and determination of the tax."]
  -- CA:13682@RTC13682.1982153515
  | .readCA_13682 =>
    ["No injunction, writ of mandate, or other legal or equitable process shall ever issue in any suit, action, or proceeding in any court against this state or any officer of this state to prevent or enjoin the collection of any tax imposed by this part."]
  -- CA:13684@RTC13684.1982153515
  | .readCA_13684 =>
    ["The remedies of the state for the enforcement of the tax imposed by this part are cumulative, and no action taken by the Controller or any other state official constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made by this part."]
  -- CA:13801@RTC13801.1982153515
  | .readCA_13801 =>
    ["The Controller may compromise with the personal representative the tax, including interest and penalty thereon, payable on the estate of any decedent who it is claimed was not a resident of this state at the time of his or her death."]
  -- CA:13810.1@RTC13810.1.1982153515
  | .readCA_13810_1 =>
    ["As used in this article, “state” means any state, territory, or possession of the United States, and the District of Columbia."]
  -- CA:13810.4@RTC13810.4.1982153515
  | .readCA_13810_4 =>
    ["This article shall apply to estates of decedents dying before or after its enactment."]
  -- CA:13820.10@RTC13820.10.1982153515
  | .readCA_13820_10 =>
    ["As used in this article, the word “state” means any state, territory, or possession of the United States, and the District of Columbia."]
  -- CA:13820.13@RTC13820.13.1982153515
  | .readCA_13820_13 =>
    ["This article shall apply to estates of decedents dying before or after its enactment."]
  -- CA:13820.1@RTC13820.1.1982153515
  | .readCA_13820_1 =>
    ["The board shall hold hearings at such times and places as it may determine, upon reasonable notice to the parties to the agreement, all of whom shall be entitled to be heard, to present evidence and to examine and cross-examine witnesses."]
  -- CA:13820.2@RTC13820.2.1982153515
  | .readCA_13820_2 =>
    ["The board shall have power to administer oaths, take testimony, subpoena and require the attendance of witnesses and the production of books, papers and documents, and issue commissions to take testimony. Subpoenas may be signed by any member of the board. In case of failure to obey a subpoena, any judge of a court of record of this state, upon application by the board, may make an order requiring compliance with the subpoena, and the court may punish failure to obey the order as a contempt."]
  -- CA:13820.3@RTC13820.3.1982153515
  | .readCA_13820_3 =>
    ["The board shall, by majority vote, determine the domicile of the decedent at the time of his or her death. This determination shall be final for purposes of imposing and collecting death taxes but for no other purpose."]
  -- CA:13820.4@RTC13820.4.1982153515
  | .readCA_13820_4 =>
    ["Except as provided in Section 13820.2 in respect of the issuance of subpoenas, all questions arising in the course of the proceeding shall be determined by majority vote of the board."]
  -- CA:13820.5@RTC13820.5.1982153515
  | .readCA_13820_5 =>
    ["The Controller, the board, or the executor or administrator shall file the determination of the board as to domicile, the record of the board’s proceedings, and the agreement, or a duplicate, made pursuant to Section 13820, with the authority having jurisdiction to determine the death taxes in the state determined to be the domicile and shall file copies of all such documents with the authorities that would have been empowered to determine the death taxes in each of the other states involved."]
  -- CA:13820.6@RTC13820.6.1982153515
  | .readCA_13820_6 =>
    ["In any case where it is determined by the board that the decedent died domiciled in this state, interest, if otherwise imposed by law, for nonpayment of death taxes between the date of the agreement and of filing of the determination of the board as to domicile, shall not exceed 10 percent per annum."]
  -- CA:13820.8@RTC13820.8.1982153515
  | .readCA_13820_8 =>
    ["The compensation and expenses of the members of the board and its employees may be agreed upon among those members and the executor or administrator and if they cannot agree shall be fixed by the superior court of the state determined by the board to be the domicile of the decedent. The amounts so agreed upon or fixed shall be deemed an administration expense and shall be payable by the executor or administrator."]
  -- CA:13830.10@RTC13830.10.1982153515
  | .readCA_13830_10 =>
    ["The determination of the board and the record of its proceedings shall be filed with the authority having jurisdiction to assess the death tax in the state determined to be the domicile of the decedent and with the authorities which would have had jurisdiction to assess the death tax in each of the other states involved if the decedent had been found to be domiciled therein."]
  -- CA:13830.11@RTC13830.11.1982153515
  | .readCA_13830_11 =>
    ["Notwithstanding the commencement of a legal action for determination of domicile within this state or the commencement of an arbitration proceeding, as provided in Section 13830.3, the Controller may in any case enter into a written agreement with the other taxing officials involved and with the executors to accept a certain sum in full payment of any death tax, together with interest and penalties, that may be due this state; provided, this agreement fixes the amount to be paid the other states involved in the dispute, at any time before that proceeding is concluded. Upon the filing of this agreement with the authority which would have jurisdiction to assess the death tax of this state, if the decedent died domiciled in this state, an assessment shall be made as provided in that agreement, and this assessment finally and conclusively fixes the amount of death tax due this state. If the aggregate amount payable under that agreement or under an agreement made in accordance with the provisions of Section 13830.2 to the states involved is less than the minimum credit allowable to the estate against the United States estate tax imposed with respect thereto, the executor forthwith shall also pay to this state the same percentage of the difference between that aggregate amount and the amount of that credit as the amount payable to this state under that agreement bears to that aggregate amount."]
  -- CA:13830.12@RTC13830.12.1982153515
  | .readCA_13830_12 =>
    ["When in any case the board of arbitration determines that a decedent dies domiciled in this state, the total amount of interest and penalties for nonpayment of the tax, between the date of the election and the final determination of the board, shall not exceed 12 percent of the amount of the taxes per annum."]
  -- CA:13830.2@RTC13830.2.1982153515
  | .readCA_13830_2 =>
    ["In any case in which an election is made and not rejected the Controller may enter into a written agreement with the other taxing officials involved and with the executors to accept a certain sum in full payment of any death taxes, together with interest and penalties, that may be due this state; provided, this agreement fixes the amount to be paid the other states involved in the dispute."]
  -- CA:13830.5@RTC13830.5.1982153515
  | .readCA_13830_5 =>
    ["The board shall hold hearings at such places as are deemed necessary, upon reasonable notice to the executors, ancillary administrators, all other interested persons, and to the taxing officials of the states involved, all of whom are entitled to be heard."]
  -- CA:13830.6@RTC13830.6.1982153515
  | .readCA_13830_6 =>
    ["The board may administer oaths, take testimony, subpoena witnesses and require their attendance, require the production of books, papers and documents, and issue commissions to take testimony. Subpoenas may be issued by any member of the board. Failure to obey a subpoena may be punished by any court of record in the same manner as if the subpoena had been issued by that court."]
  -- CA:13830.9@RTC13830.9.1982153515
  | .readCA_13830_9 =>
    ["The reasonable compensation and expenses of the members of the board and its employees shall be agreed upon among those members, the taxing officials involved, and the executors. If an agreement cannot be reached, compensation and expenses shall be determined by those taxing officials; and, if they cannot agree, by the appropriate probate court of the state determined to be the domicile. That amount shall be borne by the estate and shall be deemed an administration expense."]
  -- CA:14010@RTC14010.1982153515
  | .readCA_14010 =>
    ["Except as otherwise provided in this part, the provisions of the Code of Civil Procedure relative to judgments, new trials, appeals, attachments, and execution of judgments, so far as applicable, govern all proceedings under this part."]
  -- CA:14011@RTC14011.1982153515
  | .readCA_14011 =>
    ["Nothing in this article precludes the state from any relief provided for in this part which may be inconsistent with the provisions of the Code of Civil Procedure."]
  -- CA:14012@RTC14012.1982153515
  | .readCA_14012 =>
    ["The provisions of the Code of Civil Procedure relative to the time of commencing civil actions do not apply to any action or proceeding under this part to levy, appraise, assess, determine, or enforce the collection of any tax, interest, or penalty imposed by this part."]
  -- CA:14013@RTC14013.1982153515
  | .readCA_14013 =>
    ["No fee shall be charged the Controller for filing, recording, or certifying any petition, lis pendens, decree, or order for taking any oath or acknowledgement, in any proceedings under this part; nor shall any undertaking be required from the Controller or the state in any such proceeding."]
  -- CA:14204@RTC14204.1982153515
  | .readCA_14204 =>
    ["On the filing by the Controller of a petition asking the court to do so, the superior court of the county in which a hearing is held may compel compliance with any subpoena issued by the Controller."]
  -- CA:14205@RTC14205.1982153515
  | .readCA_14205 =>
    ["The Controller may examine and take the testimony under oath of any person appearing before him or her concerning the determination of any tax due under this part."]
  -- CA:14206@RTC14206.1982153515
  | .readCA_14206 =>
    ["Any person compelled to attend a hearing before the Controller is entitled to fees for attendance in an amount to be determined by the Controller, and to his or her expenses of attendance. The fees and expenses are a part of the cost of administering this part."]
  -- CA:14252@RTC14252.1982153515
  | .readCA_14252 =>
    ["The Controller may allow any local, state, or federal official charged with the administration of any tax law to examine his or her estate tax records under those rules and regulations as he or she may prescribe."]
  -- CA:14301@RTC14301.1982153515
  | .readCA_14301 =>
    ["All taxes and other money collected under this part and received by the Treasurer shall be deposited in the State Treasury to the credit of the Estate Tax Fund, which fund is hereby created."]
  -- CA:16703@RTC16703.19771079
  | .readCA_16703 =>
    ["“Original transferor” means any grantor, donor, trustor or testator who by grant, gift, trust or will makes a transfer of real or personal property that results in a federal generation skipping transfer tax under applicable provisions of the Internal Revenue Code."]
  -- CA:16704@RTC16704.198711383
  | .readCA_16704 =>
    ["“Federal generation-skipping transfer tax” means the tax imposed by Chapter 13 of Subtitle B of the Internal Revenue Code of 1986, as amended."]
  -- CA:16722@RTC16722.19771079
  | .readCA_16722 =>
    ["If, after the filing of a duplicate return, the federal authorities shall increase or decrease the amount of the federal generation skipping transfer tax, an amended return shall be filed with the State Controller showing all changes made in the original return and the amount of increase or decrease in the federal generation skipping transfer tax."]
  -- CA:16732@RTC16732.19771079
  | .readCA_16732 =>
    ["In any case in which a deficiency has been determined in an erroneous amount, the Controller may, within three years after the erroneous determination was made, set aside the determination or issue an amended determination in the correct amount."]
end TaxLaw.SectionDecisionsEnactHistoricalLeviesLaw
