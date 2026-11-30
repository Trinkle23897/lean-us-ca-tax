import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Law
open Lean

inductive Code where
  | watersCA46027
  | tankerCA46028
  | vesselCA46029
  | debtCA46053
  | recordsCA46602
  | powerCA46603
  | treasurerCA46651
  | drawCA46652
  | recordsSanctionCA46702
  | generalCA46704
  | felonyCA46705
  | previousCA50105
  | auditCA50153
  | drawCA50158
  | successorCA50160
  | unchangedCA50161
  | publicAgencyCA41006
  | purchaseCA41007_4
  | monthCA41008
  | stateLineCA41010
  | publicPhoneCA41012
  | constitutionalCA41027
  | notifyCA41032
  | jointCA41045
  | pendingCA41049
  | retainCA41129
  | auditCA41130
  | accessCA41131
  | trustCA41136_1
  | reimburseCA41137_1
  | firstFiscalCA41139
  | reimburseCA41141
  | noAppropriationCA41142
  | registerCA42103_2
  | annualCA42109
  | sunsetCA42111
  | correctCA11426
  | objectionCA11427
  | recordCA11428
  | payMoreCA11429
  | privateCarsCA11430
  | accompanyCA30184
  | electronicCA30186
  | consumerCA30187
  | electronicCA30188
  | taxAtOnceCA30210
  | liquorCA32251
  | alternativesCA32251_5
  | harvestCA38402
  | accompanyCA38403
  | alternativesCA38404
  | billCA40052
  | contentsCA40062
  | prescribeCA40063
  | accompanyCA40064
  | supplierDeadlineCA41051
  | alternativesCA41052_1
  | accompanyCA41053
  | payableCA41055
  | recordsCA41056
  | leadCA43152_14
  | closingCA43160
  | alternativesCA46152
  | oilReportCA46154_1
  | quarterlyCA50109
  | alternativesCA50110
  | authenticateCA55040
  | alternativesCA55041_1
  | monthlySupplierCA60201
  | floorReturnCA60201_4
  | busCA60205
  | trainOrHighwayCA60206
  | unlicensedDieselCA60360
  | actionCA60363
  | monthlySupplierCA7651
  | floorReturnCA7653_1
  | floorReturnCA7653_2
  | actionCA7729
  | vendorCreditCA8751_5
  | accompanyCA8753
  | alternativesCA8755
  | booksUS4102
  | leviableCategoryUS4181
  | handicraftUS4225
  | continuingProhibitionsUS4422
  | additionalChecksUS4423
  | partnershipUS4902
  | secondLocationUS4903
  | statePenaltyUS4906
  | federalServiceUS4907
  | cumulativeCA34021
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .watersCA46027 => "46027"
  | .tankerCA46028 => "46028"
  | .vesselCA46029 => "46029"
  | .debtCA46053 => "46053"
  | .recordsCA46602 => "46602"
  | .powerCA46603 => "46603"
  | .treasurerCA46651 => "46651"
  | .drawCA46652 => "46652"
  | .recordsSanctionCA46702 => "46702"
  | .generalCA46704 => "46704"
  | .felonyCA46705 => "46705"
  | .previousCA50105 => "50105"
  | .auditCA50153 => "50153"
  | .drawCA50158 => "50158"
  | .successorCA50160 => "50160"
  | .unchangedCA50161 => "50161"
  | .publicAgencyCA41006 => "41006"
  | .purchaseCA41007_4 => "41007.4"
  | .monthCA41008 => "41008"
  | .stateLineCA41010 => "41010"
  | .publicPhoneCA41012 => "41012"
  | .constitutionalCA41027 => "41027"
  | .notifyCA41032 => "41032"
  | .jointCA41045 => "41045"
  | .pendingCA41049 => "41049"
  | .retainCA41129 => "41129"
  | .auditCA41130 => "41130"
  | .accessCA41131 => "41131"
  | .trustCA41136_1 => "41136.1"
  | .reimburseCA41137_1 => "41137.1"
  | .firstFiscalCA41139 => "41139"
  | .reimburseCA41141 => "41141"
  | .noAppropriationCA41142 => "41142"
  | .registerCA42103_2 => "42103.2"
  | .annualCA42109 => "42109"
  | .sunsetCA42111 => "42111"
  | .correctCA11426 => "11426"
  | .objectionCA11427 => "11427"
  | .recordCA11428 => "11428"
  | .payMoreCA11429 => "11429"
  | .privateCarsCA11430 => "11430"
  | .accompanyCA30184 => "30184"
  | .electronicCA30186 => "30186"
  | .consumerCA30187 => "30187"
  | .electronicCA30188 => "30188"
  | .taxAtOnceCA30210 => "30210"
  | .liquorCA32251 => "32251"
  | .alternativesCA32251_5 => "32251.5"
  | .harvestCA38402 => "38402"
  | .accompanyCA38403 => "38403"
  | .alternativesCA38404 => "38404"
  | .billCA40052 => "40052"
  | .contentsCA40062 => "40062"
  | .prescribeCA40063 => "40063"
  | .accompanyCA40064 => "40064"
  | .supplierDeadlineCA41051 => "41051"
  | .alternativesCA41052_1 => "41052.1"
  | .accompanyCA41053 => "41053"
  | .payableCA41055 => "41055"
  | .recordsCA41056 => "41056"
  | .leadCA43152_14 => "43152.14"
  | .closingCA43160 => "43160"
  | .alternativesCA46152 => "46152"
  | .oilReportCA46154_1 => "46154.1"
  | .quarterlyCA50109 => "50109"
  | .alternativesCA50110 => "50110"
  | .authenticateCA55040 => "55040"
  | .alternativesCA55041_1 => "55041.1"
  | .monthlySupplierCA60201 => "60201"
  | .floorReturnCA60201_4 => "60201.4"
  | .busCA60205 => "60205"
  | .trainOrHighwayCA60206 => "60206"
  | .unlicensedDieselCA60360 => "60360"
  | .actionCA60363 => "60363"
  | .monthlySupplierCA7651 => "7651"
  | .floorReturnCA7653_1 => "7653.1"
  | .floorReturnCA7653_2 => "7653.2"
  | .actionCA7729 => "7729"
  | .vendorCreditCA8751_5 => "8751.5"
  | .accompanyCA8753 => "8753"
  | .alternativesCA8755 => "8755"
  | .booksUS4102 => "US:4102"
  | .leviableCategoryUS4181 => "US:4181"
  | .handicraftUS4225 => "US:4225"
  | .continuingProhibitionsUS4422 => "US:4422"
  | .additionalChecksUS4423 => "US:4423"
  | .partnershipUS4902 => "US:4902"
  | .secondLocationUS4903 => "US:4903"
  | .statePenaltyUS4906 => "US:4906"
  | .federalServiceUS4907 => "US:4907"
  | .cumulativeCA34021 => "34021"

def Code.words : Code → List String
  -- CA:46027@RTC46027.201435177
  | .watersCA46027 =>
    ["“State waters” or “waters of the state” means any surface water, including saline waters, marine waters, and freshwaters, within the boundaries of the state but does not include groundwater."]
  -- CA:46028@RTC46028.202111592
  | .tankerCA46028 =>
    ["“Tanker” means a self-propelled waterborne vessel, constructed or adapted for the carriage of oil in bulk or in commercial quantities as cargo."]
  -- CA:46029@RTC46029.19913006
  | .vesselCA46029 =>
    ["“Vessel” means a tanker or barge as defined in this chapter."]
  -- CA:46053@RTC46053.202111593
  | .debtCA46053 =>
    ["Any fees collected from an owner of crude oil, petroleum products, or renewable fuel pursuant to Section 46051 or 46052 that have not been remitted to the California Department of Tax and Fee Administration shall be deemed a debt owed to the State of California by the person required to collect and remit fees."]
  -- CA:46602@RTC46602.19913006
  | .recordsCA46602 =>
    ["Every feepayer shall keep such records, receipts, invoices, and other pertinent papers in such form as the board may require."]
  -- CA:46603@RTC46603.19913006
  | .powerCA46603 =>
    ["The board may make such examinations of the books and records of any feepayer as it may determine to be necessary in carrying out this part."]
  -- CA:46651@RTC46651.19913006
  | .treasurerCA46651 =>
    ["All fees, interest, and penalties imposed and all amounts of fee required to be paid to the state pursuant to Sections 46051 and 46052 shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Oil Spill Prevention and Administration Fund or the Oil Spill Response Trust Fund."]
  -- CA:46652@RTC46652.19913006
  | .drawCA46652 =>
    ["The money in the Oil Spill Prevention and Administration Fund and the Oil Spill Response Trust Fund shall, upon order of the Controller, be drawn therefrom for refunds under this part."]
  -- CA:46702@RTC46702.19913006
  | .recordsSanctionCA46702 =>
    ["Any person who knowingly or willfully files a false return with the board, and any person who refuses to permit the board or any of its representatives to make any inspection or examination for which provision is made in this part, or who fails to keep records as prescribed by the board, or who fails to preserve those records for the inspection of the board for such time as the board determines to be necessary, or who alters, cancels, or obliterates entries in the records for the purpose of falsifying the records is guilty of a misdemeanor and shall be punished by a fine of not less than one hundred dollars ($100) nor more than one thousand dollars ($1,000), or by imprisonment in the county jail for not less than one month nor more than six months, or by both that fine and imprisonment in the discretion of the court, together with costs of investigation and prosecution."]
  -- CA:46704@RTC46704.19913006
  | .generalCA46704 =>
    ["Every person convicted for a violation of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of not more than one thousand dollars ($1,000) or by imprisonment in the county jail for not more than six months, or by both that fine and imprisonment in the discretion of the court, together with costs of investigation and prosecution."]
  -- CA:46705@RTC46705.201115589
  | .felonyCA46705 =>
    ["Every person convicted of a felony for a violation of this part for which another punishment is not specifically provided for in this part shall be punished by a fine of not more than five thousand dollars ($5,000), by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment in the discretion of the court, together with the cost of investigation and prosecution."]
  -- CA:50105@RTC50105.198914426
  | .previousCA50105 =>
    ["Any action or proceeding commenced before this part takes effect, or any right accrued, is not affected by this part, but these actions or proceedings shall conform to this part as far as possible."]
  -- CA:50153@RTC50153.1994122311
  | .auditCA50153 =>
    ["The board may examine the books and records of any feepayer, or the books and records of any person who is not a feepayer but operates an underground storage tank in a manner that may result in a fee liability being assessed against a feepayer, as it may determine to be necessary in carrying out this part."]
  -- CA:50158@RTC50158.198914426
  | .drawCA50158 =>
    ["The money in the fund shall, upon order of the Controller, be drawn therefrom for refunds under this part."]
  -- CA:50160@RTC50160.1990136672
  | .successorCA50160 =>
    ["A fee payer’s successors, receivers, trustees, executors, administrators, assignees, or guarantors, if directly interested, may be given information regarding the determination of any unpaid fee or the amount of fees, interest, or penalties required to be collected or assessed."]
  -- CA:50161@RTC50161.199762018
  | .unchangedCA50161 =>
    ["Except as provided in subdivisions (b) and (c) of Section 50159 and Section 50162, this chapter does not limit or increase public access to information on any aspect of petroleum contained in underground storage tanks made available pursuant to any other state or local law, regulation, or ordinance."]
  -- CA:41006@RTC41006.1976443
  | .publicAgencyCA41006 =>
    ["“Public agency” means this state, and any city, county, city and county, municipal corporation, public district, or public authority located in whole or in part within this state which provides or has authority to provide firefighting, police, ambulance, medical, or other emergency services."]
  -- CA:41007.4@RTC41007.4.2019548
  | .purchaseCA41007_4 =>
    ["“Purchase” means any transfer of title or possession, exchange, or barter, conditional or otherwise."]
  -- CA:41008@RTC41008.1976443
  | .monthCA41008 =>
    ["As used in this part, “month” shall mean a calendar month."]
  -- CA:41010@RTC41010.202143243
  | .stateLineCA41010 =>
    ["“Access line in this state” means a telephone line, as defined in Section 233 of the Public Utilities Code, associated with a billing address located in California."]
  -- CA:41012@RTC41012.1976443
  | .publicPhoneCA41012 =>
    ["“Public telephone” means any coin-operated telephone provided by the serving telephone company accessible to the public."]
  -- CA:41027@RTC41027.202143256
  | .constitutionalCA41027 =>
    ["Nothing in this part shall be construed as imposing a surcharge upon access lines or on the purchase of prepaid mobile telephony services if imposition of that surcharge would be in violation of the Constitution of the United States, the United States Code, or the laws of the state."]
  -- CA:41032@RTC41032.202274719
  | .notifyCA41032 =>
    ["Immediately upon notification by the Office of Emergency Services, the department shall notify every service supplier and seller registered with it of the new amounts by a means determined by the department that may include, but is not limited to, mail, electronic mail, or internet website postings."]
  -- CA:41045@RTC41045.202143263
  | .jointCA41045 =>
    ["The surcharges imposed by this part, other than the surcharge imposed pursuant to Section 41028, shall be collected insofar as practicable at the same time as, and along with, the charges made in accordance with regular billing practice of the service supplier."]
  -- CA:41049@RTC41049.202143264
  | .pendingCA41049 =>
    ["If an exemption is claimed by reason of the provisions of this part, and the service supplier or seller questions the validity of the claimed exemption, either the service supplier, seller, or the service user may request the department to issue a ruling as to the validity of the claimed exemption, accompanying the request with a statement showing the facts and basis for the claim. The department shall issue its ruling within 30 days of receipt of the request. Pending issuance of the ruling, the service supplier or seller shall not be obligated to collect the surcharge from the claimant."]
  -- CA:41129@RTC41129.20195435
  | .retainCA41129 =>
    ["Every service supplier or seller in this state shall keep such records pertaining thereto in such form as the department may require."]
  -- CA:41130@RTC41130.20195436
  | .auditCA41130 =>
    ["Upon proper notification to the service supplier or seller, the department or its authorized representative shall have the right to inspect and audit all records and returns of the service supplier or seller at all reasonable times."]
  -- CA:41131@RTC41131.2021432129
  | .accessCA41131 =>
    ["The department shall have full access to records of the Public Utilities Commission, and any political subdivision or public agency of this state that regulates, operates, or owns a public utility, which pertain to the furnishing of telephone communication services in this state."]
  -- CA:41136.1@RTC41136.1.20132882
  | .trustCA41136_1 =>
    ["For each fiscal year, moneys in the State Emergency Telephone Number Account not appropriated for a purpose specified in Section 41136 shall be held in trust for future appropriation for upcoming, planned “911” emergency telephone number projects that have been approved by the Office of Emergency Services, even if the projects have not yet commenced."]
  -- CA:41137.1@RTC41137.1.20132884
  | .reimburseCA41137_1 =>
    ["The Office of Emergency Services shall pay, from funds appropriated from the State Emergency Telephone Number Account by the Legislature, as provided in Section 41138, claims submitted by local agencies for approved incremental costs and for the cost of preparation of final plans submitted to the Office of Emergency Services for approval on or before October 1, 1978, as provided in Section 53115 of the Government Code."]
  -- CA:41139@RTC41139.20132886
  | .firstFiscalCA41139 =>
    ["From funds appropriated by the Legislature from the Emergency Telephone Number Account, the Office of Emergency Services shall begin paying bills as provided in Sections 41137, 41137.1, and 41138 in the 1977–78 fiscal year for plans submitted by local agencies by July 1, 1976, to the Office of Emergency Services which the Office of Emergency Services has approved."]
  -- CA:41141@RTC41141.20132888
  | .reimburseCA41141 =>
    ["Claims for reimbursement shall be submitted by local agencies to the Office of Emergency Services, which shall determine payment eligibility and shall reduce the claim for charges that exceed the approved incremental costs, approved contract amounts, or the established tariff rates for costs. No claim shall be paid until funds are appropriated by the Legislature."]
  -- CA:41142@RTC41142.20132889
  | .noAppropriationCA41142 =>
    ["Notwithstanding any other provision of this article, if the Legislature fails to appropriate an amount sufficient to pay bills submitted to the Office of Emergency Services by service suppliers or communications equipment companies for the installation and ongoing communications services supplied local agencies in connection with the “911” emergency telephone number system, and to pay claims of local agencies which, prior to the effective date of this part, paid amounts to service suppliers or communications equipment companies for the installation and ongoing expenses in connection with the “911” emergency telephone number system, the obligation of service suppliers and local agencies to provide “911” emergency telephone service shall terminate and service shall not again be required until the Legislature has appropriated an amount sufficient to pay those bills or claims. This part shall not preclude local agencies from purchasing or acquiring any communication equipment from companies other than the telephone service suppliers."]
  -- CA:42103.2@RTC42103.2.202017910
  | .registerCA42103_2 =>
    ["Every seller, except a seller that is not required to collect the local charges pursuant to Section 42101.7, shall register with the department. Nothing in this section prevents a seller from registering with the department on a voluntary basis to collect and remit the charges even if the seller meets the de minimis sales threshold provided by Section 42101.7. The department shall establish a method for registration of sellers under this part that uses the existing registration process for a seller’s permit established pursuant to Section 6066 of the Sales and Use Tax Law (Part 1 (commencing with Section 6001)). Every application for registration shall be made upon a form prescribed by the department and shall set forth the name under which the applicant transacts or intends to transact business, the location of its place or places of business, and any other information that the department may require. An application for registration shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:42109@RTC42109.202017914
  | .annualCA42109 =>
    ["The department shall annually prepare a report showing the amount of both reimbursed and unreimbursed costs incurred by it in administering the collection of local charges pursuant to this part."]
  -- CA:42111@RTC42111.20255531
  | .sunsetCA42111 =>
    ["This part shall remain in effect only until January 1, 2031, and as of that date is repealed, unless a later enacted statute, that is enacted before January 1, 2031, deletes or extends that date."]
  -- CA:11426@RTC11426.19781209
  | .correctCA11426 =>
    ["When it can be determined by any report or from any papers of the board what was intended or what should have been assessed, defects in form or clerical errors of the board in assessing private railroad cars may be corrected by the board under this chapter at any time within four years after the assessment was made."]
  -- CA:11427@RTC11427.197454
  | .objectionCA11427 =>
    ["If the correction will increase the amount of tax due, the board shall give the assessee opportunity for a hearing after at least 10 days’ notice at which he may present his objections to the change. The board’s decision is final."]
  -- CA:11428@RTC11428.1953994
  | .recordCA11428 =>
    ["The date and nature of the correction shall be entered in the records of the board and a statement of the correction of the assessment shall be mailed to the assessee."]
  -- CA:11429@RTC11429.1953994
  | .payMoreCA11429 =>
    ["If the amount of the tax is increased the additional tax shall be paid to the board on or before December 10th following the levy of the tax, or on or before the fifteenth day following the date of mailing the statement, whichever is the later."]
  -- CA:11430@RTC11430.1996108740
  | .privateCarsCA11430 =>
    ["If the additional tax is not paid within the time specified in Section 11429, it is delinquent and a penalty of 10 percent of the amount of the additional tax shall be added thereto, plus interest on the amount of the additional tax at the adjusted annual rate established pursuant to Section 19521 from the date on which the additional tax became due and payable until the time of payment."]
  -- CA:30184@RTC30184.198963427
  | .accompanyCA30184 =>
    ["The distributor shall submit with each report or return a remittance payable to the board for the amount of tax due."]
  -- CA:30186@RTC30186.202143223
  | .electronicCA30186 =>
    ["On or before the 25th day of each month, the common carriers and authorized persons specified in Section 30104 shall file, using electronic media, with the department a report of the sales of cigarettes or tobacco products made by them on the facilities of the carriers in California in the preceding calendar month in that detail as the department may prescribe and in the form as prescribed by the department, submitting with the report the amount of the tax due under Section 30104. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:30187@RTC30187.202143224
  | .consumerCA30187 =>
    ["Every consumer or user subject to the tax resulting from a distribution of cigarettes or tobacco products within the meaning of subdivision (b) of Section 30008 from whom the tax has not been collected under Section 30108 shall, on or before the last day of the month following the end of the quarter, file, using electronic media, with the department a report of the amount of cigarettes or tobacco products received by that person in the preceding calendar quarter in that detail as the department may prescribe and in the form as prescribed by the department, submitting with the report the amount of tax due. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:30188@RTC30188.202143225
  | .electronicCA30188 =>
    ["On or before the 25th day of each month, every wholesaler shall file a report using electronic media in the form as prescribed by the department, respecting the wholesaler’s inventory, purchases, and sales of cigarettes or tobacco products during the preceding month and any other information as the department may require to carry out the purposes of this part. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:30210@RTC30210.200389010
  | .taxAtOnceCA30210 =>
    ["If any person becomes a cigarette or tobacco products distributor without first securing a license, the tax, and applicable penalties and interest, if any, become immediately due and payable on account of all cigarettes or tobacco products distributed. All cigarettes or tobacco products manufactured in this state or transported to this state, and no longer in the possession of the unlicensed distributor, are considered to have been distributed."]
  -- CA:32251@RTC32251.20227022
  | .liquorCA32251 =>
    ["The tax is a direct obligation of the taxpayer and is due and payable monthly on or before the 15th day of each calendar month. Each taxpayer, on or before the 15th day of each month, shall file a tax return for the preceding calendar month, using electronic media, showing the amount of beer or wine or distilled spirits sold in this state, the amount of tax for the period covered by the return, and any other information as the board deems necessary. The taxpayer shall deliver the return, together with a remittance of the amount of tax due, to the office of the board on or before the 15th day of the month. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:32251.5@RTC32251.5.199555546
  | .alternativesCA32251_5 =>
    ["The board, if it deems it necessary in order to facilitate the collection of the amount of taxes, may require returns and payment of the amount of taxes for quarterly or annual periods depending on the principal place of business of the taxpayer, the amount of business done by the taxpayer, or the amount of taxes normally paid or payable by the taxpayer."]
  -- CA:38402@RTC38402.1983128146
  | .harvestCA38402 =>
    ["On or before the last day of the month following each calendar quarter, a return for the preceding quarterly period shall be filed with the board in such form as the board may prescribe. The return shall include the following information with respect to timber harvested by the timber owner in the preceding calendar quarter: the volume harvested and the number of Christmas trees cut; the quarter the timber was harvested and the quarter the Christmas trees were cut; the date or dates the timber was scaled; the species; and any other information deemed necessary by the board for the administration of this part. At the assessor’s request, the board shall provide copies of these returns to the assessor of the county from which the timber was harvested."]
  -- CA:38403@RTC38403.1976176
  | .accompanyCA38403 =>
    ["The person required to file the return shall deliver the return together with a remittance of the amount of the tax due to the office of the board."]
  -- CA:38404@RTC38404.202143231
  | .alternativesCA38404 =>
    ["The department, if it deems it necessary in order to insure payment to or facilitate the collection by the state of the amount of taxes, may require returns and payment of the amount of taxes for quarterly periods other than calendar quarters, or for other than quarterly periods."]
  -- CA:40052@RTC40052.1974991
  | .billCA40052 =>
    ["Amounts due under Section 40051 for which a billing for the electrical energy is issued by an electric utility to the consumer prior to the close of a calendar quarter are payable when due."]
  -- CA:40062@RTC40062.1974991
  | .contentsCA40062 =>
    ["The return filed by an electric utility shall show the number of kilowatt-hours of electrical energy sold to consumers in this state for which billing was first made during that quarter that are due and required to be collected for all such billings. The return shall further show the number of kilowatt-hours of electrical energy purchased by the electric utility during the calendar quarter and the number of kilowatt-hours of electrical energy generated by such electric utility during such period. Such return shall also set forth the number of kilowatt-hours consumed during such period by the electric utility for its own use and consumption and such other information as the board deems necessary for the proper administration of this part."]
  -- CA:40063@RTC40063.200245917
  | .prescribeCA40063 =>
    ["The board may prescribe the contents of returns of consumers subject to the surcharge. It may require the filing of returns by consumers in addition to those required by Section 40061 in circumstances where it finds that consumers’ liabilities are not being included in the return of an electric utility or it determines that consumer returns are necessary for the efficient administration of this part. Consumers’ returns shall cover the periods as the board may prescribe and shall be in the form as prescribed by the board, which may include, but not be limited to, electronic media. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:40064@RTC40064.1974991
  | .accompanyCA40064 =>
    ["The person required to file the return shall deliver the return together with a remittance of the amount of the surcharge payable to the office of the board."]
  -- CA:41051@RTC41051.202143266
  | .supplierDeadlineCA41051 =>
    ["The surcharges imposed by this part and the amounts thereof required to be collected are due monthly, and the amount of surcharge collected in one calendar month by the service supplier shall be remitted to the department on or before the last day of the second month following the month in which the surcharges were collected."]
  -- CA:41052.1@RTC41052.1.202143269
  | .alternativesCA41052_1 =>
    ["The department may require the payment of the amount due and the filing of returns for periods other than the periods set forth under this part."]
  -- CA:41053@RTC41053.202274723
  | .accompanyCA41053 =>
    ["The person required to file the return shall deliver the return together with a remittance of the amount of the surcharges payable to the department."]
  -- CA:41055@RTC41055.202143272
  | .payableCA41055 =>
    ["All amounts required to be paid to the state under this part shall be paid to the department in the form of remittances payable to the California Department of Tax and Fee Administration."]
  -- CA:41056@RTC41056.202274724
  | .recordsCA41056 =>
    ["The service supplier and seller shall maintain records as may be necessary to determine the amount of surcharges collected under provisions of this part. Those records shall be maintained for a period of four years from the time the surcharge is due."]
  -- CA:43152.14@RTC43152.14.20045275
  | .leadCA43152_14 =>
    ["The fee imposed pursuant to Section 105310 of the Health and Safety Code, that is collected and administered under Section 43057, is due and payable on or before April 1 of each year for the previous calendar year."]
  -- CA:43160@RTC43160.202351126
  | .closingCA43160 =>
    ["Every person who is required to file the returns and make the payments specified in Section 43152.13 shall, upon transfer or discontinuance of operations, file closing returns on forms prescribed by the California Department of Tax and Fee Administration. The closing returns shall be due and payable on the last day of the month following the end of the quarterly period in which the transfer or discontinuance takes place."]
  -- CA:46152@RTC46152.19913006
  | .alternativesCA46152 =>
    ["The board, if it determines it necessary in order to facilitate the administration of this part, may require returns and payments specified under Section 46151 to be made for periods other than monthly."]
  -- CA:46154.1@RTC46154.1.200092354.5
  | .oilReportCA46154_1 =>
    ["If the information return pursuant to subdivision (c) of Section 46151 is not filed within the time prescribed, a penalty of five hundred dollars ($500) shall be assessed."]
  -- CA:50109@RTC50109.200245932
  | .quarterlyCA50109 =>
    ["The fee collected under Section 50108 is due and payable to the board quarterly on or before the 25th day of the month following the end of each calendar quarter. Each feepayer, on or before the 25th day of the month following the quarterly period for which the fee is due, shall prepare a fee return for the preceding quarterly period, in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the total number of gallons of petroleum placed into underground storage tanks which he or she owns during the period, the amount of the fee for the period covered by the return, and any other information that the board determines to be necessary. The feepayer shall deliver the return, together with a remittance of the amount of the fee due, to the office of the board on or before the 25th day of the month following the quarterly period for which the fee is due. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:50110@RTC50110.1990136642
  | .alternativesCA50110 =>
    ["The board, if it determines it to be necessary in order to facilitate the administration of this part, may require returns and payments specified under Section 50109 to be made for periods other than quarterly."]
  -- CA:55040@RTC55040.200245934
  | .authenticateCA55040 =>
    ["A feepayer shall file a return in the form as prescribed by the board, which may include, but not be limited to, electronic media. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:55041.1@RTC55041.1.20095455
  | .alternativesCA55041_1 =>
    ["The board may require the payment of the amount due and the filing of returns for periods other than the period or periods set forth in the tax and fee laws administered under this part."]
  -- CA:60201@RTC60201.200245936
  | .monthlySupplierCA60201 =>
    ["Each supplier shall prepare and file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the total number of gallons of diesel fuel removed, entered, or sold by him or her within this state during each calendar month, or the monthly period ended during that calendar month as the board may authorize, the amount of tax due for the month covered by the return, and any other information as the board deems necessary for the proper administration of this part. The person shall file the return on or before the last day of the calendar month following the monthly period to which it relates, together with a remittance payable to the board for the amount of tax due for that period, less whatever amounts may have been paid theretofore for the same period because of weekly returns. To facilitate the administration of this part, the board may require the filing of the returns for other than monthly periods. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:60201.4@RTC60201.4.2017534
  | .floorReturnCA60201_4 =>
    ["On or before January 1, 2018, each person subject to the storage tax imposed under Section 60050.2 shall prepare and file with the board, in a form prescribed by the board, a return showing the total number of gallons of tax-paid diesel fuel owned by the person on November 1, 2017, the amount of the storage tax, and any other information that the board deems necessary for the proper administration of this part. The return shall be accompanied by a remittance payable to the board in the amount of tax due."]
  -- CA:60205@RTC60205.200245939
  | .busCA60205 =>
    ["Each exempt bus operator shall prepare and file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the total number of gallons of diesel fuel used in the exempt bus operation by him or her within this state during each calendar month, or the monthly period ended during that calendar month as the board may authorize, the amount of tax pursuant to Section 60502.2 due for the month covered by the return, and any other information as the board deems necessary for the proper administration of this part. The person shall file the return on or before the last day of the calendar month following the monthly period to which it relates, together with a remittance payable to the board for the amount of tax due for that period. To facilitate the administration of this part, the board may require the filing of the returns for other than monthly periods. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:60206@RTC60206.200142966
  | .trainOrHighwayCA60206 =>
    ["Each qualified highway vehicle operator shall prepare and file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the total number of gallons of diesel fuel subject to the backup tax that was delivered into the fuel tank of a diesel-powered highway vehicle within this state during each calendar month, or the monthly period ended during that calendar month as the board may authorize, the amount of tax due for the month covered by the return, and any other information as the board deems necessary for the proper administration of this part. The person shall file the return on or before the last day of the calendar month following the monthly period to which it relates, together with a remittance payable to the board for the amount of tax due for that period. To facilitate the administration of this part, the board may require the filing of the returns for other than monthly periods. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:60360@RTC60360.200142969
  | .unlicensedDieselCA60360 =>
    ["If any person becomes a supplier, exempt bus operator, government entity, qualified highway vehicle operator, or interstate user without first securing a license, the tax, and applicable penalties and interest, if any, become immediately due and payable on account of all diesel fuel removed, entered, sold, delivered, or used by him or her."]
  -- CA:60363@RTC60363.199491217
  | .actionCA60363 =>
    ["At the request of the board, the Attorney General shall commence and prosecute to final determination an action at law to collect the tax, penalty, and interest, or any part thereof, determined against an unlicensed person."]
  -- CA:7651@RTC7651.20024592
  | .monthlySupplierCA7651 =>
    ["Each supplier shall prepare and file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the total number of gallons of motor vehicle fuel removed, sold, or entered within this state during each calendar month, or that monthly period ended during that calendar month as the board may authorize, the amount of tax due for the month covered by the return, and other information as the board deems necessary for the proper administration of this part. The person shall file the return on or before the last day of the month following the monthly period to which it relates, together with a remittance payable to the Controller for the amount of tax due for that period less whatever amounts may have been paid theretofore for the same period because of returns, prepayment forms, and payments made on a weekly basis. To facilitate the administration of this part, the board may require the filing of the returns for other than monthly periods. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:7653.1@RTC7653.1.2011628
  | .floorReturnCA7653_1 =>
    ["On or before August 31, 2010, each person subject to the storage tax imposed under Section 7361.1 shall prepare and file with the board, in a form prescribed by the board, a return showing the total number of gallons of tax-paid motor vehicle fuel, other than aviation gasoline, owned by the person on July 1, 2010, the amount of the storage tax, and any other information that the board deems necessary for the proper administration of this part. The return shall be accompanied by a remittance payable to the Controller in the amount of tax due."]
  -- CA:7653.2@RTC7653.2.201892188
  | .floorReturnCA7653_2 =>
    ["On or before January 1, 2018, each person subject to the storage tax imposed under Section 7361.2 shall prepare and file with the board, in a form prescribed by the board, a return showing the total number of gallons of tax-paid motor vehicle fuel owned by the person on November 1, 2017, the amount of the storage tax, and any other information that the board deems necessary for the proper administration of this part. The return shall be accompanied by a remittance payable to the Controller in the amount of tax due."]
  -- CA:7729@RTC7729.2000105312
  | .actionCA7729 =>
    ["At the request of the Controller, the Attorney General shall commence and prosecute to final determination an action at law to collect the tax, penalty, and interest, or any part thereof, determined against an unlicensed supplier."]
  -- CA:8751.5@RTC8751.5.19571830
  | .vendorCreditCA8751_5 =>
    ["If any user has paid the tax to a vendor who is the holder of a valid vendor’s permit issued under this part, he shall be allowed a credit against the amount of tax due under Section 8751 with respect to that fuel on which the tax was paid to the vendor."]
  -- CA:8753@RTC8753.1963556
  | .accompanyCA8753 =>
    ["The user shall accompany each return with a remittance payable to the board for the amount of tax due."]
  -- CA:8755@RTC8755.199555525
  | .alternativesCA8755 =>
    ["The board, if it deems it necessary in order to ensure payment of the tax imposed by this part, or to facilitate the administration of this part, may require returns and payment of the tax to be made for designated periods other than quarterly periods. On or before the last day of the calendar month following each designated period, a return for the preceding designated period shall be filed with the board in any form as the board may prescribe."]
  -- US:4102
  | .booksUS4102 =>
    ["Under regulations prescribed by the Secretary, records required to be kept with respect to taxes under this part shall be open to inspection by such officers of a State, or a political subdivision of any such State, as shall be charged with the enforcement or collection of any tax on any taxable fuel (as defined in section 4083)."]
  -- US:4181
  | .leviableCategoryUS4181 =>
    ["There is hereby imposed upon the sale by the manufacturer, producer, or importer of the following articles a tax equivalent to the specified percent of the price for which so sold: Articles taxable at 10 percent— Pistols. Revolvers. Articles taxable at 11 percent— Firearms (other than pistols and revolvers). Shells, and cartridges."]
  -- US:4225
  | .handicraftUS4225 =>
    ["No tax shall be imposed under this chapter on any article of native Indian handicraft manufactured or produced by Indians on Indian reservations, or in Indian schools, or by Indians under the jurisdiction of the United States Government in Alaska."]
  -- US:4422
  | .continuingProhibitionsUS4422 =>
    ["The payment of any tax imposed by this chapter with respect to any activity shall not exempt any person from any penalty provided by a law of the United States or of any State for engaging in the same activity, nor shall the payment of any such tax prohibit any State from placing a tax on the same activity for State or other purposes."]
  -- US:4423
  | .additionalChecksUS4423 =>
    ["Notwithstanding section 7605(b), the books of account of any person liable for tax under this chapter may be examined and inspected as frequently as may be needful to the enforcement of this chapter."]
  -- US:4902
  | .partnershipUS4902 =>
    ["Any number of persons doing business in copartnership at any one place shall be required to pay but one special tax."]
  -- US:4903
  | .secondLocationUS4903 =>
    ["The payment of the special tax imposed, other than the tax imposed by section 4411, shall not exempt from an additional special tax the person carrying on a trade or business in any other place than that stated in the register kept in the office of the official in charge of the internal revenue district; but nothing herein contained shall require a special tax for the storage of goods, wares, or merchandise in other places than the place of business, nor, except as provided in this subtitle, for the sale by manufacturers or producers of their own goods, wares, and merchandise, at the place of production or manufacture, and at their principal office or place of business, provided no goods, wares, or merchandise shall be kept except as samples at said office or place of business."]
  -- US:4906
  | .statePenaltyUS4906 =>
    ["The payment of any special tax imposed by this subtitle for carrying on any trade or business shall not be held to exempt any person from any penalty or punishment provided by the laws of any State for carrying on the same within such State, or in any manner to authorize the commencement or continuance of such trade or business contrary to the laws of such State or in places prohibited by municipal law; nor shall the payment of any such tax be held to prohibit any State from placing a duty or tax on the same trade or business, for State or other purposes."]
  -- US:4907
  | .federalServiceUS4907 =>
    ["Any special tax imposed by this subtitle, except the tax imposed by section 4411, shall apply to any agency or instrumentality of the United States unless such agency or instrumentality is granted by statute a specific exemption from such tax."]
  -- CA:34021@RTC34021.20167.1
  | .cumulativeCA34021 =>
    ["The taxes imposed by this part shall be in addition to any other tax imposed by a city, county, or city and county."]
end TaxLaw.SingleDecisionsRecordedSurchargesFrom46027Law
