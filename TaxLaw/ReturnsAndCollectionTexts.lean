import TaxLaw.ViolationsAndRestitution
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | quarterPayment
  | quarterReport
  | grossReport
  | sendWithTax
  | agreedPeriod
  | leasedProperty
  | payDirect
  | airportData
  | substantialError
  | creditor
  | emergencyPeriod
  | excusablePenalty
  | excusableInterest
  | agencyError
  | leaseInjunction
  | reliedWriting
  | localPeriods
  | advanceNotice
  | fuelShare
  | dealerShare
  | advanceDay
  | creditQuarter
  | basisRecords
  | advanceServed
  | lateAdvance
  | missedAdvance
  | negligentAdvance
  | cappedPenalty
  | dailyRelief
  | interestInstead
  | unremittedTax
  | spousalRelief
  | eftPayment
  | signedTransmission
  | wrongMethod
  | wireMethod
  | wholesaleCapacity
  | fuelDebt
  | fuelRecords
  | fuelDeadline
  | fuelLate
  | badAccount
  | farmPurchase
  | supplierGuarantee
  | sellerGuarantee
  | closingGuarantee
  | authority
  | careless
  | fraud
  | foreignPlate
  | noReport
  | noReportFraud
  | noReportPlate
  | immediate
  | assessInterest
  | crossPeriod
  | noReportOffset
  | noReportInterest
  | yearsNotice
  | outRetailer
  | localBuyer
  | stored2019
  | estateDemand
  | oldPartner
  | spousalLimit
  | writtenConsent
  | properDelivery
  | noticeEstimate
  | noticeJeopardy
  | noticeDecision
  | thirtyDays
  | reconsideration
  | orderFinal
  | finalDebt
  | claimIncrease
  | jeopardyFinal
  | securityPetition
  | administrativeReview
  | depositFrozen
  | recurringLevy
  | employerLiable
  | sueToCollect
  | attorneyGeneral
  | attachment
  | presumptive
  | serveRetailer
  | certificateDebt
  | entryDebt
  | countyDebt
  | saleProcess
  | lienRelease
  | personalServices
  | lienDate
  | issueWrit
  | payCosts
  | collectCosts
  | takeAssets
  | announceSale
  | auctionTitle
  | auctionRemainder
  | stockPurchased
  | buyerDebt
  | secureDebt
  | enforceBuyer
  | companyOfficer
  | newCompanyUse
  | planTerms
  | planStatement
  | planNotice
  | controllerRecords
  | multipleRemedies
  | actForPeople
  | privateCollection
  | assetsUnderFirm
  | recoveryFee
  | sendPayrollOrder
  | delegation
  | collectOtherDebt
  | usRefund
  | stateRefund
  | salesRefund
  | deemedPaid
  | stateEstimate
  | fourYearClaim
  | federalOffset
  | stateOffset
  | notOwed
  | excessOverpaid
  | installmentsExcess
  | reviewBar
  | schedulingDay
  | estateRefund
  | benefitsExclusion
  | jointCommittee
  | carryDeadline
  | irsErroneousReply
  | ftbOpinion
  | impliedRequest
  | signedExtension
  | unsignedExtension
  | lateStateCredit
  | ftbAgreement
  | statutorySalesClaim
  | enforcedSalesClaim
  | certifyExcess
  | customerExcess
  | mobileHomeOverpayment
  | vendorProof
  | illegalAmount
  | refundMonthly
  | carelessness
  | laterPayments
  | claimWaived
  | denialNotice
  | inLieuRefund
  | smogFund
  | undoErroneous
  | countyForum
  | prosecuteError
  | causedError
  | payByPermit
  | wrongAllocation
  | selfAssessEarlier
  | selfAssessDigital
  | enforcePart
  | retailGrocery
  | appointOfficers
  | keepBooks
  | examineBooks
  | custodianReport
  | mailingCertificate
  | salesIncentive
  | inspectLocal
  | recordsMisuse
  | preparerSecrecy
  | licenseAccess
  | contractAccess
  | listedArrears
  | salesPardon
  | incomePardon
  | salesTerms
  | incomeTerms
  | amnestySales
  | amnestyIncome
  | amendSalesClaim
  | amendIncomeClaim
  | salesPastDue
  | incomePastDue
  | salesOldPlan
  | incomeOldPlan
  | incomeNoInterest
  | incomeForms
  | remissionForms
  | publicProgram
  | salesNotice
  | incomeNotice
  | managedAssignment
  | auditPrerequisites
  | assignedReview
  | freeToInspect
  | halfInterestAfterAudit
  | salesRightsTitle
  | legislativeAim
  | applicationOfBill
  | taxAdvocate
  | salesEducation
  | complianceReport
  | simpleExplanation
  | quotaBan
  | contactQuality
  | delayReview
  | recordingNotice
  | discipline
  | cdtfaLevy
  | returnedProperty
  | ftbLevy
  | salesExemptLevy
  | incomeExemptLevy
  | salesBankFee
  | incomeBankFee
  | lienCorrection
  | incomeLien
  | permitMail
  | federalLien
  | challengeValue
  | ownerReview
  | hardshipLevy
  | failureToRelease
  | collectionHarm
  | salesDamages
  | incomeDamages
  | irsExchanged
  | ftbExchanged
  | irsPrivilege
  | salesPrivilege
  | incomePrivilege
  | federalCosts
  | salesCosts
  | incomeCosts
  | feesOnAppeal
  | incomeAppealFees
  | irsClosing
  | ftbClosing
  | irsCompromise
  | referralAppeals
  | ftbSettlement
  | salesSettlement
  | ftbCompromise
  | expandedSales
  | limitedSales
  | depositRetail
  | fiscalFund
  | quarterlyNet
  | dieselTransfer
  | venueFund
  | trafficRelief
  | noCityFunds
  | investLater
  | financeOrder
  | highwayAll
  | deferredEarlier
  | deferredHighway
  | deferredLater
  | continuousFund
  | falseFiling
  | generalOffense
  | rollingFelony
  | deviceOffenses
  | criminalCalendar
  | missingPermit
  | courtRestitution
  | sameQuarter
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:6451@RTC6451.1947567
  | .quarterPayment =>
    ["The taxes imposed by this part are due and payable to the board quarterly on or before the last day of the month next succeeding each quarterly period."]
  -- CA:6452@RTC6452.20009234
  | .quarterReport =>
    ["(a) On or before the last day of the month following each quarterly period of three months, a return for the preceding quarterly period shall be filed with the board in the form as prescribed by the board, which may include, but not be limited to, electronic media. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
     "(b) For purposes of the sales tax, a return shall be filed by every seller and also by every person who is liable for the sales tax under this part. For purposes of the use tax, a return shall be filed by every retailer engaged in business in this state and by every person purchasing tangible personal property, the storage, use, or other consumption of which is subject to the use tax, who has not paid the use tax due to a retailer required to collect the tax.",
     "(c) Any retailer or other person who fails or refuses to furnish any return required to be made, or who fails or refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6453@RTC6453.20107213
  | .grossReport =>
    ["For purposes of the sales tax, the return shall show the gross receipts of the seller during the preceding reporting period and, in the case of a person who is liable for the sales tax and is not a seller, the gross receipts of such person for the period in which the liability was incurred. For purposes of the use tax, in case of a return filed by a retailer, the return shall show the total sales price of the property sold by him or her, the storage, use, or consumption of which property became subject to the use tax during the preceding reporting period; in case of a return filed by a purchaser, except as provided in Section 6452.1, the return shall show the total sales price of the property purchased by him or her, the storage, use, or consumption of which became subject to the use tax during the preceding reporting period.",
     "The return shall also show the amount of the taxes for the period covered by the return and any other information which the board deems necessary for the proper administration of this part."]
  -- CA:6454@RTC6454.19998652
  | .sendWithTax =>
    ["Except as provided in Sections 6479.3 and 6479.31, a person required to file the return shall deliver the return together with a remittance of the amount of the tax due to the office of the board."]
  -- CA:6455@RTC6455.1986136114
  | .agreedPeriod =>
    ["(a) The board, if it deems it necessary in order to insure payment to or facilitate the collection by the state of the amount of taxes, may require returns and payment of the amount of taxes for quarterly periods other than calendar quarters depending upon the principal place of business of the seller, retailer or purchaser as the case may be, or for designated periods other than quarterly periods.",
     "(b) On or before the last day of the month following each designated period, a return for the preceding designated period shall be filed with the board in such form as the board may prescribe.",
     "(c) Any retailer or other person who fails or refuses to furnish any return required by law to be made, or who fails or refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6457@RTC6457.19652
  | .leasedProperty =>
    ["Section 6453 shall not be applicable with respect to a lease of tangible personal property, but the lessor shall report the rentals paid by the lessee during the preceding reporting period; a lessee shall report the rentals payable in the preceding reporting period upon which tax has not been paid to his lessor required to collect the tax. The return shall also show the amount of the taxes for the period covered by the return and such other information as the board deems necessary for the proper administration of this part."]
  -- CA:6452.2@RTC6452.2.20122001
  | .payDirect =>
    ["(a) For reporting periods beginning on or after January 1, 2012, notwithstanding Section 6451 and subdivision (b) of Section 6455, the qualified use tax of an eligible purchaser, as defined in this section, is due and payable to the board on or before April 15 following the close of the calendar year in which the liability for use tax was incurred.",
     "(b) “Eligible purchaser” means a person that purchases tangible personal property, the storage, use, or other consumption of which is subject to qualified use tax, as defined in this section, and that is either of the following:",
     "(1) Eligible to report use tax on an acceptable tax return, but does not elect to do so.",
     "(2) Not required to file an acceptable tax return pursuant to Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), and that is not a holder of a use tax direct payment permit as described in Section 7051.3 or is not otherwise registered or required to be registered with the board to report sales or use tax.",
     "(c) “Qualified use tax” for purposes of this section, means the amount of use tax imposed under this part, Article XIII of the California Constitution, in conformity with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) that has not been paid to a retailer holding a seller’s permit or certificate of registration-use tax. “Qualified use tax” does not include the use tax described in subparagraph (B) of paragraph (2) of subdivision (d) of Section 6452.1.",
     "(d) “Acceptable tax return” has the same meaning as that term is used in paragraph (1) of subdivision (d) of Section 6452.1."]
  -- CA:6452.05@RTC6452.05.2020176
  | .airportData =>
    ["(a) Beginning January 1, 2020, on or before the last day of the month next following each quarterly period, in addition to the returns due pursuant to Section 6452, a retailer of aircraft jet fuel shall provide a quarterly information return, in the form prescribed by the department, which may include, but not be limited to, electronic media showing the information required for this state to comply with the Federal Aviation Administration’s “Policy and Procedures Concerning the Use of Airport Revenue; Proceeds from Taxes on Aviation Fuel” (79 Fed. Reg. 66282 (Nov. 7, 2014)), as it read on November 7, 2014, and any other information that the department determines to be necessary to comply with those policies and procedures.",
     "(b) A retailer of aircraft jet fuel who fails or refuses to timely furnish an information return, or other data required by the department pursuant to subdivision (a), shall pay a penalty of five thousand dollars ($5,000).",
     "(c) The information return required under this section shall not include any tax remittance and does not constitute a return required under Section 6452.",
     "(d) The department shall collect information from the returns filed pursuant to subdivision (a) and shall post the following information each quarter on the department’s internet website:",
     "(1) The amount of reported revenue derived from the sale, storage, use, or consumption of aircraft jet fuel in the state from taxes imposed pursuant to Section 35 of Article XIII of the California Constitution and Sections 6051.2, 6051.3, 6201.2, and 6201.3 of this code.",
     "(2) The amount of reported revenue derived from the sale, storage, use, or consumption of aircraft jet fuel with respect to taxes imposed by a city, county, city and county, or other governmental entity in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), for the purposes of local compliance with the Federal Aviation Administration’s “Policy and Procedures Concerning the Use of Airport Revenue; Proceeds from Taxes on Aviation Fuel” (79 Fed. Reg. 66282 (Nov. 7, 2014)), as it read on November 7, 2014."]
  -- CA:6591.3@RTC6591.3.2020177
  | .substantialError =>
    ["(a) An accuracy-related penalty shall be imposed under this part if a person fails to accurately disclose information in the information return required by Section 6452.05 such that the information return is substantially inconsistent with the return required under Section 6452, and that person shall pay a penalty of five thousand dollars ($5,000) for each return not accurately filed.",
     "(b) The accuracy-related penalty imposed by this section shall not be assessed if the penalty of Section 6452.05 is imposed."]
  -- CA:6459@RTC6459.20162571
  | .creditor =>
    ["(a) (1) Except as provided in subdivisions (b) and (c), the board for good cause may extend for not to exceed one month the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
     "(2) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment.",
     "(b) (1) The board may grant an extension for more than one month if both of the following conditions occur:",
     "(A) A budget for the state has not been adopted by July 1.",
     "(B) The person requesting the extension is a creditor of the state who has not been paid because of the state’s failure to timely adopt a budget.",
     "(2) Any extension granted under this subdivision shall expire no later than the last day of the month following the month in which the budget is adopted or one month from the due date of the return or payment, whichever comes later.",
     "(3) Any person to whom an extension has been granted under this subdivision shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment. However, no interest shall be due on that portion of the payment equivalent to the amount due to the person from the state on the due date of the payment.",
     "(c) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
     "(2) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment.",
     "(3) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes."]
  -- CA:6459.5@RTC6459.5.20224743
  | .emergencyPeriod =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
     "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
     "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:6592@RTC6592.20224744
  | .excusablePenalty =>
    ["(a) (1) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the penalties provided by Sections 6452.05, 6476, 6477, 6479.3, 6480.4, 6511, 6565, 6591, 7051.2, 7073, and 7074.",
     "(2) If the department finds, with respect to the information return required by Section 6452.05, that a person’s failure to accurately disclose information is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the relevant penalty provided by Section 6591.3.",
     "(b) Except as provided in subdivisions (c) and (d), a person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
     "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
     "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
     "(d) The department shall establish criteria that provides for efficient resolution of requests for relief pursuant to this section."]
  -- CA:6593@RTC6593.20224745
  | .excusableInterest =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 6459, 6480.4, 6480.8, 6513, 6591, and 6592.5.",
     "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which that person bases the claim for relief.",
     "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
     "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:6593.5@RTC6593.5.20224746
  | .agencyError =>
    ["(a) The department, in its discretion, may relieve all or any part of the interest imposed on a person by this part under the following circumstances:",
     "(1) Where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the department acting in their official capacity.",
     "(2) Where failure to pay sales or use tax was the direct result of an error or delay by a state agency that collects the tax on behalf of the California Department of Tax and Fee Administration.",
     "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
     "(c) Any person seeking relief under this section shall file with the department a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the department may require.",
     "(d) The department may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after July 1, 1999."]
  -- CA:6594@RTC6594.1981714403
  | .leaseInjunction =>
    ["Notwithstanding any other provision of this part, no interest or penalties shall be assessed against any person for failure to make payments of any taxes on leases of personal property to the United States government while the board is enjoined from collecting such taxes by order of the United States District Court for the Central District of California in the case of United States of America v. California State Board of Equalization, No. CV 79-03359-R, provided that payment of any applicable taxes is made within 60 days after the board is no longer enjoined from collecting such taxes."]
  -- CA:6596@RTC6596.19914021
  | .reliedWriting =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by Sections 6051 and 6201 and any penalty or interest added thereto.",
     "(b) For the purpose of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
     "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
     "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
     "(3) In reasonable reliance on the board’s written advice, the person did not do either of the following:",
     "(A) Charge or collect from his or her customers amounts designated as sales tax reimbursement or use tax for the described activity or transaction.",
     "(B) Pay a use tax on the storage, use, or other consumption in this state of tangible personal property.",
     "(4) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
     "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
     "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
     "(c) Any person seeking relief under this section shall file with the board:",
     "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
     "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
     "(3) Any other information which the board may require.",
     "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:6470@RTC6470.196924
  | .localPeriods =>
    ["The provisions of this article do not apply to persons filing returns for other than quarterly periods. The provisions of this article apply to taxes imposed under ordinances adopted pursuant to Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), or Article 2 (commencing with Section 37021) of Part 17 of this division in the same manner and to the same extent that the provisions of this article apply to taxes imposed under this part."]
  -- CA:6471@RTC6471.2000135151
  | .advanceNotice =>
    ["(a) Upon written notification by the board, any person whose estimated measure of tax liability under this part averages seventeen thousand dollars ($17,000) or more per month, as determined by the board, shall, without regard to the measure of tax in any one month, make prepayments as prescribed in this section.",
     "(1) In the first, third, and fourth calendar quarters, the person shall prepay not less than 90 percent of the amount of state and local tax liability for each of the first two monthly periods of each quarterly period.",
     "(2) In the second calendar quarter, the person shall make a first prepayment of 90 percent of the amount of state and local tax liability for the first monthly period of the quarterly period and a second prepayment of either of the following:",
     "(A) Ninety percent of the amount of state and local tax liability for the second monthly period of the quarterly period, plus 90 percent of the amount of state and local tax liability for the first 15 days of the third monthly period of the quarterly period.",
     "(B) Ninety percent of the amount of state and local tax liability for the second monthly period of the quarterly period, plus 50 percent of 90 percent of the amount of state and local tax liability for the second monthly period of the quarterly period.",
     "(b) Persons engaged in their present business during all of the corresponding quarterly period of the preceding year, or persons who are successors to a business that was in operation during all of that quarterly period, may satisfy the above monthly prepayment requirements for the first, third, and fourth calendar quarters by payment of an amount equal to one-third of the measure of tax liability reported on the return or returns filed for that quarterly period of the preceding year multiplied by the state and local tax rate in effect during the month for which the prepayment is made.",
     "These persons may satisfy their prepayment requirements for the second calendar quarter by making a first prepayment of an amount equal to one-third of the measure of tax liability reported, and a second prepayment of an amount equal to one-half of the measure of tax liability reported, on the return or returns filed for that quarterly period of the preceding year multiplied by the state and local tax rate in effect during the month for which the prepayment is made.",
     "Prepayments shall be made during the quarterly periods designated by the board and during each succeeding quarterly period until further notified in writing by the board."]
  -- CA:6471.4@RTC6471.4.20014291
  | .fuelShare =>
    ["Any person required to make prepayment pursuant to Article 1.5 (commencing with Section 6480) may not be required to make additional prepayment pursuant to this article, provided that more than 75 percent of the gross receipts of that person are from the retail sale of motor vehicle fuel, diesel fuel, aircraft jet fuel, or any combination of those fuels."]
  -- CA:6471.6@RTC6471.6.20244991
  | .dealerShare =>
    ["The department, in its discretion, may relieve any person from the requirement to make prepayments pursuant to Section 6471 if both of the following apply:",
     "(a) The person is a dealer required to pay any sales or use tax, as applicable, to the Department of Motor Vehicles pursuant to Section 6295.",
     "(b) During the prior calendar year, more than 75 percent of the gross receipts of that person are from retail sales of motor vehicles required to be registered under the Vehicle Code, except for a recreational vehicle that is either truck-mounted, permanently towable on the highways without a permit, or a park trailer, as those terms are defined in Section 18010 of the Health and Safety Code."]
  -- CA:6472@RTC6472.2000135152
  | .advanceDay =>
    ["Except in the case of persons required to remit amounts due in accordance with Article 1.2 (commencing with Section 6479.3), for purposes of Section 6471, a prepayment shall be accompanied by a report of the amount of the prepayment in a form prescribed by the board and shall be made to the board as follows:",
     "(a) In the first, third, and fourth calendar quarters, on or before the 24th day next following the end of each of the first two monthly periods of each quarterly period.",
     "(b) In the second calendar quarter, as follows:",
     "(1) The first prepayment on or before the 24th day next following the end of the first monthly period of the quarterly period.",
     "(2) The second prepayment on or before the 24th day of the third monthly period of the quarterly period for the second monthly period and the first 15 days of the third monthly period of the quarterly period."]
  -- CA:6473@RTC6473.19665
  | .creditQuarter =>
    ["The amount of the prepayment shall constitute a credit against the amount of the taxes due and payable for the quarterly period in which the prepayment became due."]
  -- CA:6474@RTC6474.1985106125
  | .basisRecords =>
    ["In determining whether a person’s estimated measure of tax liability averages seventeen thousand dollars ($17,000) or more per month for purposes of Section 6471.5, the board may consider tax returns filed pursuant to this part as well as any information in the board’s possession or which may come into its possession."]
  -- CA:6479@RTC6479.1974610
  | .advanceServed =>
    ["Notification by the board, provided for in Section 6471, may be served personally or by mail in the manner prescribed in Section 6486 for service of notice of a deficiency determination."]
  -- CA:6476@RTC6476.19665
  | .lateAdvance =>
    ["Any person required to make a prepayment pursuant to Section 6471 who fails to make a timely prepayment but makes such prepayment before the last day of the monthly period following the quarterly period in which the prepayment became due, shall also pay a penalty of 6 percent of the amount of prepayment."]
  -- CA:6477@RTC6477.19994843
  | .missedAdvance =>
    ["Any person required to make a prepayment pursuant to Section 6471 or Section 6471.5 who fails to make a prepayment before the last day of the monthly period following the quarterly period in which the prepayment became due and who files a timely return and payment for the quarterly period in which the prepayment became due shall pay a penalty of 6 percent of the amount equal to 90 percent of the tax liability, as prescribed in those sections, for each of the periods during that quarterly period for which a required prepayment was not made."]
  -- CA:6478@RTC6478.20073422
  | .negligentAdvance =>
    ["(a) If a failure to make a prepayment as described in Section 6477 is due to negligence or intentional disregard of this part or authorized rules and regulations, the penalty shall be 10 percent instead of 6 percent.",
     "(b) If any part of a deficiency in prepayment is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the deficiency shall be paid.",
     "(c) The provisions of this section shall not apply to amounts subject to the provisions of Sections 6484, 6485, 6511, 6514, and 6591.",
     "(d) The 10 percent negligence penalty shall become due and payable and shall be ascertained and determined in the same manner as the deficiency determination under Article 2 (commencing with Section 6481) of this chapter. The provisions of Article 5 (commencing with Section 6561) of this chapter shall be applicable with respect to the finality of the determination and the right to petition for redetermination."]
  -- CA:6591@RTC6591.1996108729
  | .cappedPenalty =>
    ["(a) Any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 6481) or Article 3 (commencing with Section 6511) of this chapter, within the time required shall pay a penalty of 10 percent of the tax or amount of the tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or the amount of tax required to be collected became due and payable to the state until the date of payment.",
     "(b) Any person who fails to file a return in accordance with the due date set forth in Section 6451 or the due date established by the board in accordance with Section 6455, shall pay a penalty of 10 percent of the amount of taxes, exclusive of prepayments, with respect to the period for which the return is required.",
     "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the taxes for which the return is required, exclusive of any prepayments, for any one return."]
  -- CA:6591.6@RTC6591.6.202143214
  | .dailyRelief =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax or prepayment was due until the date of payment, if all of the following occur:",
     "(1) The payment of tax or the prepayment was made one business day after the date the tax or prepayment was due.",
     "(2) The person was granted relief from all penalties that applied to that payment of tax or prepayment.",
     "(3) The person files a request for an adjustment.",
     "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
     "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
     "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no return has been filed, or a jeopardy determination issued by the department.",
     "(e) This section shall only apply to electronic payments or prepayments of taxes."]
  -- CA:6592.5@RTC6592.5.199311096
  | .interestInstead =>
    ["Any person who is granted relief from the penalty imposed by Section 6476 or 6477 shall pay, in addition to any prepayment, interest at the “modified adjusted rate per month, or fraction thereof” established pursuant to subdivision (b) of Section 6591.5, from the date on which the prepayment would have been due until the date of payment."]
  -- CA:6597@RTC6597.202449913
  | .unremittedTax =>
    ["(a) (1) Any person who knowingly collects sales tax reimbursement, as defined in Section 1656.1 of the Civil Code, or who knowingly collects use tax pursuant to Chapter 3 (commencing with Section 6201), and who fails to timely remit that sales tax reimbursement or use tax to the California Department of Tax and Fee Administration, shall be liable for a penalty of 40 percent of the amount not timely remitted.",
     "(2) (A) This subdivision shall not apply to any person whose liability for the unremitted sales tax reimbursement or use tax described in paragraph (1) averages one thousand five hundred dollars ($1,500) or less per month or does not exceed 25 percent of the total amount of tax liability for which the sales tax reimbursement or use tax was collected for the period in which tax was due, whichever is greater.",
     "(B) If a person’s failure to make a timely remittance of sales tax reimbursement or use tax is due to a reasonable cause or circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the penalty imposed by this subdivision.",
     "(b) For purposes of this section:",
     "(1) “Reasonable cause or circumstances beyond the person’s control” includes, but is not limited to, any of the following:",
     "(A) The occurrence of a death or serious illness of the person or the person’s next of kin that caused the person’s failure to make a timely remittance.",
     "(B) The occurrence of an emergency, as defined in Section 8558 of the Government Code that caused the person’s failure to make a timely remittance.",
     "(C) A natural disaster or other catastrophe directly affecting the business operations of the person that caused the person’s failure to make a timely remittance.",
     "(D) The California Department of Tax and Fee Administration failed to send returns or other information to the correct address of record, that caused the person’s failure to make a timely remittance.",
     "(E) The person’s failure to make a timely remittance occurred only once over a three-year period, or once during the period in which the person was engaged in business, whichever time period is shorter.",
     "(F) The person voluntarily corrected errors in remitting sales tax reimbursement or use tax collected that were made in previous reporting periods and remitted payment of the liability owed as a result of those errors prior to being contacted by the California Department of Tax and Fee Administration regarding possible errors or discrepancies.",
     "(2) “Sales tax reimbursement” shall also include any sales tax that is advertised, held out, or stated to the public or to any customer, directly or indirectly, that the tax or any part thereof will be assumed or absorbed by the retailer.",
     "(c) This section shall apply to any determination made by the California Department of Tax and Fee Administration pursuant to Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 4 (commencing with Section 6536).",
     "(d) The amendments made by the act adding this subdivision shall apply to determinations made on or after January 1, 2025."]
  -- CA:6456@RTC6456.200010521
  | .spousalRelief =>
    ["(a) Under regulations prescribed by the board, if:",
     "(1) A tax liability under this part was understated by a failure to file a return required to be filed under this part, by the omission of an amount properly includable therein, or by erroneous deductions or credits claimed on a return, and the understatement of tax liability is attributable to one spouse; or any amount of the tax reported on a return was unpaid and the nonpayment of the reported tax liability is attributable to one spouse,",
     "(2) The other spouse establishes that he or she did not know of, and had no reason to know of, that understatement or nonpayment, and",
     "(3) Taking into account whether or not the other spouse significantly benefited directly or indirectly from the understatement or the nonpayment and taking into account all other facts and circumstances, it is inequitable to hold the other spouse liable for the deficiency in tax attributable to that understatement or nonpayment,",
     "then the other spouse shall be relieved of liability for tax (including interest, penalties, and other amounts) to the extent that the liability is attributable to that understatement or nonpayment of tax.",
     "(b) For purposes of this section, the determination of the spouse to whom items of understatement or nonpayment are attributable shall be made without regard to community property laws.",
     "(c) This section shall apply to all calendar quarters subject to the provisions of this part, but shall not apply to any calendar quarter that is more than five years from the final date on the board-issued determination, five years from the return due date for nonpayment on a return, or one year from the first contact with the spouse making a claim under this section; or that has been closed by res judicata, whichever is later.",
     "(d) For purposes of paragraph (2) of subdivision (a), “reason to know” means whether or not a reasonably prudent person would have had reason to know of the understatement or nonpayment.",
     "(e) For purposes of this section, with respect to a failure to file a return or an omission of an item from the return, “attributable to one spouse” may be determined by whether a spouse rendered substantial service as a retailer of taxable items to which the understatement is attributable. If neither spouse rendered substantial services as a retailer, then the attribution of applicable items of understatement shall be treated as community property. An erroneous deduction or credit shall be attributable to the spouse who caused that deduction or credit to be entered on the return.",
     "(f) Under procedures prescribed by the board, if, taking into account all the facts and circumstances, it is inequitable to hold the other spouse liable for any unpaid tax or any deficiency (or any portion of either) attributable to any item for which relief is not available under subdivision (a), the board may relieve the other spouse of that liability."]
  -- CA:6479.3@RTC6479.3.20225613
  | .eftPayment =>
    ["(a) Except as provided in subdivision (k), any person whose estimated tax liability under this part averages ten thousand dollars ($10,000) or more per month, as determined by the department pursuant to methods of calculation prescribed by the department, shall remit amounts due by an electronic funds transfer under procedures prescribed by the department. Any person who collects use tax on a voluntary basis is not required to remit amounts due by electronic funds transfer.",
     "(b) Any person whose estimated tax liability under this part averages less than ten thousand dollars ($10,000) per month or any person who voluntarily collects use tax may elect to remit amounts due by electronic funds transfer with the approval of the department.",
     "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 6451) and Article 1.1 (commencing with Section 6470). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
     "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the department. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes, exclusive of prepayments, with respect to the period for which the return is required.",
     "(e) (1) Except as provided in paragraph (2), any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
     "(2) A person required to remit prepayments pursuant to this article who remits a prepayment by means other than an appropriate electronic funds transfer shall pay a penalty of 6 percent of the prepayment amount incorrectly remitted.",
     "(f) Except as provided in Sections 6476 and 6477, any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the department under Article 2 (commencing with Section 6481) or Article 3 (commencing with Section 6511), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or the amount of tax required to be collected became due and payable to the state until the date of payment.",
     "(g) In determining whether a person’s estimated tax liability averages ten thousand dollars ($10,000) or more per month, the department may consider tax returns filed pursuant to this part and any other information in the department’s possession.",
     "(h) Except as provided in subdivision (i), the penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due, exclusive of prepayments, for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 6591.",
     "(i) The penalties imposed with respect to paragraph (2) of subdivision (e) and Sections 6476 and 6477 shall be limited to a maximum of 6 percent of the prepayment amount.",
     "(j) The department shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section.",
     "(k) (1) On and after January 1, 2022, a person licensed to engage in commercial cannabis activity under Division 10 (commencing with Section 26000) of the Business and Professions Code, may remit amounts due by a means other than electronic funds transfer, if the department deems it necessary to facilitate collection of amounts due.",
     "(2) A person licensed to engage in commercial cannabis activity under Division 10 (commencing with Section 26000) of the Business and Professions Code that failed to remit amounts due by means of electronic funds transfer on and after January 1, 2022, and before January 1, 2023, is not subject to or is relieved of any of the penalties imposed by this section for that failure."]
  -- CA:6479.31@RTC6479.31.20009235
  | .signedTransmission =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
     "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
     "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone.",
     "(d) Payment is deemed timely for electronically filed returns if the transmission is completed on or before the due date of the return."]
  -- CA:6479.4@RTC6479.4.19914734
  | .wrongMethod =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 6479.3."]
  -- CA:6479.5@RTC6479.5.19914734
  | .wireMethod =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
     "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
     "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
     "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
     "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 6479.3 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:6480@RTC6480.20014292
  | .wholesaleCapacity =>
    ["(a) For purposes of the imposition of the prepayment of sales tax on motor vehicle fuel or aircraft jet fuel pursuant to this article, the terms “aircraft jet fuel,” “aircraft jet fuel dealer,” “aviation gasoline,” “entry,” “in this state,” “motor vehicle fuel,” “person,” “removal,” “sale,” and “supplier” are defined pursuant to Part 2 (commencing with Section 7301), except as provided in subdivision (b).",
     "(b) For purposes of this article, “motor vehicle fuel” does not include aviation gasoline for use in propelling aircraft.",
     "(c) For purposes of the imposition of the prepayment of sales tax on diesel fuel pursuant to this article, the terms “diesel fuel,” “entry,” “in this state,” “removal,” “person,” and “supplier,” are defined pursuant to Part 31 (commencing with Section 60001).",
     "(d) “Wholesaler” includes every person other than a supplier, dealing in motor vehicle fuel, aircraft jet fuel, or diesel fuel. “Wholesaler” does not include anyone dealing in motor vehicle fuel or diesel fuel in the capacity of an operator of a service station. “Wholesaler” does not include anyone dealing in aircraft jet fuel in the capacity of an aircraft jet fuel dealer.",
     "(e) With respect to diesel fuel and aircraft jet fuel, “sale” means:",
     "(1) The transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of aircraft jet fuel or diesel fuel (other than aircraft jet fuel or diesel fuel in a terminal) to a purchaser for a consideration.",
     "(2) The transfer of the inventory position in the aircraft jet fuel or diesel fuel in a terminal if the purchaser becomes the positionholder with respect to the taxable fuel.",
     "(f) For purposes of this article, aircraft jet fuel will be subject to the prepayment of sales tax at such time and in such manner as if it were subject to diesel fuel tax under the Diesel Fuel Tax Law in Part 31 (commencing with Section 60001), except that in the case of bulk transfers, aircraft jet fuel is not subject to the prepayment of sales tax as to the removal of diesel fuel in this state from any refinery as described in paragraph (1) of subdivision (a) of Section 60052, the entry of diesel fuel into this state as described in paragraph (1) of subdivision (b) of Section 60052, or the removal of diesel fuel in this state as described in subdivision (c) of Section 60052."]
  -- CA:6480.1@RTC6480.1.20135232
  | .fuelDebt =>
    ["(a) At any time that motor vehicle fuel tax or diesel fuel tax is imposed or would be imposed, but for the dyed diesel fuel exemption in paragraph (1) of subdivision (a) of Section 60100, or the train operator exemption in paragraph (7) of subdivision (a) of Section 60100 or paragraph (11) of subdivision (a) of Section 7401, or, pursuant to subdivision (f) of Section 6480, would be deemed to be imposed, on any removal, entry, or sale in this state of motor vehicle fuel, aircraft jet fuel, or diesel fuel, the supplier shall collect prepayment of retail sales tax from the person to whom the motor vehicle fuel, aircraft jet fuel, or diesel fuel is sold. However, if no sale occurs at the time of imposition of motor vehicle fuel tax or diesel fuel tax, the supplier shall prepay the retail sales tax on that motor vehicle fuel, aircraft jet fuel, or diesel fuel. The prepayment required to be collected by the supplier constitutes a debt owed by the supplier to this state until paid to the board, until satisfactory proof has been submitted to prove that the retailer of the fuel has paid the retail sales tax to the board, or until a supplier or wholesaler who has consumed the fuel has paid the use tax to the board. Each supplier shall report and pay the prepayment amounts to the board, in a form as prescribed by the board, in the period in which the fuel is sold. On each subsequent sale of that fuel, each seller, other than the retailer, shall collect from his or her purchaser a prepayment computed using the rate applicable at the time of sale. Each supplier shall provide his or her purchaser with an invoice for, or other evidence of, the collection of the prepayment amounts which shall be separately stated thereon.",
     "(b) (1) A wholesaler shall collect prepayment of the retail sales tax from the person to whom the motor vehicle fuel, aircraft jet fuel, or diesel fuel is sold. Each wholesaler shall provide his or her purchaser with an invoice for or other evidence of the collection of the prepayment amounts, which shall be separately stated thereon.",
     "(2) Each wholesaler shall report to the board, in a form as prescribed by the board and for the period in which the motor vehicle fuel, aircraft jet fuel, or diesel fuel was sold, all of the following:",
     "(A) The number of gallons of fuel sold and the amount of sales tax prepayments collected by the wholesaler.",
     "(B) The number of tax-paid gallons purchased and the amount of sales tax prepayments made by the wholesaler.",
     "(C) In the event that the amount of sales tax prepayments collected by the wholesaler is greater than the amount of sales tax prepayments made by the wholesaler, then the excess constitutes a debt owed by the wholesaler to the state until paid to the board, or until satisfactory proof has been submitted that the retailer of the fuel has paid the tax to the board.",
     "(c) A supplier or wholesaler who pays the prepayment and issues a resale certificate to the seller, but subsequently consumes the motor vehicle fuel, aircraft jet fuel, or diesel fuel, shall be entitled to a credit against his or her sales and use taxes due and payable for the period in which the prepayment was made, provided that he or she reports and pays the use tax to the board on the consumption of that fuel.",
     "(d) The amount of a prepayment paid by the retailer or a supplier or wholesaler who has consumed the motor vehicle fuel, aircraft jet fuel, or diesel fuel to the seller from whom he or she acquired the fuel shall constitute a credit against his or her sales and use taxes due and payable for the period in which the sale was made. Failure of the supplier or wholesaler to report prepayments or the supplier’s or wholesaler’s failure to comply with any other duty under this article shall not constitute grounds for denial of the credit to the retailer, supplier, or wholesaler, either on a temporary or permanent basis or otherwise. To be entitled to the credit, the retailer, supplier, or wholesaler shall retain for inspection by the board any receipts, invoices, or other documents showing the amount of sales tax prepaid to his or her supplier, together with the evidence of payment.",
     "(e) The rate of the prepayment required to be collected during the period from July 1, 1986, through March 31, 1987, shall be four cents ($0.04) per gallon of motor vehicle fuel distributed or transferred.",
     "(f) The rate of prepayment required to be collected for motor vehicle fuel, aircraft jet fuel, and diesel fuel as established by the board in effect on January 1, 2013, shall remain in effect through June 30, 2013.",
     "(g) On July 1 of each succeeding year, the prepayment rate per gallon for motor vehicle fuel, rounded to the nearest one-half of one cent ($0.005), of the required prepayment shall be established by the board based upon 80 percent of the combined state and local sales tax rate established by Sections 6051, 6051.2, 6051.3, 6051.5, 7202, and 7203.1, and Section 35 of Article XIII of the California Constitution on the arithmetic average selling price (excluding sales tax) as reported by an industry publication of all grades of gasoline sold through a self-service gasoline station. The board shall make its determination of the rate no later than March 1 of the same year as the effective date of the new rate. Immediately upon making its determination and setting of the rate, the board shall each year, no later than May 1, notify every supplier, wholesaler, and retailer of motor vehicle fuel. In the event the price of fuel decreases or increases or an exemption from sales tax for sales of fuel is enacted, and the established rate results in or could result in prepayments which consistently exceed or are significantly lower than the retailers’ sales tax liability, the board may readjust the rate.",
     "(h) On July 1 of each succeeding year, the prepayment rate per gallon for aircraft jet fuel, rounded to the nearest one-half of one cent ($0.005), shall be established by the board based upon 80 percent of the combined state and local sales tax rate established by Sections 6051, 6051.2, 6051.3, 6051.5, 7202, and 7203.1, and Section 35 of Article XIII of the California Constitution on the arithmetic average selling price (excluding sales and state excise taxes) as determined by the board based on published industry reports. The board shall make its determination of the rate no later than March 1 of the same year as the effective date of the new rate. Immediately upon making its determination and setting of the rate, the board shall each year, no later than May 1, notify every supplier, wholesaler, and retailer of aircraft jet fuel. In the event the price of aircraft jet fuel decreases or increases, and the established rate results in prepayments that consistently exceed or are significantly lower than the retailers’ sales tax liability, the board may readjust the rate.",
     "(i) On July 1 of each succeeding year, the prepayment rate per gallon for diesel fuel, rounded to the nearest one-half of one cent ($0.005), shall be established by the board based upon 80 percent of the combined state and local sales tax rate established by Sections 6051, 6051.2, 6051.3, 6051.5, 6051.8, 7202, and 7203.1, and Section 35 of Article XIII of the California Constitution on the arithmetic average selling price (excluding sales and state excise taxes) as determined by the board based on published industry reports. The board shall make its determination of the rate no later than March 1 of the same year as the effective date of the new rate. Immediately upon making its determination and setting of the rate, the board shall each year, no later than May 1, notify every supplier, wholesaler, and retailer of diesel fuel. In the event the rate of sales tax imposed on sales of diesel fuel increases or decreases or the price of diesel fuel decreases or increases, and the established rate results in or could result in prepayments that consistently exceed or are significantly lower than the retailers’ sales tax liability, the board may readjust the rate.",
     "(j) (1) Notwithstanding any other provision of this section, motor vehicle fuel sold by a supplier or wholesaler to a qualified purchaser who, pursuant to a contract with the State of California or its instrumentalities, resells that fuel to the State of California or its instrumentalities shall be exempt from the prepayment requirements.",
     "(2) A qualified purchaser who acquires motor vehicle fuel for subsequent resale to the State of California or its instrumentalities pursuant to this subdivision shall furnish to the supplier or wholesaler from whom the fuel is acquired an exemption certificate, completed in accordance with any instructions or regulations as the board may prescribe. The supplier or wholesaler shall retain the certificate in his or her records in support of the exemption. To qualify for the prepayment exemption, both of the following conditions shall apply:",
     "(A) The qualified purchaser does not take possession of the fuel at any time.",
     "(B) The fuel is delivered into storage tanks owned or leased by the State of California or its instrumentalities via facilities of the supplier or wholesaler, or by common or contract carriers under contract with the supplier or wholesaler.",
     "(3) For purposes of this subdivision, “qualified purchaser” means a wholesaler who does not have or maintain a storage facility or facilities for the purpose of selling motor vehicle fuel."]
  -- CA:6480.2@RTC6480.2.20014294
  | .fuelRecords =>
    ["(a) If the board determines that it is necessary for the efficient administration of this part, the board may require a supplier or wholesaler to provide the board with a list of purchasers to whom the motor vehicle fuel, aircraft jet fuel, or diesel fuel was sold.",
     "(b) In addition to any other reports required under this article, the board may, by rule and otherwise, require additional, other, or supplemental reports, in any form which the board may require, from suppliers or wholesalers with respect to their sales of motor vehicle fuel, aircraft jet fuel, or diesel fuel.",
     "(c) Any supplier or wholesaler who fails to comply with this section is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6480.3@RTC6480.3.20014295
  | .fuelDeadline =>
    ["The supplier or wholesaler shall file his or her prepayment form together with a remittance of the prepayment amounts, if any, required to be collected pursuant to Section 6480.1 payable to the State Board of Equalization, on or before the last day of the month following the monthly period to which the prepayment form or each prepayment relates."]
  -- CA:6480.4@RTC6480.4.20014296
  | .fuelLate =>
    ["(a) Any supplier or wholesaler who fails to make a timely remittance to the board of the prepayment amounts, if any, required pursuant to Sections 6480.1 and 6480.3 shall also pay a penalty of 10 percent of the amount of the prepayment due but not paid, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the prepayment became due and payable to the state until the date of payment.",
     "(b) The penalty amount specified in subdivision (a) shall be 25 percent if the supplier or wholesaler knowingly or intentionally fails to make a timely remittance."]
  -- CA:6480.6@RTC6480.6.20014298
  | .badAccount =>
    ["(a) The following persons who have paid prepayment amounts either directly to the board or to the person from whom the motor vehicle fuel, aircraft jet fuel, or diesel fuel was purchased shall be refunded those amounts:",
     "(1) Any person who exports the fuel for subsequent sale outside this state.",
     "(2) Any person who sells the fuel which is exempt from the sales or use tax pursuant to Sections 6352, 6357, 6381, and 6396.",
     "(3) Any person who has lost the fuel through fire, flood, theft, leakage, evaporation, shrinkage, spillage, or accident, prior to any retail sale.",
     "(4) Any supplier who has removed fuel from an approved terminal at the terminal rack, but only to the extent that the supplier can show that tax on the same amount of fuel has been paid more than one time by the same supplier.",
     "(5) Any person who is unable to collect the prepayment from the purchaser insofar as the sales of the fuel are represented by accounts which have been found to be worthless and charged off for income tax purposes, or, if the person is not required to file income tax returns, accounts which have been charged off in accordance with generally accepted accounting principles. If partial payments have been made, the payments shall be prorated between amounts due for fuel and amounts due for the related prepayment. If any of those accounts are thereafter in whole or in part collected by the seller, the gallons of fuel represented by the amounts collected shall be included in the first return filed after that collection and the amount of the prepayment thereon paid with the return.",
     "(b) In lieu of a refund, the board may authorize a credit to be taken by the person to whom the refund is due upon his or her prepayment form or sales and use tax return."]
  -- CA:6480.9@RTC6480.9.20045274
  | .farmPurchase =>
    ["(a) A person qualified under subdivision (b) may issue a certificate to a seller with respect to the amount of sales tax required to be prepaid pursuant to Section 6480.1 when purchasing diesel fuel from the seller. The certificate shall be completed in accordance with any instructions or regulations as the board may prescribe, and shall clearly specify that the person will purchase the volume of diesel fuel that the person reasonably expects he or she will sell that qualifies for the exemption under Section 6357.1. A seller that receives a properly completed certificate from a person qualified under subdivision (b) shall not be required to collect the prepayment of the retail sales tax otherwise required in Section 6480.1 on that volume of the diesel fuel sold pursuant to the certificate.",
     "(b) A person is qualified for purposes of this section if both of the following conditions are met:",
     "(1) The person sold diesel fuel that was used by the consumer in a manner that qualified, or would have qualified for an exemption under Section 6357.1, and in the prior year, those sales totaled more than 25 percent of the person’s total taxable sales.",
     "(2) The person’s sales consist primarily of either bulk deliveries of fuel or of fuel sales through a cardlock, keylock, or other unattended mechanism, or both. For purposes of the preceding sentence, “bulk deliveries” means transfers of fuel into storage tanks of 500 gallons or more.",
     "(c) A person issuing a certificate pursuant to this section is liable for sales tax that is imposed under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) and sales tax that is imposed under Section 6051.2 or 6201.2, or under Section 35 of Article XIII of the California Constitution.",
     "(d) A person issuing a certificate pursuant to this section shall be liable for sales tax on any portion of the gross receipts derived from the sale of fuel that is not sold in a manner that qualifies for an exemption under Section 6357.1.",
     "(e) A person liable for the sales tax under subdivision (c) or (d) of this section shall report and pay that sales tax with the return for the reporting period in which the person sells the fuel.",
     "(f) Any person who gives a certificate pursuant to this section for purchases of diesel fuel that he or she knows at the time of purchase do not qualify for the exemption from the prepayment pursuant to this section for the purpose of evading payment of the prepayment of the retail sales tax is guilty of a misdemeanor punishable as provided in Section 7153. In addition, the person shall be liable to the state for a penalty of one thousand dollars ($1,000) for each certificate issued for personal gain or to evade the payment of taxes."]
  -- CA:6480.7@RTC6480.7.20014299
  | .supplierGuarantee =>
    ["(a) The board may require any supplier or wholesaler subject to this article to place with the board any security that the board determines is necessary to ensure compliance with this article. The amount of the security shall be fixed by the board but shall not be greater than three times the estimated average liability of suppliers or wholesalers required to file returns for monthly periods, determined in any manner that the board deems proper, or five hundred thousand dollars ($500,000), whichever amount is less. These amounts apply regardless of the type of security placed with the board. The amount of the security may be increased or decreased by the board subject to the maximum amounts. The security required pursuant to this section is in addition to the bond or bonds required pursuant to Section 7486.",
     "(b) The board may sell the security at public auction if it becomes necessary to so do in order to recover any tax or any amount required to be collected or penalty due. Notice of the sale may be served upon the person who placed the security personally or by mail. If service is by mail, service shall be made in the manner prescribed for service of a notice of a deficiency determination and shall be addressed to the person at his or her address as it appears in the records of the board. However, security in the form of a bearer bond issued by the United States or the State of California which has a prevailing market price may be sold by the board at a private sale at a price not lower than the prevailing market price thereof. Upon any sale, any surplus above the amounts due shall be returned to the supplier or wholesaler who placed the security."]
  -- CA:6701@RTC6701.202449914
  | .sellerGuarantee =>
    ["The department, whenever it deems it necessary to ensure compliance with this part, may require any person subject thereto, to place with it any security that the department may determine. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the department in trust to be used solely in the manner provided by this section and Section 6815. The amount of the security shall be fixed by the department but, except as noted below, shall not be greater than twice the estimated average liability of persons filing returns for quarterly periods or three times the estimated average liability of persons required to file returns for monthly periods, determined in the manner that the department deems proper, or fifty thousand dollars ($50,000), whichever amount is the lesser. In case of a person who, pursuant to Section 6070 of this part, has been given notice of hearing to show cause why their permit or permits should not be revoked, or a person whose permit or permits has been revoked or suspended, the amount of the security shall not be greater than three times the average liability of persons filing returns for quarterly periods or five times the average liability of persons required to file returns for monthly periods, or fifty thousand dollars ($50,000), whichever amount is the lesser. The limitations herein provided apply regardless of the type of security placed with the department. The amount of the security may be increased or decreased by the department subject to the limitations herein provided. Security held by the department shall be released after a three-year period in which the person has filed all returns and paid all tax to the state or any amount of tax required to be collected and paid to the state within the time required. The department may sell the security at public auction if it becomes necessary to do so in order to recover any tax or any amount required to be collected, interest, or penalty due. Notice of the sale may be served upon the person who placed the security in the manner prescribed for service of a notice of a deficiency determination. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:6815@RTC6815.19665
  | .closingGuarantee =>
    ["If at the time a business is discontinued the board holds security pursuant to Section 6701 in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions, such security when applied to the account of the taxpayer shall be deemed to be a payment on account of any liability of the taxpayer to the board on the date the business is discontinued."]
  -- CA:6481@RTC6481.19849303
  | .authority =>
    ["If the board is not satisfied with the return or returns of the tax or the amount of tax, or other amount, required to be paid to the state by any person, it may compute and determine the amount required to be paid upon the basis of the facts contained in the return or returns or upon the basis of any information within its possession or that may come into its possession. One or more deficiency determinations may be made of the amount due for one or for more than one period. When a business is discontinued a determination may be made at any time thereafter, within the periods specified in Section 6487, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:6484@RTC6484.194136
  | .careless =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 per cent of the amount of the determination shall be added thereto."]
  -- CA:6485@RTC6485.194136
  | .fraud =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 per cent of the amount of the determination shall be added thereto."]
  -- CA:6485.1@RTC6485.1.198414906
  | .foreignPlate =>
    ["Any purchaser of a vehicle, vessel, or aircraft who registers it outside the State of California for the purpose of evading the payment of taxes due under this part shall be liable for a penalty of 50 percent of any tax determined to be due on the sales price of the vehicle, vessel, or aircraft."]
  -- CA:6511@RTC6511.19849304
  | .noReport =>
    ["If any person fails to make a return, the board shall make an estimate of the amount of the gross receipts of the person, or, as the case may be, of the amount of the total sales price of tangible personal property sold or purchased by the person, the storage, use, or other consumption of which in this state is subject to the use tax. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the board’s possession or may come in its possession. Upon the basis of this estimate the board shall compute and determine the amount of tax or other amount required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one period. When a business is discontinued a determination may be made at any time thereafter, within the periods specified in Section 6487, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:6514@RTC6514.1941247
  | .noReportFraud =>
    ["If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 per cent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 per cent penalty provided in Section 6511."]
  -- CA:6514.1@RTC6514.1.198414907
  | .noReportPlate =>
    ["Any purchaser of a vehicle, vessel, or aircraft who registers it outside the State of California for the purpose of evading the payment of taxes due under this part shall be liable for a penalty of 50 percent of any tax determined to be due on the sales price of the vehicle, vessel, or aircraft."]
  -- CA:6536@RTC6536.19849306
  | .immediate =>
    ["If the board believes that the collection of any tax or any amount of tax required to be collected and paid to the state or of any determination or other amount required to be paid to the state will be jeopardized by delay, it shall thereupon make a determination of the tax or amount of tax required to be collected or other amount, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:6482@RTC6482.198410203
  | .assessInterest =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:6483@RTC6483.194136
  | .crossPeriod =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 6591 and 6907."]
  -- CA:6512@RTC6512.194136
  | .noReportOffset =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 6591 and 6907."]
  -- CA:6513@RTC6513.198410204
  | .noReportInterest =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:6487@RTC6487.20244993
  | .yearsNotice =>
    ["(a) For taxpayers filing returns, other than a return filed pursuant to Section 6452.1, on other than an annual basis, except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined.",
     "(b) For taxpayers filing returns on an annual basis, except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the one-year period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the calendar month following the one-year period for which the amount is proposed to be determined.",
     "(c) The limitation specified in this section does not apply in case of a sales tax proposed to be determined with respect to sales of property for the storage, use, or other consumption of which notice of a deficiency determination has been or is served pursuant to subdivision (a) or (b) or pursuant to Section 6486, 6515, or 6536. The limitation specified in this section does not apply in case of an amount of use tax proposed to be determined with respect to storage, use, or other consumption of property for the sale of which notice of a deficiency determination has been or is served pursuant to subdivision (a) or (b) or pursuant to Section 6486, 6515, or 6536."]
  -- CA:6487.05@RTC6487.05.20244994
  | .outRetailer =>
    ["(a) Notwithstanding Section 6487, the period during which a deficiency determination may be served to a qualifying retailer is limited to three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined. For purposes of this section, a “qualifying retailer” is a retailer that meets all of the following conditions:",
     "(1) The retailer is located outside this state, and has not previously registered with the department.",
     "(2) The retailer is engaged in business in this state, as defined in Section 6203.",
     "(3) The retailer voluntarily registers with the department.",
     "(4) The retailer has not been previously contacted by the department or its agents regarding the provisions of Section 6203.",
     "(5) As determined by the department, the retailer’s failure to file a return or failure to report or pay the tax or amount due required by law was due to reasonable cause and was not a result of negligence or intentional disregard of the law, or because of fraud or an intent to evade the provisions of this part.",
     "(b) If the department or its designee finds that the retailer’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the retailer’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the retailer shall be relieved of the penalties imposed pursuant to this part. Any retailer seeking relief of penalty shall file a statement under penalty of perjury setting forth the facts upon which they base their claim for relief."]
  -- CA:6487.06@RTC6487.06.20244995
  | .localBuyer =>
    ["(a) Notwithstanding Section 6487, the period during which a deficiency determination may be served to a qualifying purchaser is limited to three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined.",
     "(b) For purposes of this section, a “qualifying purchaser” is a person that voluntarily files an individual use tax return for tangible personal property that is purchased from a retailer outside of this state for storage, use, or other consumption in this state, and that meets all of the following conditions:",
     "(1) The purchaser resides or is located within this state and has not previously done any of the following:",
     "(A) Registered with the department.",
     "(B) Filed an individual use tax return with the department.",
     "(C) Reported an amount on their individual California income tax return.",
     "(2) The purchaser is not engaged in business in this state as a retailer, as defined in Section 6015.",
     "(3) The purchaser has not been contacted by the department regarding failure to report the use tax imposed by Section 6202.",
     "(4) The department has made a determination that the purchaser’s failure to file an individual use tax return or to otherwise report or pay the use tax imposed by Section 6202 was due to reasonable cause and was not caused by reason of negligence, intentional disregard of the law, or by an intent to evade the taxes imposed by this part.",
     "(c) If the department makes a determination that the purchaser’s failure to timely report or remit the taxes imposed by this part is due to reasonable cause or due to circumstances beyond the purchaser’s control, the purchaser may be relieved of any penalties imposed by this part. Any purchaser seeking relief from penalties imposed by this part shall file a statement, signed under penalty of perjury, setting forth the facts that form the basis for the claim for relief.",
     "(d) This section shall not apply to purchases of vehicles, vessels, or aircraft as defined in Article 1 (commencing with Section 6271) of Chapter 3.5."]
  -- CA:6487.07@RTC6487.07.2019349
  | .stored2019 =>
    ["(a) Notwithstanding Section 6487, a deficiency determination may be issued to a qualifying retailer only for those liabilities arising under this part for sales made on and after April 1, 2016.",
     "(b) For purposes of this section, a “qualifying retailer” is a retailer that meets all of the following conditions:",
     "(1) The retailer is not registered or has not registered with the department under this part prior to December 1, 2018.",
     "(2) The retailer had not filed sales or use tax returns or made sales or use tax payments prior to being contacted by the department.",
     "(3) The retailer voluntarily registers under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201), as applicable, files completed tax returns for all tax reporting periods for which a determination may be issued under this section, within 90 days after the effective date of this act, and pays in full the taxes due or applies for an installment agreement, but only if final payment under the terms of that installment payment agreement is paid no later than December 31, 2021.",
     "(4) The retailer is or was engaged in business in this state solely because the retailer used a marketplace facilitator, as defined in Section 6041, to facilitate sales for delivery in this state and the marketplace facilitator stored the retailer’s inventory in this state.",
     "(c) A qualifying retailer shall be relieved of the penalties imposed pursuant to this part with respect to sales made from April 1, 2016, to March 31, 2019, inclusive."]
  -- CA:6487.1@RTC6487.1.20244996
  | .estateDemand =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:6487.2@RTC6487.2.20244997
  | .oldPartner =>
    ["(a) A notice of determination issued pursuant to Section 6486, 6515, or 6536 to an individual who was a general partner, as shown on the department’s records, and who, prior to the period covered by the determination, withdrew from the partnership, causing a change in ownership, and failed to notify the department, shall be served within four years after the last day of the calendar month following the quarterly period in which the change of ownership occurred.",
     "(b) An individual who was a general partner, as shown on the department’s records, who withdraws from a partnership without notifying the department of the change in ownership, shall not be liable for any unpaid, self-assessed liability of the partnership that becomes due at least three years after the last day of the calendar month following the quarterly period in which the change in ownership occurred.",
     "(c) Subdivisions (a) and (b) shall not apply to either of the following:",
     "(1) Cases of fraud or intent to evade this part or other administrative or interpretive regulations.",
     "(2) Any partners who retain an ownership interest in a corporation that is a successor to the partnership.",
     "(d) For purposes of this part, change in ownership means that a new “person,” as defined in Section 6005, is created by the action of the former owner by means of a sale, an incorporation, an addition or elimination of one or more partners, or the termination of a spouse’s ownership or community property interest due to legal separation or divorce.",
     "(e) For purposes of this section, “individual” includes only natural persons."]
  -- CA:6487.3@RTC6487.3.20244998
  | .spousalLimit =>
    ["(a) (1) For persons that elect to report qualified use tax in accordance with Section 6452.1, except in the case of fraud, intent to avoid this part or authorized rules and regulations issued by the department, or the gross understatement of qualified use taxes, every notice of a deficiency determination with respect to the qualified use tax shall be served within three years after the last day for which an acceptable tax return is due or filed, whichever occurs later.",
     "(2) In the case of a gross understatement of qualified use tax, every notice of a deficiency determination with respect to the qualified use tax shall be served within six years after the last day for which an acceptable tax return is due or filed, whichever occurs later.",
     "(3) For purposes of this subdivision, a “gross understatement of qualified use tax” is a deficiency that is in excess of 25 percent of the amount of qualified use tax reported on a person’s acceptable tax return. In the case of married individuals filing separate California personal income tax returns, the total amount of qualified use tax reported will be considered in determining whether there is a gross understatement of qualified use tax.",
     "(4) For purposes of this section, “acceptable tax return” means a timely filed original return that is filed pursuant to Article 1 (commencing with Section 18501), Article 2 (commencing with Section 18601), Section 18633, Section 18633.5 of Chapter 2 (commencing with Section 18501) of Part 10.2, or Article 3 (commencing with Section 23771) of Chapter 4 of Part 11.",
     "(b) This section applies to reporting of purchases of tangible personal property made on or after January 1, 2010, in taxable years beginning on or after January 1, 2010."]
  -- CA:6488@RTC6488.20244999
  | .writtenConsent =>
    ["If before the expiration of the time prescribed in Section 6487 for serving a notice of deficiency determination the taxpayer has consented in writing to service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:6486@RTC6486.20244992
  | .properDelivery =>
    ["The department shall give to the retailer or person storing, using, or consuming tangible personal property written notice of its determination. The notice shall be served in one of the following manners:",
     "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the retailer or person storing, using, or consuming tangible personal property at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
     "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision is complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
     "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
     "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
     "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
     "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:6515@RTC6515.202449910
  | .noticeEstimate =>
    ["Promptly after making its determination, the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:6539@RTC6539.202449911
  | .noticeJeopardy =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:6566@RTC6566.202449912
  | .noticeDecision =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:6561@RTC6561.1982454149
  | .thirtyDays =>
    ["Any person against whom a determination is made under Article 2 (commencing with Section 6481) or 3 (commencing with Section 6511) or any person directly interested may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of that period."]
  -- CA:6562@RTC6562.194136
  | .reconsideration =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:6564@RTC6564.194136
  | .orderFinal =>
    ["The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof."]
  -- CA:6565@RTC6565.194136
  | .finalDebt =>
    ["All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 per cent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:6563@RTC6563.198417281
  | .claimIncrease =>
    ["(a) The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 6485 or Section 6514 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted during one of the following applicable periods:",
     "(1) In the case of any taxpayer whose reported gross receipts and total sales price of property sold or purchased by him or her is less than ten million dollars ($10,000,000) in each calendar quarter of the period or periods to which the determination applies, within three years after the first deficiency determination or within three years after the time tax records requested by the board were made available, whichever is later.",
     "(2) In the case of any other taxpayer, within eight years after the first deficiency determination or within eight years after the time tax records requested by the board were made available, whichever is later.",
     "(b) If the taxpayer and the board mutually agree, the time limits specified in subdivision (a) may be waived.",
     "(c) The board shall specify the information on which it bases its increase."]
  -- CA:6537@RTC6537.194136
  | .jeopardyFinal =>
    ["If the amount specified in the determination is not paid within 10 days after service of notice thereof upon the person against whom the determination is made, the amount becomes final at the expiration of the 10 days, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and the interest provided in Section 6591 shall attach to the amount of the tax or the amount of the tax required to be collected."]
  -- CA:6538@RTC6538.194136
  | .securityPetition =>
    ["The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board within 10 days after the service upon him of notice of the determination. The person shall also within the 10-day period deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 6701."]
  -- CA:6538.5@RTC6538.5.1977329
  | .administrativeReview =>
    ["In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
     "(a) To establish that the determination is excessive; or",
     "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person; or",
     "(c) To request the release of all or a part of the property to the person; or",
     "(d) To request a stay of collection activities.",
     "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 6538, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 6537 relating to the finality date of the determination or to penalty or interest."]
  -- CA:6702@RTC6702.19845621
  | .depositFrozen =>
    ["(a) If any person is delinquent in the payment of the amount required to be paid by him or her or in the event a determination has been made against him or her which remains unpaid, the board may, not later than three years after the payment became delinquent, or within 10 years after the last recording of an abstract under Section 6738 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the delinquent, or person against whom a determination has been made which remains unpaid, or owing any debts to the delinquent or that person. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller. After receiving the notice the persons so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier. All persons so notified shall forthwith after receipt of the notice advise the board of all those credits, other personal property, or debts in their possession, under their control, or owing by them.",
     "(b) If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or a state or federal savings and loan association or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the notice to be effective shall state the amount, interest, and penalty due from the person, and shall be delivered or mailed to the branch or office of the bank or a state or federal savings and loan association at which the deposit is carried or at which the credits or personal property is held. A bank, state or federal savings and loan association, or a state or federal credit union withholding any deposit or other credits or personal property required to be withheld in which the delinquent taxpayer and another person or persons have an interest, or held in the name of a third party or parties in which the delinquent taxpayer is ultimately determined to have no interest, is not liable therefor to any of the persons who have an interest in the deposit or other credits or personal property unless the deposit or other credits or personal property is released or transferred to the delinquent taxpayer.",
     "(c) In the case of a deposit or other credits or personal property for which the transfer or other disposition is prevented, the depository institution required to prevent transfer or other disposition shall send a notice by first-class mail to each person named on a deposit, other credits, or personal property included in the notice from the board, provided a current address for each person is available to the institution. This notice shall inform each person as to the reason for preventing transfer or disposition of the deposit or other credits or personal property, the amount thereof which is prevented from transfer or other disposition, and the date by which that amount is to be remitted to the board. An institution may assess the deposit or other credits or personal property of each person receiving this notice a reasonable service charge not to exceed three dollars ($3).",
     "(d) Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the aggregate amount of deposits, credits, or personal property to be withheld shall be an amount equal to two times the amount of the tax, interest, or penalty due from the person. If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of that transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:6703@RTC6703.20224747
  | .recurringLevy =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the department may by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any credits or other personal property belonging to a retailer or other person liable for any amount under this part to withhold from such credits or other personal property the amount of any tax, interest, or penalties due from such retailer or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at such times as it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution.",
     "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
     "(c) The amount required to be withheld is the lesser of the following:",
     "(1) The amount due stated on the notice.",
     "(2) The amount of each payment due or becoming due to the retailer or other person liable during the period of the levy.",
     "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
     "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, mineral or other natural rights.",
     "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the retailer or other person liable for the tax.",
     "(3) Any other payments or credits due or becoming due the retailer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
     "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:6704@RTC6704.200010523
  | .employerLiable =>
    ["(a) Notwithstanding Article 7 (commencing with Section 706.151) of Chapter 5 of Title 9 of Part 2 of the Code of Civil Procedure, if the board determines upon receiving information from a retailer or other person liable for any amount under this part that the person’s employer withheld earnings for taxes pursuant to Section 6703 and failed to remit the withheld earnings to the board, the employer shall be liable for the amount not remitted. The board’s determination shall be based on payroll documents or other substantiating evidence furnished by the person liable for the tax.",
     "(b) Upon its determination, the board shall mail notice to the employer at its last known address that upon failure to remit the withheld earnings to the board within 15 days of the date of its notice to the employer, the employer shall be liable for that amount which was withheld and not remitted.",
     "(c) If the employer fails to remit the amount withheld to the board upon notice, that amount for which the employer is liable shall be determined, collected, and paid as though it were a tax deficiency. The amount may be assessed at any time prior to seven years from the first day that the unremitted amount, in the aggregate, was first withheld. Interest shall accrue on that amount from the first day that the unremitted amount, in the aggregate, was first withheld.",
     "(d) When the determination against the employer is final and due and payable, the person’s account shall be immediately credited with an amount equal to that determined amount as though it were a payment received by the board on the first date that the unremitted amount, in the aggregate, was first withheld by the employer.",
     "(e) Collection against the person liable for the tax is stayed for both the following amount and period:",
     "(1) An amount equal to the amount determined by the board under subdivision (a).",
     "(2) The earlier of the time the credit is applied to the person’s account pursuant to subdivision (d) or the determination against the employer is withdrawn or revised and the person is notified by the board thereof.",
     "(f) If under this section an amount that was withheld and not remitted to the board is final and due and payable by the employer and credited to the person’s account, this remedy shall be the exclusive remedy for the person to recover that amount from the employer.",
     "(g) This section shall apply to determinations made by the board on or after the effective date of the act adding this section."]
  -- CA:6711@RTC6711.198060015
  | .sueToCollect =>
    ["At any time within three years after any tax or any amount of tax required to be collected becomes due and payable and at any time within three years after the delinquency of any tax or any amount of tax required to be collected, or within the period during which a lien is in force as the result of the recording of an abstract under Section 6738 or the recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of the State of California to collect the amount delinquent together with penalties and interest."]
  -- CA:6712@RTC6712.194136
  | .attorneyGeneral =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:6713@RTC6713.19741516
  | .attachment =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:6714@RTC6714.194136
  | .presumptive =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the tax or the amount of tax, of the delinquency of the amounts set forth, and of the compliance by the board with all the provisions of this part in relation to the computation and determination of the amounts."]
  -- CA:6715@RTC6715.194136
  | .serveRetailer =>
    ["In any action relating to the use tax brought under this part process may be served according to the Code of Civil Procedure and the Civil Code of this State or may be served upon any agent or clerk in this State employed by any retailer in a place of business maintained by the retailer in this State. In the latter case a copy of the process shall forthwith be sent by registered mail to the retailer at his principal or home office."]
  -- CA:6736@RTC6736.200329642.5
  | .certificateDebt =>
    ["If any amount required to be paid to the state under this part is not paid when due, the board may, within 10 years after the amount is due, file in the office of the Clerk of the Superior Court of Sacramento County, or any county, a certificate specifying the amount required to be paid, interest and penalty due, the name and address as it appears on the records of the board of the person liable, the compliance of the board with this part in relation to the determination of the amount required to be paid, and a request that judgment be entered against the person in the amount required to be paid, together with interest and penalty as set forth in the certificate."]
  -- CA:6737@RTC6737.200329642.7
  | .entryDebt =>
    ["The clerk of the court immediately upon the filing of the certificate shall enter a judgment for the people of the State of California against the person in the amount required to be paid, together with interest and penalty as set forth in this certificate. The clerk of the court may file the judgment in a loose-leaf book entitled, “Special Judgments for State Retail Sales or Use Tax.”"]
  -- CA:6738@RTC6738.200329642.9
  | .countyDebt =>
    ["An abstract of the judgment or a copy of the judgment may be filed for record with the county recorder of any county. From the time of the filing, the amount required to be paid, together with the interest and penalty set forth constitutes a lien upon all the real property in the county owned by the person liable until the lien acquired by that person expires. The lien has the force, effect, and priority of a judgment lien and shall continue for 10 years from the date of the judgment so entered by the clerk of the court unless sooner released or otherwise discharged. The lien may, within 10 years from the date of the judgment, or within 10 years from the date of the last extension of the lien, be extended by filing for record in the office of the county recorder of any county an abstract or copy of the judgment. From the time of filing the lien shall be extended to the property in the county for 10 years unless sooner released or otherwise discharged."]
  -- CA:6739@RTC6739.194136
  | .saleProcess =>
    ["Execution shall issue upon the judgment upon request of the board in the same manner as execution may issue upon other judgments, and sales shall be held under such execution as prescribed in the Code of Civil Procedure."]
  -- CA:6740@RTC6740.198060015.5
  | .lienRelease =>
    ["(a) If the board determines that the amount of tax, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the tax, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
     "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
     "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that such property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:6756@RTC6756.198060016
  | .personalServices =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
     "(a) Whenever the person is insolvent.",
     "(b) Whenever the person makes a voluntary assignment of his assets.",
     "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
     "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
     "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
     "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:6757@RTC6757.19949037
  | .lienDate =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. The lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
     "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
     "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent;",
     "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board;",
     "(3) For amounts determined under Section 6536 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued;",
     "(4) For all other amounts, the date the assessment is final.",
     "(c) The lien provided by this section shall not arise during any period that Section 362 of the United States Bankruptcy Code applies to the person against whom the lien would otherwise apply."]
  -- CA:6776@RTC6776.1998931446
  | .issueWrit =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 6738 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff, marshal, or the Department of the California Highway Patrol and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution and shall be levied within five working days following receipt of the warrant."]
  -- CA:6777@RTC6777.1998931447
  | .payCosts =>
    ["The board may pay or advance to the sheriff, marshal, or the Department of the California Highway Patrol, the same fees, commissions, and expenses for services as are provided by law for similar services rendered pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:6778@RTC6778.194136
  | .collectCosts =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:6796@RTC6796.1943889
  | .takeAssets =>
    ["At any time within three years after any person is delinquent in the payment of any amount, the board may forthwith collect the amount in the following manner: The board shall seize any property, real or personal, of the person and sell the property, or a sufficient part of it, at public auction to pay the amount due together with any interest or penalties imposed for the delinquency and any costs incurred on account of the seizure and sale.",
     "Any seizure made to collect a sales tax due shall be only of property of the retailer not exempt from execution under the provisions of the Code of Civil Procedure."]
  -- CA:6797@RTC6797.199015284
  | .announceSale =>
    ["Notice of the sale and the time and place thereof shall be given to the delinquent person and to all persons who have an interest of record in the property in writing at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the person, in case of a sale for use taxes due, at his or her last known address or place of business, and, in case of a sale for sales taxes due, at his or her last known residence or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
     "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
     "(b) One conspicuous place on the property.",
     "The notice shall contain a description of the property to be sold, a statement of the amount due, including taxes, interest, penalties, and costs, the name of the delinquent, and the further statement that unless the amount due is paid on or before the time fixed in the notice for the sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:6798@RTC6798.194136
  | .auctionTitle =>
    ["At the sale the board shall sell the property in accordance with law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests the interest or title of the person liable for the amount in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the person liable for the amount."]
  -- CA:6799@RTC6799.199686014
  | .auctionRemainder =>
    ["If upon the sale the moneys received exceed the total of all amounts, including interest, penalties, and costs due the state, the board shall return the excess to the person liable for the amounts and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the person liable for the amount is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the person liable for the amount, his or her heirs, successors, or assigns."]
  -- CA:6811@RTC6811.1963613
  | .stockPurchased =>
    ["If any person liable for any amount under this part sells out his business or stock of goods or quits the business, his successors or assigns shall withhold sufficient of the purchase price to cover such amount until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:6812@RTC6812.19912367
  | .buyerDebt =>
    ["(a) If the purchaser of a business or stock of goods fails to withhold from the purchase price as required, he or she becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price, valued in money.",
     "(b) (1) Within 60 days after the latest of the dates specified in paragraph (2), the board shall either issue the certificate or mail notice, to the purchaser at his or her address as it appears on the records of the board, of the amount that must be paid as a condition of issuing the certificate.",
     "(2) For purposes of paragraph (1), the latest of the following dates shall apply:",
     "(A) The date the board receives a written request from the purchaser for a certificate.",
     "(B) The date of the sale of the business or stock of goods.",
     "(C) The date the former owner’s records are made available for audit.",
     "(c) Failure of the board to mail the notice referred to in subdivision (b) will release the purchaser from any further obligation to withhold from the purchase price as above provided. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business or stock of goods."]
  -- CA:6813@RTC6813.1978827
  | .secureDebt =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board. Such security is not subject to the limitations contained in Section 6701."]
  -- CA:6814@RTC6814.19897684
  | .enforceBuyer =>
    ["(a) The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of a deficiency determination, not later than three years after the date the board is notified of the purchase of the business or stock of goods. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 6561) of Chapter 5 of this part. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. The provisions of this chapter with respect to the collection of any amount required to be paid under this part shall apply when the notice becomes final.",
     "(b) (1) If the board finds that a successor’s failure to withhold a sufficient amount of the purchase price to cover the amount owed by the former owner is due to reasonable cause and circumstances beyond the successor’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, the successor may be relieved of any penalty included in the notice of successor liability.",
     "(2) Any successor seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:6829@RTC6829.202449915
  | .companyOfficer =>
    ["(a) Upon the termination, dissolution, or abandonment of the business of a corporation, partnership, limited partnership, limited liability partnership, or limited liability company, any officer, member, manager, partner, or other person having control or supervision of, or who is charged with the responsibility for the filing of returns or the payment of tax, or who is under a duty to act for the corporation, partnership, limited partnership, limited liability partnership, or limited liability company in complying with any requirement of this part, shall, notwithstanding any provision in the Corporations Code to the contrary, be personally liable for any unpaid taxes and interest and penalties on those taxes, if the officer, member, manager, partner, or other person willfully fails to pay or to cause to be paid any taxes due from the corporation, partnership, limited partnership, limited liability partnership, or limited liability company pursuant to this part.",
     "(b) The officer, member, manager, partner, or other person shall be liable only for taxes that became due during the period they had the control, supervision, responsibility, or duty to act for the corporation, partnership, limited partnership, limited liability partnership, or limited liability company described in subdivision (a), plus interest and penalties on those taxes.",
     "(c) Personal liability may be imposed pursuant to this section, only if the department can establish that the corporation, partnership, limited partnership, limited liability partnership, or limited liability company had included tax reimbursement in the selling price of, or added tax reimbursement to the selling price of, tangible personal property sold in the conduct of its business, or when it can be established that the corporation, partnership, limited partnership, limited liability partnership, or limited liability company consumed tangible personal property and failed to pay the tax to the seller or has included use tax on the billing and collected the use tax or has issued a receipt for the use tax and failed to report and pay use tax.",
     "(d) For purposes of this section, “willfully fails to pay or to cause to be paid” means that the failure was the result of an intentional, conscious, and voluntary course of action.",
     "(e) Except as provided in subdivision (f), the sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 5 (commencing with Section 6451) and Chapter 6 (commencing with Section 6701).",
     "(f) A notice of deficiency determination under this section shall be served within three years after the last day of the calendar month following the quarterly period in which the department obtains actual knowledge, through its audit or compliance activities, or by written communication by the business or its representative, of the termination, dissolution, or abandonment of the business of the corporation, partnership, limited partnership, limited liability partnership, or limited liability company, or, within eight years after the last day of the calendar month following the quarterly period in which the corporation, partnership, limited partnership, limited liability partnership, or limited liability company business was terminated, dissolved, or abandoned, whichever period expires earlier. If a business or its representative files a notice of termination, dissolution, or abandonment of its business with a state or local agency other than the department, this filing shall not constitute actual knowledge by the department under this section."]
  -- CA:6829.5@RTC6829.5.202610363
  | .newCompanyUse =>
    ["(a) Any officer, manager, partner, beneficial owner, or member of a shell company, as that term is defined in Section 6248, shall, notwithstanding any provision in the Corporations Code, be personally liable for any unpaid taxes, and any interest and penalties on those taxes, due under this part on the purchase of a vehicle, vessel, or aircraft.",
     "(b) Personal liability may be imposed pursuant to this section only if the department can establish that the shell company stored, used, or otherwise consumed the vehicle, vessel, or aircraft in this state within 12 months from the date of purchase and failed to pay the tax to the seller or to remit the tax to the department or the Department of Motor Vehicles.",
     "(c) Except as provided in subdivision (d), the sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 5 (commencing with Section 6451) and Chapter 6 (commencing with Section 6701).",
     "(d) A notice of deficiency determination under this section shall be served within three years after the last day of the calendar month following the quarterly period in which the department obtains actual knowledge, through its audit or compliance activities, that the shell company stored, used, or consumed the vehicle, vessel, or aircraft in this state."]
  -- CA:6832@RTC6832.200010523.5
  | .planTerms =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
     "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
     "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
     "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
     "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the due date of the tax, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 6565."]
  -- CA:6832.5@RTC6832.5.19999291.5
  | .planStatement =>
    ["On or before July 1, 2000, the board shall provide each taxpayer who has an installment payment agreement in effect under Section 6832 with an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:6832.6@RTC6832.6.200010524
  | .planNotice =>
    ["In the case of liability for use tax arising from the board’s auxiliary collection provisions pursuant to Article 3 (commencing with Section 6291) of Chapter 3.5, or use tax liability arising from purchases described in Section 6405, the board shall provide notice to purchasers in simple and nontechnical language of its authorization under Section 6832 to enter into an agreement to accept the payment of use tax in installments. The notice shall be mailed to purchasers concurrently with the mailing of the return, notice of determination, or notice of redetermination."]
  -- CA:6826@RTC6826.194136
  | .controllerRecords =>
    ["The board shall report to the Controller the amount of collections under this part, and he shall keep a record thereof."]
  -- CA:6827@RTC6827.194136
  | .multipleRemedies =>
    ["The remedies of the State provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the State to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:6828@RTC6828.194136
  | .actForPeople =>
    ["In all proceedings under this chapter the board may act on behalf of the people of the State of California."]
  -- CA:6830@RTC6830.199555510
  | .privateCollection =>
    ["(a) For the purpose of identifying persons or businesses who may owe taxes or other amounts, or for the purpose of collecting taxes, interest, additions to tax, and penalties, the board may enter into agreement with one or more private persons, companies, associations, or corporations providing these services outside this state with respect to the identification of persons or businesses who may owe taxes or other amounts, or the collection of taxes, interest, additions to tax, and penalties. The agreement may provide, at the discretion of the board, the rate of payment and the manner in which compensation for services shall be paid. The compensation may be added to the amount required to be identified or collected by the collection agency or provider of these services from the tax debtor. The board shall provide the necessary information for the contractor to fulfill its obligation under that agreement.",
     "(b) With the approval of the board, the contractor may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the board."]
  -- CA:6831@RTC6831.199610034.5
  | .assetsUnderFirm =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for a seller’s permit, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:6833@RTC6833.202143215
  | .recoveryFee =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
     "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
     "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
     "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
     "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
     "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
     "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:6834@RTC6834.20235112
  | .sendPayrollOrder =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
     "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
     "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
     "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
     "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:6835@RTC6835.20114556
  | .delegation =>
    ["(a) The board may enter into an agreement with the Internal Revenue Service or any other state imposing a sales and use tax, or a similar tax, for the purpose of collecting delinquent tax debts with respect to amounts assessed or imposed under this part, provided the agreements do not cause the net displacement of civil service employees. The agreement may provide, at the discretion of the board, the rate of payment and the manner in which compensation for services shall be paid.",
     "(b) At the discretion of the board, the Internal Revenue Service or the other state collecting the tax debt pursuant to subdivision (a) may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the board.",
     "(c) For purposes of this section, “displacement” includes layoff, demotion, involuntary transfer to a new class, involuntary transfer to a new location requiring a change of residence, and time base reductions. “Displacement” does not include changes in shifts or days off, nor does it include reassignment to any other position within the same class and general location."]
  -- CA:6850@RTC6850.20114557
  | .collectOtherDebt =>
    ["(a) The board may enter into an agreement to collect any delinquent tax debt due to the Internal Revenue Service or any other state imposing a sales and use tax, or similar tax, if, pursuant to Section 6835, the Internal Revenue Service or such a state has entered into an agreement to collect delinquent tax debts due to the board.",
     "(b) Upon written notice to the debtor from the board, any amount referred to the board under subdivision (a) shall be treated as final and due and payable to the State of California, and shall be collected from the debtor by the board in any manner authorized under the law for collection of a delinquent sales and use tax liability, including, but not limited to, the recording of a notice of state tax lien under Article 2 (commencing with Section 7170) of Chapter 14 of Division 7 of Title 1 of the Government Code, and the issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
     "(c) This part shall apply to amounts referred under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
     "(d) The activities required to implement and administer this section shall not interfere with the primary mission of the board to administer this part.",
     "(e) In no event shall a collection under this section be construed as a payment of sales and use taxes imposed under this part, or in accordance with Part 1.5 (commencing with Section 7200), or Part 1.6 (commencing with Section 7251), of Division 2."]
  -- US:6511
  | .usRefund =>
    ["Claim for credit or refund of an overpayment of any tax imposed by this title in respect of which tax the taxpayer is required to file a return shall be filed by the taxpayer within 3 years from the time the return was filed or 2 years from the time the tax was paid, whichever of such periods expires the later, or if no return was filed by the taxpayer, within 2 years from the time the tax was paid. Claim for credit or refund of an overpayment of any tax imposed by this title which is required to be paid by means of a stamp shall be filed by the taxpayer within 3 years from the time the tax was paid.",
     "No credit or refund shall be allowed or made after the expiration of the period of limitation prescribed in subsection (a) for the filing of a claim for credit or refund, unless a claim for credit or refund is filed by the taxpayer within such period.",
     "If the claim was filed by the taxpayer during the 3-year period prescribed in subsection (a), the amount of the credit or refund shall not exceed the portion of the tax paid within the period, immediately preceding the filing of the claim, equal to 3 years plus the period of any extension of time for filing the return. If the tax was required to be paid by means of a stamp, the amount of the credit or refund shall not exceed the portion of the tax paid within the 3 years immediately preceding the filing of the claim.",
     "If the claim was not filed within such 3-year period, the amount of the credit or refund shall not exceed the portion of the tax paid during the 2 years immediately preceding the filing of the claim.",
     "If no claim was filed, the credit or refund shall not exceed the amount which would be allowable under subparagraph (A) or (B), as the case may be, if claim was filed on the date the credit or refund is allowed.",
     "If an agreement under the provisions of section 6501(c)(4) extending the period for assessment of a tax imposed by this title is made within the period prescribed in subsection (a) for the filing of a claim for credit or refund—",
     "The period for filing claim for credit or refund or for making credit or refund if no claim is filed, provided in subsections (a) and (b)(1), shall not expire prior to 6 months after the expiration of the period within which an assessment may be made pursuant to the agreement or any extension thereof under section 6501(c)(4).",
     "If a claim is filed, or a credit or refund is allowed when no claim was filed, after the execution of the agreement and within 6 months after the expiration of the period within which an assessment may be made pursuant to the agreement or any extension thereof, the amount of the credit or refund shall not exceed the portion of the tax paid after the execution of the agreement and before the filing of the claim or the making of the credit or refund, as the case may be, plus the portion of the tax paid within the period which would be applicable under subsection (b)(2) if a claim had been filed on the date the agreement was executed.",
     "This subsection shall not apply in the case of a claim filed, or credit or refund allowed if no claim is filed, either—",
     "prior to the execution of the agreement or",
     "more than 6 months after the expiration of the period within which an assessment may be made pursuant to the agreement or any extension thereof.",
     "If the claim for credit or refund relates to an overpayment of tax imposed by subtitle A on account of—",
     "The deductibility by the taxpayer, under section 166 or section 832(c), of a debt as a debt which became worthless, or, under section 165(g), of a loss from worthlessness of a security, or",
     "The effect that the deductibility of a debt or loss described in subparagraph (A) has on the application to the taxpayer of a carryover,",
     "in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be 7 years from the date prescribed by law for filing the return for the year with respect to which the claim is made. If the claim for credit or refund relates to an overpayment on account of the effect that the deductibility of such a debt or loss has on the application to the taxpayer of a carryback, the period shall be either 7 years from the date prescribed by law for filing the return for the year of the net operating loss which results in such carryback or the period prescribed in paragraph (2) of this subsection, whichever expires the later. In the case of a claim described in this paragraph the amount of the credit or refund may exceed the portion of the tax paid within the period prescribed in subsection (b)(2) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to the deductibility of items described in this paragraph.",
     "If the claim for credit or refund relates to an overpayment attributable to a net operating loss carryback or a capital loss carryback, in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be that period which ends 3 years after the time prescribed by law for filing the return (including extensions thereof) for the taxable year of the net operating loss or net capital loss which results in such carryback, or the period prescribed in subsection (c) in respect of such taxable year, whichever expires later. In the case of such a claim, the amount of the credit or refund may exceed the portion of the tax paid within the period provided in subsection (b)(2) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to such carryback.",
     "If the allowance of a credit or refund of an overpayment of tax attributable to a net operating loss carryback or a capital loss carryback is otherwise prevented by the operation of any law or rule of law other than section 7122 (relating to compromises), such credit or refund may be allowed or made, if claim therefor is filed within the period provided in subparagraph (A) of this paragraph.",
     "If the allowance of an application, credit, or refund of a decrease in tax determined under section 6411(b) is otherwise prevented by the operation of any law or rule of law other than section 7122, such application, credit, or refund may be allowed or made if application for a tentative carryback adjustment is made within the period provided in section 6411(a).",
     "In the case of any such claim for credit or refund or any such application for a tentative carryback adjustment, the determination by any court, including the Tax Court, in any proceeding in which the decision of the court has become final, shall be conclusive except with respect to—",
     "the net operating loss deduction and the effect of such deduction, and",
     "the determination of a short-term capital loss and the effect of such short-term capital loss, to the extent that such deduction or short-term capital loss is affected by a carryback which was not an issue in such proceeding.",
     "If the claim for credit or refund relates to an overpayment attributable to any taxes paid or accrued to any foreign country or to any possession of the United States for which credit is allowed against the tax imposed by subtitle A in accordance with the provisions of section 901 or the provisions of any treaty to which the United States is a party, in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be 10 years from the date prescribed by law for filing the return for the year in which such taxes were actually paid or accrued.",
     "In the case of a claim described in subparagraph (A), the amount of the credit or refund may exceed the portion of the tax paid within the period provided in subsection (b) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to the allowance of a credit for the taxes described in subparagraph (A).",
     "If the claim for credit or refund relates to an overpayment attributable to a credit carryback, in lieu of the 3-year period of limitation prescribed in subsection (a), the period shall be that period which ends 3 years after the time prescribed by law for filing the return (including extensions thereof) for the taxable year of the unused credit which results in such carryback (or, with respect to any portion of a credit carryback from a taxable year attributable to a net operating loss carryback, capital loss carryback, or other credit carryback from a subsequent taxable year, the period shall be that period which ends 3 years after the time prescribed by law for filing the return, including extensions thereof, for such subsequent taxable year) or the period prescribed in subsection (c) in respect of such taxable year, whichever expires later. In the case of such a claim, the amount of the credit or refund may exceed the portion of the tax paid within the period provided in subsection (b)(2) or (c), whichever is applicable, to the extent of the amount of the overpayment attributable to such carryback.",
     "If the allowance of a credit or refund of an overpayment of tax attributable to a credit carryback is otherwise prevented by the operation of any law or rule of law other than section 7122, relating to compromises, such credit or refund may be allowed or made, if claim therefor is filed within the period provided in subparagraph (A) of this paragraph. In the case of any such claim for credit or refund, the determination by any court, including the Tax Court, in any proceeding in which the decision of the court has become final, shall not be conclusive with respect to any credit, and the effect of such credit, to the extent that such credit is affected by a credit carryback which was not in issue in such proceeding.",
     "For purposes of this paragraph, the term “credit carryback” means any business carryback under section 39.",
     "If the claim for credit or refund relates to an overpayment of the tax imposed by chapter 2 (relating to the tax on self-employment income) attributable to an agreement, or modification of an agreement, made pursuant to section 218 of the Social Security Act (relating to coverage of State and local employees), and if the allowance of a credit or refund of such overpayment is otherwise prevented by the operation of any law or rule of law other than section 7122 (relating to compromises), such credit or refund may be allowed or made if claim therefor is filed on or before the last day of the second year after the calendar year in which such agreement (or modification) is agreed to by the State and the Commissioner of Social Security.",
     "If the claim for credit or refund relates to an overpayment of tax imposed by subtitle A on account of the recapture, under section 4045 of the Employee Retirement Income Security Act of 1974, of amounts included in income for a prior taxable year, the 3-year period of limitation prescribed in subsection (a) shall be extended, for purposes of permitting a credit or refund of the amount of the recapture, until the date which occurs one year after the date on which such recaptured amount is paid by the taxpayer.",
     "If—",
     "the claim for credit or refund relates to an overpayment of the tax imposed by chapter 2 (relating to the tax on self-employment income) attributable to Tax Court determination in a proceeding under section 7436, and",
     "the allowance of a credit or refund of such overpayment is otherwise prevented by the operation of any law or rule of law other than section 7122 (relating to compromises),",
     "such credit or refund may be allowed or made if claim therefor is filed on or before the last day of the second year after the calendar year in which such determination becomes final.",
     "If the claim for credit or refund relates to an overpayment of tax imposed by subtitle A on account of—",
     "the reduction of uniformed services retired pay computed under section 1406 or 1407 of title 10, United States Code, or",
     "the waiver of such pay under section 5305 of title 38 of such Code,",
     "as a result of an award of compensation under title 38 of such Code pursuant to a determination by the Secretary of Veterans Affairs, the 3-year period of limitation prescribed in subsection (a) shall be extended, for purposes of permitting a credit or refund based upon the amount of such reduction or waiver, until the end of the 1-year period beginning on the date of such determination.",
     "Subparagraph (A) shall not apply with respect to any taxable year which began more than 5 years before the date of such determination.",
     "",
     "For purposes of any tax imposed by section 4912, chapter 42, or section 4975, the return referred to in subsection (a) shall be the return specified in section 6501( l )(1).",
     "",
     "In the case of an individual, the running of the periods specified in subsections (a), (b), and (c) shall be suspended during any period of such individual’s life that such individual is financially disabled.",
     "For purposes of paragraph (1), an individual is financially disabled if such individual is unable to manage his financial affairs by reason of a medically determinable physical or mental impairment of the individual which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. An individual shall not be considered to have such an impairment unless proof of the existence thereof is furnished in such form and manner as the Secretary may require.",
     "An individual shall not be treated as financially disabled during any period that such individual’s spouse or any other person is authorized to act on behalf of such individual in financial matters.",
     "For time return deemed filed and tax considered paid, see section 6513.",
     "For limitations with respect to certain credits against estate tax, see sections 2014(b) and 2015.",
     "For limitations in case of floor stocks refunds, see section 6412.",
     "For a period of limitations for credit or refund in the case of joint income returns after separate returns have been filed, see section 6013(b)(3).",
     "For limitations in case of payments under section 6420 (relating to gasoline used on farms), see section 6420(b).",
     "For limitations in case of payments under section 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), see section 6421(d).",
     "For a period of limitations for refund of an overpayment of penalties imposed under section 6694 or 6695, see section 6696(d)(2)."]
  -- CA:19316@RTC19316.200280715
  | .stateRefund =>
    ["(a) In the case of an individual taxpayer under the Personal Income Tax Law (Part 10 (commencing with Section 17001)), the running of any period specified in Section 19306, 19308, 19311, 19312, or 19313 shall be suspended during any period during which that individual taxpayer is “financially disabled” as defined in subdivision (b). The financial disability of an individual taxpayer shall be established in accordance with those procedures and requirements specified by the Franchise Tax Board.",
     "(b) (1) For purposes of this section, except as otherwise provided in paragraph (2), an individual taxpayer is “financially disabled” if that individual taxpayer is unable to manage his or her financial affairs by reason of a medically determinable physical or mental impairment that is either deemed to be a terminal impairment or is expected to last for a continuous period of not less than 12 months.",
     "(2) An individual taxpayer shall not be considered to be “financially disabled” for any period during which that individual’s spouse or any other person is legally authorized to act on that individual’s behalf in financial matters.",
     "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim or refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:6902.4@RTC6902.4.19999291.7
  | .salesRefund =>
    ["(a) The limitation period specified in Section 6902 shall be suspended during any period of a person’s life that the person is financially disabled.",
     "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person that can be expected to result in death or that has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
     "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
     "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that, without regard to this section, is barred by operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- US:6513
  | .deemedPaid =>
    ["For purposes of section 6511, any return filed before the last day prescribed for the filing thereof shall be considered as filed on such last day. For purposes of section 6511(b)(2) and (c) and section 6512, payment of any portion of the tax made before the last day prescribed for the payment of the tax shall be considered made on such last day. For purposes of this subsection, the last day prescribed for filing the return or paying the tax shall be determined without regard to any extension of time granted the taxpayer and without regard to any election to pay the tax in installments.",
     "For purposes of section 6511 or 6512—",
     "Any tax actually deducted and withheld at the source during any calendar year under chapter 24 shall, in respect of the recipient of the income, be deemed to have been paid by him on the 15th day of the fourth month following the close of his taxable year with respect to which such tax is allowable as a credit under section 31.",
     "Any amount paid as estimated income tax for any taxable year shall be deemed to have been paid on the last day prescribed for filing the return under section 6012 for such taxable year (determined without regard to any extension of time for filing such return).",
     "Any tax withheld at the source under chapter 3 or 4 shall, in respect of the recipient of the income, be deemed to have been paid by such recipient on the last day prescribed for filing the return under section 6012 for the taxable year (determined without regard to any extension of time for filing) with respect to which such tax is allowable as a credit under section 1462 or 1474(b). For this purpose, any exemption granted under section 6012 from the requirement of filing a return shall be disregarded.",
     "Notwithstanding subsection (a), for purposes of section 6511 with respect to any tax imposed by chapter 3, 4, 21, or 24—",
     "If a return for any period ending with or within a calendar year is filed before April 15 of the succeeding calendar year, such return shall be considered filed on April 15 of such succeeding calendar year; and",
     "If a tax with respect to remuneration or other amount paid during any period ending with or within a calendar year is paid before April 15 of the succeeding calendar year, such tax shall be considered paid on April 15 of such succeeding calendar year.",
     "If any overpayment of income tax is, in accordance with section 6402(b), claimed as a credit against estimated tax for the succeeding taxable year, such amount shall be considered as a payment of the income tax for the succeeding taxable year (whether or not claimed as a credit in the return of estimated tax for such succeeding taxable year), and no claim for credit or refund of such overpayment shall be allowed for the taxable year in which the overpayment arises.",
     "Notwithstanding subsection (a), for purposes of section 6511 any payment of tax imposed by chapter 23 which, pursuant to section 6157, is made for a calendar quarter or other period within a calendar year shall, if made before the last day prescribed for filing the return for the calendar year (determined without regard to any extension of time for filing), be considered made on such last day."]
  -- CA:19363@RTC19363.200086234
  | .stateEstimate =>
    ["Credits or refunds of overpayments of estimated tax shall be made by the Franchise Tax Board as provided in this article. Any amount paid as estimated tax for any taxable year shall be deemed to have been paid on the last day prescribed for filing the return for the taxable year (determined without regard to any extension of time for filing the return)."]
  -- CA:19306@RTC19306.200154312
  | .fourYearClaim =>
    ["(a) No credit or refund shall be allowed or made after a period ending four years from the date the return was filed (if filed within the time prescribed by Section 18567 or 18604, whichever is applicable), four years from the last day prescribed for filing the return (determined without regard to any extension of time for filing the return), or after one year from the date of the overpayment, whichever period expires later, unless before the expiration of that period a claim therefor is filed by the taxpayer, or unless before the expiration of that period the Franchise Tax Board allows a credit, makes a refund, or mails a notice of proposed overpayment on a preprinted form prescribed by the Franchise Tax Board.",
     "(b) The amendments to this section by the act adding this subdivision shall be applied to all claims and refunds, without regard to taxable year, for which the statute of limitations has not expired on the date that this act takes effect."]
  -- US:6402
  | .federalOffset =>
    ["In the case of any overpayment, the Secretary, within the applicable period of limitations, may credit the amount of such overpayment, including any interest allowed thereon, against any liability in respect of an internal revenue tax on the part of the person who made the overpayment and shall, subject to subsections (c), (d), (e), and (f), refund any balance to such person.",
     "The Secretary is authorized to prescribe regulations providing for the crediting against the estimated income tax for any taxable year of the amount determined by the taxpayer or the Secretary to be an overpayment of the income tax for a preceding taxable year.",
     "The amount of any overpayment to be refunded to the person making the overpayment shall be reduced by the amount of any past-due support (as defined in section 464(c) of the Social Security Act) owed by that person of which the Secretary has been notified by a State in accordance with section 464 of such Act. The Secretary shall remit the amount by which the overpayment is so reduced to the State collecting such support and notify the person making the overpayment that so much of the overpayment as was necessary to satisfy his obligation for past-due support has been paid to the State. The Secretary shall apply a reduction under this subsection first to an amount certified by the State as past due support under section 464 of the Social Security Act before any other reductions allowed by law. This subsection shall be applied to an overpayment prior to its being credited to a person’s future liability for an internal revenue tax. For purposes of this subsection, any reference to a State shall include a reference to any Indian tribe or tribal organization receiving a grant under section 455(f) of the Social Security Act.",
     "Upon receiving notice from any Federal agency that a named person owes a past-due legally enforceable debt (other than past-due support subject to the provisions of subsection (c)) to such agency, the Secretary shall—",
     "reduce the amount of any overpayment payable to such person by the amount of such debt;",
     "pay the amount by which such overpayment is reduced under subparagraph (A) to such agency; and",
     "notify the person making such overpayment that such overpayment has been reduced by an amount necessary to satisfy such debt.",
     "Any overpayment by a person shall be reduced pursuant to this subsection after such overpayment is reduced pursuant to subsection (c) with respect to past-due support collected pursuant to an assignment under section 408(a)(3) of the Social Security Act ( 42 U.S.C. 608(a)(3) ) and before such overpayment is reduced pursuant to subsections (e) and (f) and before such overpayment is credited to the future liability for tax of such person pursuant to subsection (b). If the Secretary receives notice from a Federal agency or agencies of more than one debt subject to paragraph (1) that is owed by a person to such agency or agencies, any overpayment by such person shall be applied against such debts in the order in which such debts accrued.",
     "Paragraph (1) shall apply with respect to an OASDI overpayment only if the requirements of paragraphs (1) and (2) of section 3720A(f) of title 31 , United States Code, are met with respect to such overpayment.",
     "In the case of a debt consisting of an OASDI overpayment, if the Secretary determines upon receipt of the notice referred to in paragraph (1) that the refund from which the reduction described in paragraph (1)(A) would be made is based upon a joint return, the Secretary shall—",
     "notify each taxpayer filing such joint return that the reduction is being made from a refund based upon such return, and",
     "include in such notification a description of the procedures to be followed, in the case of a joint return, to protect the share of the refund which may be payable to another person.",
     "If the other person filing a joint return with the person owing the OASDI overpayment takes appropriate action to secure his or her proper share of the refund subject to reduction under this subsection, the Secretary shall pay such share to such other person. The Secretary shall deduct the amount of such payment from amounts which are derived from subsequent reductions in refunds under this subsection and are payable to a trust fund referred to in subparagraph (C).",
     "In lieu of payment, pursuant to paragraph (1)(B), of the amount of any reduction under this subsection to the Commissioner of Social Security, the Secretary shall deposit such amount in the Federal Old-Age and Survivors Insurance Trust Fund or the Federal Disability Insurance Trust Fund, whichever is certified to the Secretary as appropriate by the Commissioner of Social Security.",
     "For purposes of this paragraph, the term “OASDI overpayment” means any overpayment of benefits made to an individual under title II of the Social Security Act.",
     "Upon receiving notice from any State that a named person owes a past-due, legally enforceable State income tax obligation to such State, the Secretary shall, under such conditions as may be prescribed by the Secretary—",
     "reduce the amount of any overpayment payable to such person by the amount of such State income tax obligation;",
     "pay the amount by which such overpayment is reduced under subparagraph (A) to such State and notify such State of such person’s name, taxpayer identification number, address, and the amount collected; and",
     "notify the person making such overpayment that the overpayment has been reduced by an amount necessary to satisfy a past-due, legally enforceable State income tax obligation.",
     "If an offset is made pursuant to a joint return, the notice under subparagraph (B) shall include the names, taxpayer identification numbers, and addresses of each person filing such return.",
     "Paragraph (1) shall apply to an overpayment by any person for a taxable year only if the address shown on the Federal return for such taxable year of the overpayment is an address within the State seeking the offset.",
     "Any overpayment by a person shall be reduced pursuant to this subsection—",
     "after such overpayment is reduced pursuant to—",
     "subsection (a) with respect to any liability for any internal revenue tax on the part of the person who made the overpayment;",
     "subsection (c) with respect to past-due support; and",
     "subsection (d) with respect to any past-due, legally enforceable debt owed to a Federal agency; and",
     "before such overpayment is credited to the future liability for any Federal internal revenue tax of such person pursuant to subsection (b).",
     "If the Secretary receives notice from one or more agencies of the State of more than one debt subject to paragraph (1) or subsection (f) that is owed by such person to such an agency, any overpayment by such person shall be applied against such debts in the order in which such debts accrued.",
     "No State may take action under this subsection until such State—",
     "notifies by certified mail with return receipt the person owing the past-due State income tax liability that the State proposes to take action pursuant to this section;",
     "gives such person at least 60 days to present evidence that all or part of such liability is not past-due or not legally enforceable;",
     "considers any evidence presented by such person and determines that an amount of such debt is past-due and legally enforceable; and",
     "satisfies such other conditions as the Secretary may prescribe to ensure that the determination made under subparagraph (C) is valid and that the State has made reasonable efforts to obtain payment of such State income tax obligation.",
     "For purposes of this subsection, the term “past-due, legally enforceable State income tax obligation” means a debt—",
     "which resulted from—",
     "a judgment rendered by a court of competent jurisdiction which has determined an amount of State income tax to be due; or",
     "a determination after an administrative hearing which has determined an amount of State income tax to be due; and",
     "which is no longer subject to judicial review; or",
     "which resulted from a State income tax which has been assessed but not collected, the time for redetermination of which has expired, and which has not been delinquent for more than 10 years.",
     "For purposes of this paragraph, the term “State income tax” includes any local income tax administered by the chief tax administration agency of the State.",
     "The Secretary shall issue regulations prescribing the time and manner in which States must submit notices of past-due, legally enforceable State income tax obligations and the necessary information that must be contained in or accompany such notices. The regulations shall specify the types of State income taxes and the minimum amount of debt to which the reduction procedure established by paragraph (1) may be applied. The regulations may require States to pay a fee to reimburse the Secretary for the cost of applying such procedure. Any fee paid to the Secretary pursuant to the preceding sentence shall be used to reimburse appropriations which bore all or part of the cost of applying such procedure.",
     "Any State receiving notice from the Secretary that an erroneous payment has been made to such State under paragraph (1) shall pay promptly to the Secretary, in accordance with such regulations as the Secretary may prescribe, an amount equal to the amount of such erroneous payment (without regard to whether any other amounts payable to such State under such paragraph have been paid to such State).",
     "Upon receiving notice from any State that a named person owes a covered unemployment compensation debt to such State, the Secretary shall, under such conditions as may be prescribed by the Secretary—",
     "reduce the amount of any overpayment payable to such person by the amount of such covered unemployment compensation debt;",
     "pay the amount by which such overpayment is reduced under subparagraph (A) to such State and notify such State of such person’s name, taxpayer identification number, address, and the amount collected; and",
     "notify the person making such overpayment that the overpayment has been reduced by an amount necessary to satisfy a covered unemployment compensation debt.",
     "If an offset is made pursuant to a joint return, the notice under subparagraph (C) shall include information related to the rights of a spouse of a person subject to such an offset.",
     "Any overpayment by a person shall be reduced pursuant to this subsection—",
     "after such overpayment is reduced pursuant to—",
     "subsection (a) with respect to any liability for any internal revenue tax on the part of the person who made the overpayment;",
     "subsection (c) with respect to past-due support; and",
     "subsection (d) with respect to any past-due, legally enforceable debt owed to a Federal agency; and",
     "before such overpayment is credited to the future liability for any Federal internal revenue tax of such person pursuant to subsection (b).",
     "If the Secretary receives notice from a State or States of more than one debt subject to paragraph (1) or subsection (e) that is owed by a person to such State or States, any overpayment by such person shall be applied against such debts in the order in which such debts accrued.",
     "No State may take action under this subsection until such State—",
     "notifies the person owing the covered unemployment compensation debt that the State proposes to take action pursuant to this section;",
     "provides such person at least 60 days to present evidence that all or part of such liability is not legally enforceable or is not a covered unemployment compensation debt;",
     "considers any evidence presented by such person and determines that an amount of such debt is legally enforceable and is a covered unemployment compensation debt; and",
     "satisfies such other conditions as the Secretary may prescribe to ensure that the determination made under subparagraph (C) is valid and that the State has made reasonable efforts to obtain payment of such covered unemployment compensation debt.",
     "For purposes of this subsection, the term “covered unemployment compensation debt” means—",
     "a past-due debt for erroneous payment of unemployment compensation due to fraud or the person’s failure to report earnings which has become final under the law of a State certified by the Secretary of Labor pursuant to section 3304 and which remains uncollected;",
     "contributions due to the unemployment fund of a State for which the State has determined the person to be liable and which remain uncollected; and",
     "any penalties and interest assessed on such debt.",
     "The Secretary may issue regulations prescribing the time and manner in which States must submit notices of covered unemployment compensation debt and the necessary information that must be contained in or accompany such notices. The regulations may specify the minimum amount of debt to which the reduction procedure established by paragraph (1) may be applied.",
     "The regulations may require States to pay a fee to the Secretary, which may be deducted from amounts collected, to reimburse the Secretary for the cost of applying such procedure. Any fee paid to the Secretary pursuant to the preceding sentence shall be used to reimburse appropriations which bore all or part of the cost of applying such procedure.",
     "The regulations may include a requirement that States submit notices of covered unemployment compensation debt to the Secretary via the Secretary of Labor in accordance with procedures established by the Secretary of Labor. Such procedures may require States to pay a fee to the Secretary of Labor to reimburse the Secretary of Labor for the costs of applying this subsection. Any such fee shall be established in consultation with the Secretary of the Treasury. Any fee paid to the Secretary of Labor may be deducted from amounts collected and shall be used to reimburse the appropriation account which bore all or part of the cost of applying this subsection.",
     "Any State receiving notice from the Secretary that an erroneous payment has been made to such State under paragraph (1) shall pay promptly to the Secretary, in accordance with such regulations as the Secretary may prescribe, an amount equal to the amount of such erroneous payment (without regard to whether any other amounts payable to such State under such paragraph have been paid to such State).",
     "No court of the United States shall have jurisdiction to hear any action, whether legal or equitable, brought to restrain or review a reduction authorized by subsection (c), (d), (e), or (f). No such reduction shall be subject to review by the Secretary in an administrative proceeding. No action brought against the United States to recover the amount of any such reduction shall be considered to be a suit for refund of tax. This subsection does not preclude any legal, equitable, or administrative action against the Federal agency or State to which the amount of such reduction was paid or any such action against the Commissioner of Social Security which is otherwise available with respect to recoveries of overpayments of benefits under section 204 of the Social Security Act.",
     "For purposes of this section, the term “Federal agency” means a department, agency, or instrumentality of the United States, and includes a Government corporation (as such term is defined in section 103 of title 5 , United States Code).",
     "The Secretary may provide that, for purposes of determining interest, the payment of any amount withheld under subsection (c), (e), or (f) to a State shall be treated as a payment to the person or persons making the overpayment.",
     "For procedures relating to agency notification of the Secretary, see section 3721 of title 31 , United States Code.",
     "Notwithstanding any other provision of law, in the case of an insolvent corporation which is a member of an affiliated group of corporations filing a consolidated return for any taxable year and which is subject to a statutory or court-appointed fiduciary, the Secretary may by regulation provide that any refund for such taxable year may be paid on behalf of such insolvent corporation to such fiduciary to the extent that the Secretary determines that the refund is attributable to losses or credits of such insolvent corporation.",
     "In the case of a disallowance of a claim for refund, the Secretary shall provide the taxpayer with an explanation for such disallowance.",
     "No credit or refund of an overpayment for a taxable year shall be made to a taxpayer before the 15th day of the second month following the close of such taxable year if a credit is allowed to such taxpayer under section 24 (by reason of subsection (d) thereof) or 32 for such taxable year.",
     "Not later than the date which is 6 months after the date of the enactment of the Taxpayer First Act, the Secretary shall prescribe regulations to establish procedures to allow for—",
     "taxpayers to report instances in which a refund made by the Secretary by electronic funds transfer was not transferred to the account of the taxpayer;",
     "coordination with financial institutions for the purpose of—",
     "identifying the accounts to which transfers described in paragraph (1) were made; and",
     "recovery of the amounts so transferred; and",
     "the refund to be delivered to the correct account of the taxpayer."]
  -- CA:19301@RTC19301.199760535
  | .stateOffset =>
    ["(a) If the Franchise Tax Board or the board, as the case may be, finds that there has been an overpayment of any liability imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part by a taxpayer for any year for any reason, the amount of the overpayment may be credited against any amount then due from the taxpayer and the balance shall be refunded to the taxpayer.",
     "(b) In the case of a joint return filed under Section 18521, the amount of the overpayment may be credited against the amount then due from both taxpayers and the balance shall be refunded to both taxpayers in the names under which the return was paid.",
     "(c) In the case of a corporation, the balance shall be refunded to the taxpayer or its successor through reorganization, merger, or consolidation, or to its shareholders upon dissolution."]
  -- CA:19302@RTC19302.199472635
  | .notOwed =>
    ["If the Franchise Tax Board determines that the taxpayer paid an amount not required to be paid under this part, the Franchise Tax Board shall set forth that fact in its records and may either credit the amount on any amounts then due and payable under this part from the taxpayer by whom the amount was paid or refund the amount or the balance to the taxpayer or the taxpayer’s successors, administrators, or executors."]
  -- US:6401
  | .excessOverpaid =>
    ["The term “overpayment” includes that part of the amount of the payment of any internal revenue tax which is assessed or collected after the expiration of the period of limitation properly applicable thereto.",
     "If the amount allowable as credits under subpart C of part IV of subchapter A of chapter 1 (relating to refundable credits) exceeds the tax imposed by subtitle A (reduced by the credits allowable under subparts A, B, D, and G of such part IV), the amount of such excess shall be considered an overpayment.",
     "For purposes of paragraph (1), any credit allowed under section 33 (relating to withholding of tax on nonresident aliens and on foreign corporations) for any taxable year shall be treated as a credit allowable under subpart C of part IV of subchapter A of chapter 1 only if an election under subsection (g) or (h) of section 6013 is in effect for such taxable year. The preceding sentence shall not apply to any credit so allowed by reason of section 1446.",
     "An amount paid as tax shall not be considered not to constitute an overpayment solely by reason of the fact that there was no tax liability in respect of which such amount was paid."]
  -- US:6403
  | .installmentsExcess =>
    ["In the case of a tax payable in installments, if the taxpayer has paid as an installment of the tax more than the amount determined to be the correct amount of such installment, the overpayment shall be credited against the unpaid installments, if any. If the amount already paid, whether or not on the basis of installments, exceeds the amount determined to be the correct amount of the tax, the overpayment shall be credited or refunded as provided in section 6402."]
  -- US:6406
  | .reviewBar =>
    ["In the absence of fraud or mistake in mathematical calculation, the findings of fact in and the decision of the Secretary upon the merits of any claim presented under or authorized by the internal revenue laws and the allowance or non-allowance by the Secretary of interest on any credit or refund under the internal revenue laws shall not, except as provided in subchapters C and D of chapter 76 (relating to the Tax Court), be subject to review by any other administrative or accounting officer, employee, or agent of the United States."]
  -- US:6407
  | .schedulingDay =>
    ["The date on which the Secretary first authorizes the scheduling of an overassessment in respect of any internal revenue tax shall be considered as the date of allowance of refund or credit in respect of such tax."]
  -- US:6408
  | .estateRefund =>
    ["No overpayment of any tax imposed by this title shall be refunded (and no interest with respect to any such overpayment shall be paid) if the amount of such refund (or interest) would escheat to a State or would otherwise become the property of a State under any law relating to the disposition of unclaimed or abandoned property. No refund (or payment of interest) shall be made to the estate of any decedent unless it is affirmatively shown that such amount will not escheat to a State or otherwise become the property of a State under such a law."]
  -- US:6409
  | .benefitsExclusion =>
    ["Notwithstanding any other provision of law, any refund (or advance payment with respect to a refundable credit) made to any individual under this title shall not be taken into account as income, and shall not be taken into account as resources for a period of 12 months from receipt, for purposes of determining the eligibility of such individual (or any other individual) for benefits or assistance (or the amount or extent of benefits or assistance) under any Federal program or under any State or local program financed in whole or in part with Federal funds."]
  -- US:6405
  | .jointCommittee =>
    ["No refund or credit of any income, war profits, excess profits, estate, or gift tax, or any tax imposed with respect to public charities, private foundations, operators’ trust funds, pension plans, or real estate investment trusts under chapter 41, 42, 43, or 44, in excess of $2,000,000 ($5,000,000 in the case of a C corporation) shall be made until after the expiration of 30 days from the date upon which a report giving the name of the person to whom the refund or credit is to be made, the amount of such refund or credit, and a summary of the facts and the decision of the Secretary, is submitted to the Joint Committee on Taxation.",
     "Any credit or refund allowed or made under section 6411 shall be made without regard to the provisions of subsection (a) of this section. In any such case, if the credit or refund, reduced by any deficiency in such tax thereafter assessed and by deficiencies in any other tax resulting from adjustments reflected in the determination of the credit or refund, is in excess of $2,000,000 ($5,000,000 in the case of a C corporation), there shall be submitted to such committee a report containing the matter specified in subsection (a) at such time after the making of the credit or refund as the Secretary shall determine the correct amount of the tax.",
     "If any refund or credit of income taxes is attributable to the taxpayer’s election under section 165(i) to deduct a disaster loss for the taxable year immediately preceding the taxable year in which the disaster occurred, the Secretary is authorized in his discretion to make the refund or credit, to the extent attributable to such election, without regard to the provisions of subsection (a) of this section. If such refund or credit is made without regard to subsection (a), there shall thereafter be submitted to such Joint Committee a report containing the matter specified in subsection (a) as soon as the Secretary shall determine the correct amount of the tax for the taxable year for which the refund or credit is made."]
  -- US:6411
  | .carryDeadline =>
    ["A taxpayer may file an application for a tentative carryback adjustment of the tax for the prior taxable year affected by a net operating loss carryback provided in section 172(b), by a business credit carryback provided in section 39, or by a capital loss carryback provided in subsection (a)(1) or (c) of section 1212, from any taxable year. The application shall be verified in the manner prescribed by section 6065 in the case of a return of such taxpayer and shall be filed, on or after the date of filing for the return for the taxable year of the net operating loss, net capital loss, or unused business credit from which the carryback results and within a period of 12 months after such taxable year or, with respect to any portion of a business credit carryback attributable to a net operating loss carryback or a net capital loss carryback from a subsequent taxable year, in the manner and form required by regulations prescribed by the Secretary. The applications shall set forth in such detail and with such supporting data and explanation as such regulations shall require—",
     "The amount of the net operating loss, net capital loss, or unused business credit;",
     "The amount of the tax previously determined for the prior taxable year affected by such carryback, the tax previously determined being ascertained in accordance with the method prescribed in section 1314(a);",
     "The amount of decrease in such tax, attributable to such carryback, such decrease being determined by applying the carryback in the manner provided by law to the items on the basis of which such tax was determined;",
     "The unpaid amount of such tax, not including any amount required to be shown under paragraph (5);",
     "The amount, with respect to the tax for the taxable year immediately preceding the taxable year from which the carryback is made, as to which an extension of time for payment under section 6164 is in effect; and",
     "Such other information for purposes of carrying out the provisions of this section as may be required by such regulations.",
     "Except for purposes of applying section 6611(f)(4)(B), an application under this subsection shall not constitute a claim for credit or refund.",
     "Within a period of 90 days from the date on which an application for a tentative carryback adjustment is filed under subsection (a), or from the last day of the month in which falls the last date prescribed by law (including any extension of time granted the taxpayer) for filing the return for the taxable year of the net operating loss, net capital loss, or unused business credit from which such carryback results, whichever is the later, the Secretary shall make, to the extent he deems practicable in such period, a limited examination of the application, to discover omissions and errors of computation therein, and shall determine the amount of the decrease in the tax attributable to such carryback upon the basis of the application and the examination, except that the Secretary may disallow, without further action, any application which he finds contains errors of computation which he deems cannot be corrected by him within such 90-day period or material omissions. Such decrease shall be applied against any unpaid amount of the tax decreased (including any amount of such tax as to which an extension of time under section 6164 is in effect) and any remainder shall be credited against any unsatisfied amount of any tax for the taxable year immediately preceding the taxable year of the net operating loss, net capital loss, or unused business credit the time for payment of which tax is extended under section 6164. Any remainder shall, within such 90-day period, be either credited against any tax or installment thereof then due from the taxpayer, or refunded to the taxpayer.",
     "If the corporation seeking a tentative carryback adjustment under this section, made or was required to make a consolidated return, either for the taxable year within which the net operating loss, net capital loss, or unused business credit arises, or for the preceding taxable year affected by such loss or credit, the provisions of this section shall apply only to such extent and subject to such conditions, limitations, and exceptions as the Secretary may by regulations prescribe.",
     "A taxpayer may file an application for a tentative refund of any amount treated as an overpayment of tax for the taxable year under section 1341(b)(1). Such application shall be in such manner and form as the Secretary may prescribe by regulation and shall—",
     "be verified in the same manner as an application under subsection (a),",
     "be filed during the period beginning on the date of filing the return for such taxable year and ending on the date 12 months from the last day of such taxable year, and",
     "set forth in such detail and with such supporting data such regulations prescribe—",
     "the amount of the tax for such taxable year computed without regard to the deduction described in section 1341(a)(2),",
     "the amount of the tax for all prior taxable years for which the decrease in tax provided in section 1341(a)(5)(B) was computed,",
     "the amount determined under section 1341(a)(5)(B),",
     "the amount of the overpayment determined under section 1341(b)(1); and",
     "such other information as the Secretary may require.",
     "Within a period of 90 days from the date on which an application is filed under paragraph (1) or from the date of the overpayment (determined under section 1341(b)(1)), whichever is later, the Secretary shall—",
     "review the application,",
     "determine the amount of the overpayment, and",
     "apply, credit, or refund such overpayment,",
     "in a manner similar to the manner provided in subsection (b).",
     "The provisions of subsection (c) shall apply to an adjustment under this subsection to the same extent and manner as the Secretary may by regulations provide."]
  -- US:6404
  | .irsErroneousReply =>
    ["The Secretary is authorized to abate the unpaid portion of the assessment of any tax or any liability in respect thereof, which—",
     "is excessive in amount, or",
     "is assessed after the expiration of the period of limitation properly applicable thereto, or",
     "is erroneously or illegally assessed.",
     "No claim for abatement shall be filed by a taxpayer in respect of an assessment of any tax imposed under subtitle A or B.",
     "The Secretary is authorized to abate the unpaid portion of the assessment of any tax, or any liability in respect thereof, if the Secretary determines under uniform rules prescribed by the Secretary that the administration and collection costs involved would not warrant collection of the amount due.",
     "In the case of an assessment of any tax imposed by chapter 1 attributable in whole or in part to a mathematical error described in section 6213(g)(2)(A), if the return was prepared by an officer or employee of the Internal Revenue Service acting in his official capacity to provide assistance to taxpayers in the preparation of income tax returns, the Secretary is authorized to abate the assessment of all or any part of any interest on such deficiency for any period ending on or before the 30th day following the date of notice and demand by the Secretary for payment of the deficiency.",
     "In the case of any assessment of interest on—",
     "any deficiency attributable in whole or in part to any unreasonable error or delay by an officer or employee of the Internal Revenue Service (acting in his official capacity) in performing a ministerial or managerial act, or",
     "any payment of any tax described in section 6212(a) to the extent that any unreasonable error or delay in such payment is attributable to such an officer or employee being erroneous or dilatory in performing a ministerial or managerial act,",
     "the Secretary may abate the assessment of all or any part of such interest for any period. For purposes of the preceding sentence, an error or delay shall be taken into account only if no significant aspect of such error or delay can be attributed to the taxpayer involved, and after the Internal Revenue Service has contacted the taxpayer in writing with respect to such deficiency or payment.",
     "The Secretary shall abate the assessment of all interest on any erroneous refund under section 6602 until the date demand for repayment is made, unless—",
     "the taxpayer (or a related party) has in any way caused such erroneous refund, or",
     "such erroneous refund exceeds $50,000.",
     "The Secretary shall abate any portion of any penalty or addition to tax attributable to erroneous advice furnished to the taxpayer in writing by an officer or employee of the Internal Revenue Service, acting in such officer’s or employee’s official capacity.",
     "Paragraph (1) shall apply only if—",
     "the written advice was reasonably relied upon by the taxpayer and was in response to a specific written request of the taxpayer, and",
     "the portion of the penalty or addition to tax did not result from a failure by the taxpayer to provide adequate or accurate information.",
     "In the case of an individual who files a return of tax imposed by subtitle A for a taxable year on or before the due date for the return (including extensions), if the Secretary does not provide a notice to the taxpayer specifically stating the taxpayer’s liability and the basis for the liability before the close of the 36-month period beginning on the later of—",
     "the date on which the return is filed; or",
     "the due date of the return without regard to extensions,",
     "the Secretary shall suspend the imposition of any interest, penalty, addition to tax, or additional amount with respect to any failure relating to the return which is computed by reference to the period of time the failure continues to exist and which is properly allocable to the suspension period.",
     "This paragraph shall be applied separately with respect to each item or adjustment.",
     "If, after the return for a taxable year is filed, the taxpayer provides to the Secretary 1 or more signed written documents showing that the taxpayer owes an additional amount of tax for the taxable year, clause (i) shall be applied by substituting the date the last of the documents was provided for the date on which the return is filed.",
     "Paragraph (1) shall not apply to—",
     "any penalty imposed by section 6651;",
     "any interest, penalty, addition to tax, or additional amount in a case involving fraud;",
     "any interest, penalty, addition to tax, or additional amount with respect to any tax liability shown on the return;",
     "any interest, penalty, addition to tax, or additional amount with respect to any gross misstatement;",
     "any interest, penalty, addition to tax, or additional amount with respect to any reportable transaction with respect to which the requirement of section 6664(d)(3)(A) is not met and any listed transaction (as defined in 6707A(c)); or",
     "any criminal penalty.",
     "For purposes of this subsection, the term “suspension period” means the period—",
     "beginning on the day after the close of the 36-month period under paragraph (1); and",
     "ending on the date which is 21 days after the date on which notice described in paragraph (1)(A) is provided by the Secretary.",
     "The Tax Court shall have jurisdiction over any action brought by a taxpayer who meets the requirements referred to in section 7430(c)(4)(A)(ii) to determine whether the Secretary’s failure to abate interest under this section was an abuse of discretion, and may order an abatement, if such action is brought—",
     "at any time after the earlier of—",
     "the date of the mailing of the Secretary’s final determination not to abate such interest, or",
     "the date which is 180 days after the date of the filing with the Secretary (in such form as the Secretary may prescribe) of a claim for abatement under this section, and",
     "not later than the date which is 180 days after the date described in subparagraph (A)(i).",
     "Rules similar to the rules of section 6213 shall apply for purposes of determining the date of the mailing referred to in paragraph (1).",
     "Rules similar to the rules of section 6512(b) shall apply for purposes of this subsection.",
     "An order of the Tax Court under this subsection shall be reviewable in the same manner as a decision of the Tax Court, but only with respect to the matters determined in such order.",
     "For authority to suspend running of interest, etc. by reason of Presidentially declared disaster or terroristic or military action, see section 7508A."]
  -- CA:21012@RTC21012.198815732
  | .ftbOpinion =>
    ["(a) If a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes assessed or any interest, additions to tax, and penalties added thereto, as follows:",
     "(1) Taxes shall only be relieved, and any interest, additions to tax, and penalties added thereto, if the person’s failure to make a timely return or payment was due to a person’s reasonable reliance on the written advice of a legal ruling by the chief counsel, and only if the board itself finds all the conditions satisfied.",
     "(2) In the event that the person relied on written advice of other than a chief counsel ruling, taxes shall not be relieved. Interest, additions to tax, and penalties may be waived if the board staff finds all the conditions satisfied.",
     "(b) For purposes of subdivision (a), all of the following conditions shall be satisfied:",
     "(1) The person or the person’s representative requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under the tax laws administered by that agency, and the specific facts and circumstances of the activity or transaction were fully described in the request. If the request is for a legal ruling, the request shall specifically so state.",
     "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax. In the case where a chief counsel ruling is issued, the ruling shall be signed by the chief counsel or his or her designee.",
     "(3) In reasonable reliance on the board’s written advice, the person did not remit the tax due.",
     "(4) The liability for taxes applied to a particular activity or transaction which occurred before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
     "(5) The tax consequences expressed in the board’s written advice were not subsequently changed by any of the following:",
     "(A) A change in statutory law or case law.",
     "(B) A change in federal interpretation in cases where the board’s written advice was predicated upon federal interpretation.",
     "(C) A change in material facts or circumstances relating to the taxpayer.",
     "(c) Any person seeking relief under this section shall file with the board all of the following:",
     "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
     "(2) A statement signed under penalty of perjury, setting forth the facts on which the claim is based.",
     "(3) Any other information which the board may require.",
     "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person.",
     "(e) If written advice is issued pursuant to this section, it shall include a declaration that the tax consequences expressed in the advice may be subject to change for any of the reasons specified in paragraph (5) of subdivision (b) and that it is the duty of the taxpayer to be aware of any of these possible changes.",
     "(f) This section does not apply if the taxpayer’s request for written advice pursuant to paragraph (1) of subdivision (b) contained a misrepresentation or omission of one or more material facts.",
     "(g) For purposes of subdivision (a), the board shall waive only that portion of tax, penalties, interest, and additions to tax attributable to the actions taken by the taxpayer after receipt of the written advice of the board which were in reasonable reliance on the written advice.",
     "(h) Chief counsel rulings shall be issued as provided in published guidelines."]
  -- CA:19307@RTC19307.19933126
  | .impliedRequest =>
    ["For purposes of Section 19306, a return filed within four years from the last day prescribed for filing the return showing a credit allowable by Section 19002 or estimated tax paid pursuant to Section 19023, 19024, or 19136 in excess of the tax due, shall be considered a claim for refund of the excess if the amount thereof is more than one dollar ($1). No refund of tax withheld or estimated tax paid shall be allowed to an employee or taxpayer who fails to file a return for the taxable year in respect of which the tax withheld or estimated tax was allowable as a credit."]
  -- CA:19308@RTC19308.19933126
  | .signedExtension =>
    ["The period within which a claim for credit or refund may be filed, or credit or refund allowed or made if no claim is filed, shall be the period within which the Franchise Tax Board may mail a notice of proposed deficiency assessment under the same circumstances, if either of the following apply:",
     "(a) The taxpayer has, within the period prescribed in Section 19306, agreed in writing, under Article 3 (commencing with Section 19031) of Chapter 4, to extend the time within which the Franchise Tax Board may propose a deficiency assessment.",
     "(b) The taxpayer has agreed with the United States Commissioner of Internal Revenue for an extension (or renewals thereof) of the period for proposing and assessing deficiencies in federal income tax for any year."]
  -- CA:19309@RTC19309.19933126
  | .unsignedExtension =>
    ["Section 19306 shall apply to any claim filed, or credit or refund allowed or made, before the execution of an agreement pursuant to Section 19308."]
  -- CA:19311.5@RTC19311.5.20083056
  | .lateStateCredit =>
    ["(a) If any taxes paid to another state result in an allowable credit under Section 18001, 18002, 18003, 18004, 18005, or 18006, a claim for credit or refund of an overpayment of income tax attributable to a credit allowable under any of these sections may be filed within one year from the date tax is paid to the other state or within the period provided in Section 19306, whichever period expires later.",
     "(b) This section shall apply to taxes paid to another state on or after January 1, 2009."]
  -- CA:19377.5@RTC19377.5.201145513
  | .ftbAgreement =>
    ["(a) The Franchise Tax Board may enter into an agreement with the Internal Revenue Service or any other state imposing an income tax or tax measured by income for the purpose of collecting delinquent tax debts with respect to amounts assessed or imposed under Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001), provided the agreements do not cause the net displacement of civil service employees. The agreement may provide, at the discretion of the Franchise Tax Board, the rate of payment and the manner in which compensation for services shall be paid.",
     "(b) At the discretion of the Franchise Tax Board, the Internal Revenue Service or the other state collecting the tax debt pursuant to subdivision (a) may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the Franchise Tax Board.",
     "(c) For purposes of this section, “displacement” includes layoff, demotion, involuntary transfer to a new class, involuntary transfer to a new location requiring a change of residence, and time base reductions. “Displacement” does not include changes in shifts or days off, nor does it include reassignment to any other position within the same class and general location."]
  -- CA:6902@RTC6902.19929026
  | .statutorySalesClaim =>
    ["(a) (1) For persons required to file returns on other than an annual basis, except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the month following the close of the quarterly period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period.",
     "(2) For persons required to file returns on an annual basis, except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the calendar month following the one-year period for which the overpayment was made, or with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period, or unless the credit relates to a period for which a waiver is given pursuant to Section 6488.",
     "(b) A refund may be approved by the board for any period for which a waiver is given under Section 6488 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:6902.3@RTC6902.3.2006538617
  | .enforcedSalesClaim =>
    ["Notwithstanding Section 6902, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for refund is filed within three years of the date of overpayment."]
  -- CA:6901@RTC6901.20224748
  | .certifyExcess =>
    ["(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department and shall certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited by the department on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors, if a determination by the department is made in any of the following cases:",
     "(1) Any amount of tax, interest, or penalty was not required to be paid.",
     "(2) Any amount of prepayment of sales tax, interest, or penalty paid pursuant to Article 1.5 (commencing with Section 6480) of Chapter 5 was not required to be paid.",
     "(3) Any amount that is approved as a settlement pursuant to Section 7093.5.",
     "(b) Any overpayment of the use tax by a purchaser to a retailer who is required to collect the tax and who gives the purchaser a receipt therefor pursuant to Article 1 (commencing with Section 6201) of Chapter 3 shall be credited or refunded by the state to the purchaser. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:6901.5@RTC6901.5.1987384
  | .customerExcess =>
    ["When an amount represented by a person to a customer as constituting reimbursement for taxes due under this part is computed upon an amount that is not taxable or is in excess of the taxable amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the Board of Equalization or by the customer that such excess has been ascertained. In the event of his or her failure or refusal to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not taxable or is in excess of the taxable amount, shall be remitted by that person to this state. Notwithstanding subdivision (b) of Section 6904, those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same transaction from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:6902.1@RTC6902.1.19817811
  | .mobileHomeOverpayment =>
    ["(a) Upon receipt of proof to its satisfaction that, in connection with the sale, through a dealer and not on the dealer’s own account, of a used mobilehome on which the registration was transferred during the period from January 1, 1977 to January 1, 1980, and on which use tax has been paid on items not part of a mobilehome as a vehicle as set forth in Sections 6012.2 and 6276.1, the State Board of Equalization shall refund such overpayment to the purchaser of the mobilehome.",
     "(b) Notwithstanding the provisions of Section 6902, any purchaser entitled to a refund pursuant to subdivision (a) may file a claim for refund until December 31, 1982."]
  -- CA:6903@RTC6903.19897685
  | .vendorProof =>
    ["(a) No credit or refund of any amount paid pursuant to Chapter 3 (commencing with Section 6201) shall be allowed to any person on the ground that the storage, use, or other consumption of the property is exempted under Section 6401 unless the person establishes to the satisfaction of the board that his or her vendor has paid the sales tax to the state with respect to the sale of the property.",
     "(b) For purposes of this section, “amount paid pursuant to Chapter 3 (commencing with Section 6201)” does not include any payment or payments made pursuant to a determination made by the board under Articles 2 (commencing with Section 6481) and 3 (commencing with Section 6511) of Chapter 5."]
  -- CA:6981@RTC6981.20224749
  | .illegalAmount =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:6907@RTC6907.19912367.4
  | .refundMonthly =>
    ["Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the calendar month following the month during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited.",
     "The interest shall be paid:",
     "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
     "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:6908@RTC6908.1968540
  | .carelessness =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
     "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:6902.6@RTC6902.6.2016981
  | .laterPayments =>
    ["(a) A claim for refund that is otherwise valid under Sections 6902 and 6904 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
     "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5.",
     "(c) This section shall apply only to claims for refunds made on or after the effective date of the act adding this section."]
  -- CA:6905@RTC6905.194136
  | .claimWaived =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the State on account of overpayment."]
  -- CA:6906@RTC6906.194136
  | .denialNotice =>
    ["Within 30 days after disallowing any claim in whole or in part the board shall serve notice of its action on the claimant in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:6902.2@RTC6902.2.20036061
  | .inLieuRefund =>
    ["(a) (1) In lieu of claiming the credit allowed by Section 17053.49 or 23649, a person who has paid sales tax reimbursement to a retailer or use tax on a purchase or purchases of property for which a credit may be allowed pursuant to those sections, may file a claim for refund equal to the credit amount that would otherwise be allowed pursuant to those sections. Any claim so filed shall be submitted to the board on a form prescribed by the board, shall be filed no earlier than the date a claim could have been made for a tax credit or carryover of a credit under Section 17053.49 or 23649, whichever is applicable, and shall be for an amount not in excess of the amount of the credit that could have been used to reduce the “net tax,” as defined in Section 17039, or the “tax,” as defined in Section 23036. Any credit carried over pursuant to Section 17053.49 or Section 23649 may not be refunded under this section until the credit carried over could be applied to reduce the “net tax” (as defined in Section 17039) or the “tax” (as defined in Section 23036), as applicable. Under no circumstances may any claim for refund exceed the “net tax,” as defined by Section 17039, or the “tax,” as defined by Section 23036, after the allowance of any credits authorized by Section 17039 or 23036. A claim for refund shall, unless the sale or use of the property is otherwise exempt under this part, be accompanied by proof of payment of the tax to a retailer, including, but not limited to, a copy of an invoice or purchase contract that indicates the following:",
     "(A) The date on which the purchase occurred.",
     "(B) A description of the property purchased.",
     "(C) The price paid for the property.",
     "(D) The amount of tax paid with respect to the purchase.",
     "(2) In the case of a person who has self-reported use tax to the board, the claim for refund shall also indicate the amount of use tax paid and the period for which that tax was remitted.",
     "(3) Any person who claims a refund under this section shall make an irrevocable election to waive the equivalent amount of credit allowed under Section 17053.49 or 23649. Any refund claimed under this section shall be in lieu of claiming any credit under Section 17053.49 or 23649. Any person electing to file a claim for refund pursuant to this section shall provide a copy of the personal or corporation tax return on which the tax liability was assessed for which the in-lieu refund is being claimed under this section.",
     "(b) No interest shall be paid on any refund made pursuant to this section.",
     "(c) Notwithstanding Section 6961, the board may recover any refund or part thereof that is erroneously made pursuant to this section. In recovering any erroneous refund made pursuant to this section, the board, in its discretion, may issue a deficiency determination in accordance with Article 2 (commencing with Section 6481) or Article 4 (commencing with Section 6536) of Chapter 5. Except in the case of fraud, that determination shall be made within three years from the last day of the month following the quarterly period in which the board approved the refund.",
     "(d) The board shall provide an annual listing to the Franchise Tax Board, in a form and manner agreed upon by the board and the Franchise Tax Board, of the persons who during the year have claimed a refund of sales or use tax under this section and the amount of the refund issued to each person.",
     "(e) Any refund approved by the board pursuant to this section shall be payable from the General Fund."]
  -- CA:6909@RTC6909.2000325
  | .smogFund =>
    ["(a) The Controller shall transfer the amount of six hundred sixty-five million two hundred sixty-one thousand dollars ($665,261,000) from the General Fund to the Smog Impact Fee Refund Account, which is hereby created in the Special Deposit Fund.",
     "(b) Notwithstanding Section 13340 of the Government Code, the moneys in the Smog Impact Fee Refund Account in the Special Deposit Fund are hereby continuously appropriated, without regard to fiscal years, to the Department of Motor Vehicles for the purpose of making refunds to persons who paid the smog impact fee formerly required by Chapter 3.3 (commencing with Section 6261) upon registering a vehicle in California. Each refund shall also include the amount of any penalties incurred by the payer with respect to the fee, and shall also include interest as specified in Sections 1673.2 and 1673.4 of the Vehicle Code. In addition, the appropriate level of court costs, fees, and expenses in the settlement of the case of Jordan v. Department of Motor Vehicles (1999) 75 Cal.App.4th 449, shall be determined through binding arbitration, and all of those fees, costs, or expenses shall be paid with funds from the account.",
     "(c) The amount of any refund made under Section 1673.2 or Section 1673.4 of the Vehicle Code that is returned to the Department of Motor Vehicles because the recipient’s mailing address as shown by the records of the department is incorrect shall be retained in the Smog Impact Fee Refund Account in the Special Deposit Fund until either of the following occurs:",
     "(1) The department is able to ascertain the correct address of the recipient, at which time the refund shall be mailed to that address.",
     "(2) The date upon which those funds are transferred from the Smog Impact Fee Refund Account in the Special Deposit Fund back to the General Fund.",
     "(d) Any unencumbered balance remaining in the account on or after June 30, 2004, shall revert to the General Fund.",
     "(e) The Legislature hereby finds and declares that the amount appropriated under subdivision (b) is a refund of taxes, as described in subdivision (a) of Section 8 of Article XIII of the Constitution, and, as a result, is not included within the “appropriations subject to limitation” of the state, as defined in that subdivision (a)."]
  -- CA:6961@RTC6961.19949038
  | .undoErroneous =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
     "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed. In recovering any erroneous refunds or credits, the board, in its discretion, may issue a deficiency determination in accordance with Article 2 (commencing with Section 6481) or Article 4 (commencing with Section 6536) of Chapter 5. Except in the case of fraud, the determination shall be made within three years from the last day of the month following the quarterly period in which the board made its certification to the Controller that the amount collected was in excess of the amount legally due."]
  -- CA:6962@RTC6962.194136
  | .countyForum =>
    ["The action shall be tried in the County of Sacramento unless the court with the consent of the Attorney General orders a change of place of trial."]
  -- CA:6963@RTC6963.194136
  | .prosecuteError =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:6964@RTC6964.202449916
  | .causedError =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 6961, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
     "(b) This section is operative for any action for recovery under Section 6961 on or after July 1, 1999."]
  -- CA:7051.1@RTC7051.1.198513433
  | .payByPermit =>
    ["The board may adopt rules and regulations which provide for the issuance of a permit to a person who holds a valid seller’s permit which allows the purchase of tangible personal property without payment by the retailer of the tax imposed under this part and any reimbursement of the sales tax to the retailer by that person, if all of the following conditions are met:",
     "(a) That person agrees to report and pay the retailer’s tax liability directly to the board.",
     "(b) The board determines that such a direct payment permit will facilitate the collection of the tax imposed under this part.",
     "(c) The board determines that the issuance of a direct payment permit is to the mutual convenience of the board, the person to whom the direct payment permit is issued, and the retailers whose tax liability will be reported and paid by that person.",
     "(d) The board determines that the issuance of a direct payment permit will not result in a tax loss either in total or on a cash flow basis. To ensure against a potential cash flow loss, the board may accelerate by not more than 10 days the prepayment due dates of a person.",
     "(e) Any person who is issued a direct payment permit shall include with each tax return required to be filed under this part a schedule upon which all local sales and use tax, and any applicable district transactions and use tax, reported on the return as provided in subdivision (a) is allocated to the cities, counties, city and county, redevelopment agencies, and districts to which the tax would have been allocated if it had been reported and paid by the retailers."]
  -- CA:7051.2@RTC7051.2.198513434
  | .wrongAllocation =>
    ["(a) If a holder of a direct payment permit issued by the board pursuant to Section 7051.1 gives an exemption certificate to a retailer for the purpose of paying that retailer’s tax liability to the board, and fails or refuses to pay that retailer’s tax liability to the board on a timely basis, then in addition to that retailer’s tax liability, the direct payment permitholder shall be subject to the same penalty provisions that would apply if that permit holder was the retailer.",
     "(b) If a holder of a direct payment permit issued by the board pursuant to Section 7051.1 does not properly allocate a retailer’s local sales and use tax liability, or that retailer’s district transactions and use tax liability, if applicable, to the cities, counties, city and county, redevelopment agencies, and districts to which those taxes would have been allocated if properly reported by that retailer, then the direct payment permitholder shall be liable to the state for a penalty of 10 percent of the amount of that retailer’s tax liability not properly allocated by the direct payment permitholder for improper allocation due to negligence or intentional disregard of the law."]
  -- CA:7051.3@RTC7051.3.1998151
  | .selfAssessEarlier =>
    ["(a) “Use tax direct payment permit” means a permit issued by the board that allows a taxpayer to self-assess and pay state and local use tax under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) directly to the board.",
     "(b) Every person seeking to pay use taxes directly to the board shall file an application for a use tax direct payment permit. An application for a use tax direct payment permit shall be made upon a form prescribed by the board and shall set forth the name under which the applicant transacts or intends to transact business, the location of the place or places of business where the applicant intends to make direct payment of use tax, and any other information that the board may require. An applicant for a use tax direct payment permit may register as a place to make direct payment of use tax, any of the places of business in this state that the applicant expects to be a place of first use for purchases subject to use tax, in accordance with the requirements of subdivision (d). The application shall be signed by the owner, if a natural person; in the case of an association or partnership, by a member or partner; and in the case of a corporation, by an executive officer or some person specifically authorized by the corporation to sign the application.",
     "(c) Pursuant to an application, a use tax direct payment permit shall be issued to any person who meets all of the following conditions:",
     "(1) The applicant agrees to self-assess and pay directly to the board any use tax liability incurred under this section.",
     "(2) The applicant certifies to the board either of the following:",
     "(A) The applicant is the purchaser for its own use or is the lessee of tangible personal property at a cost of five hundred thousand dollars ($500,000) or more in the aggregate, during the calendar year immediately preceding the application for the permit.",
     "(B) The applicant is a county, city, city and county, or redevelopment agency.",
     "(d) Any person who holds a valid use tax direct payment permit shall self-assess and pay directly to the board use taxes due under this part, Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) for all purchases subject to use tax for which a use tax direct payment exemption certificate was issued, and shall report on the tax return required to be filed by Section 6452, the amount of local use tax applicable to each county, city, city and county, or redevelopment agency in which the first “use,” as defined in Section 6009, occurs.",
     "(e) The board shall allow any holder of a use tax direct payment permit to issue a use tax direct payment certificate to any registered retailer or seller subject to all of the following:",
     "(1) The use tax direct payment certificate shall be in a form prescribed by the board, and shall be signed by, and bear the name, address, and permit number of, the holder of the use tax direct payment permit.",
     "(2) Once a use tax direct payment certificate has been issued by a holder of a use tax direct payment permit, it shall remain effective until revised or withdrawn by the holder of the permit or until the retailer or seller has received actual notice that the permit has been revoked by the board.",
     "(3) A use tax direct payment certificate relieves a person selling property from the duty of collecting use tax only if taken in good faith from a person who holds a use tax direct payment permit. A purchaser who issues a use tax direct payment certificate that is accepted in good faith by a seller or retailer of tangible personal property shall be the sole person liable for any sales tax and related interest and penalties with respect to any transaction that is subsequently determined by the board to be subject to sales tax and not use tax.",
     "(4) Any person who holds a use tax direct payment permit and gives a use tax direct payment certificate to a seller or retailer shall, in addition to any applicable use tax liabilities, be subject to the same penalty provisions that apply to a seller or retailer.",
     "(f) It is the intent of the Legislature that the board administer this part in a manner which assures that local use tax be received by the county, city, city and county, or redevelopment agency where the first use occurs."]
  -- CA:7051.3@RTC7051.3.20262319
  | .selfAssessDigital =>
    ["(a) “Use tax direct payment permit” means a permit issued by the department that allows a taxpayer to self-assess and pay state and local use tax under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) directly to the department.",
     "(b) (1) (A) Every person seeking to pay use taxes directly to the department shall file an application for a use tax direct payment permit. An application for a use tax direct payment permit shall be made upon a form prescribed by the department and shall set forth the name under which the applicant transacts or intends to transact business, the location of the place or places of business where the applicant intends to make direct payment of use tax, and any other information that the department may require.",
     "(B) (i) Except as provided in clause (ii), an applicant for a use tax direct payment permit may register as a place to make direct payment of use tax any of the places of business in this state that the applicant expects to be a place of first use for purchases subject to use tax in accordance with the requirements of subdivision (e).",
     "(ii) An applicant for a use tax direct payment permit who is required to pay use tax directly to the department pursuant to Section 6052 or Section 6201.55 shall register as a place to make direct payment of use tax any of the places of business in this state that the applicant expects to be a place of first use for purchases of digital products transferred electronically or accessed remotely that are subject to use tax in accordance with the requirements of subdivision (e).",
     "(2) The application described in paragraph (1) shall be signed pursuant to the following:",
     "(A) If the owner of the taxpayer is a natural person, the owner shall sign the application.",
     "(B) If the taxpayer is an association or partnership, a member or partner shall sign the application.",
     "(C) If the taxpayer is a corporation, an executive officer or a person specifically authorized by the corporation shall sign the application.",
     "(c) Pursuant to an application, a use tax direct payment permit shall be issued to any person who meets both of the following conditions:",
     "(1) The applicant agrees to self-assess and pay directly to the department any use tax liability incurred under this section.",
     "(2) The applicant certifies to the department either of the following:",
     "(A) The applicant is the purchaser for its own use or is the lessee of tangible personal property at a cost of five hundred thousand dollars ($500,000) or more in the aggregate, during the calendar year immediately preceding the application for the permit.",
     "(B) The applicant is a county, city, or city and county.",
     "(d) A use tax direct payment permit shall be issued to any person required to pay use tax directly to the department on purchases of digital products transferred electronically or accessed remotely pursuant to Section 6052 or 6201.55 for a period of 12 months.",
     "(e) (1) Any person who holds a valid use tax direct payment permit shall self-assess and pay directly to the department use taxes due under this part, Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) for all purchases subject to use tax for which a use tax direct payment exemption certificate was issued, and shall report on the tax return required to be filed by Section 6452, the amount of local use tax applicable to each county, city, or city and county in which the first “use,” as defined in Section 6009, occurs.",
     "(2) A person required to pay use tax directly to the department on purchases of digital products pursuant to Section 6052 or 6201.55 shall issue an exemption certificate to a retailer of digital products transferred electronically or accessed remotely.",
     "(f) The department shall allow any holder of a use tax direct payment permit to issue a use tax direct payment certificate to any registered retailer or seller subject to all of the following:",
     "(1) The use tax direct payment certificate shall be in a form prescribed by the department and shall be signed by, and bear the name, address, and permit number of, the holder of the use tax direct payment permit.",
     "(2) Once a use tax direct payment certificate has been issued by a holder of a use tax direct payment permit, it shall remain effective until revised or withdrawn by the holder of the permit or until the retailer or seller has received actual notice that the permit has been revoked by the department.",
     "(3) A use tax direct payment certificate relieves a person selling property from the duty of collecting use tax only if taken in good faith from a person who holds a use tax direct payment permit. A purchaser who issues a use tax direct payment certificate that is accepted in good faith by a seller or retailer of tangible personal property shall be the sole person liable for any sales tax and related interest and penalties with respect to any transaction that is subsequently determined by the department to be subject to sales tax and not use tax.",
     "(4) Any person who holds a use tax direct payment permit and gives a use tax direct payment certificate to a seller or retailer shall, in addition to any applicable use tax liabilities, be subject to the same penalty provisions that apply to a seller or retailer.",
     "(g) It is the intent of the Legislature that the department administer this part in a manner that assures that local use tax will be received by the county, city, or city and county where the first use occurs.",
     "(h) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:7051@RTC7051.194136
  | .enforcePart =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:7051.5@RTC7051.5.19721351
  | .retailGrocery =>
    ["The board shall prescribe rules and regulations respecting retail grocers who sell both taxable items and exempt food items to provide one or more methods whereby they may report their sales tax liabilities in as simplified a manner as is consistent with law. Such rules and regulations shall be applied equally to all grocers who report their sales tax liabilities thereunder."]
  -- CA:7052@RTC7052.194136
  | .appointOfficers =>
    ["The board may employ accountants, auditors, investigators, assistants, and clerks necessary for the efficient administration of this part and may designate representatives to conduct hearings, prescribe regulations, or perform any other duties imposed by this part or other laws of this State upon the board."]
  -- CA:7053@RTC7053.194136
  | .keepBooks =>
    ["Every seller, every retailer as defined in subdivision (b) of Section 6015, and every person storing, using, or otherwise consuming in this State tangible personal property purchased from a retailer shall keep such records, receipts, invoices, and other pertinent papers in such form as the board may require."]
  -- CA:7054@RTC7054.194136
  | .examineBooks =>
    ["The board or any person authorized in writing by it may examine the books, papers, records, and equipment of any person selling tangible personal property and any person liable for the use tax and may investigate the character of the business of the person in order to verify the accuracy of any return made, or, if no return is made by the person, to ascertain and determine the amount required to be paid."]
  -- CA:7055@RTC7055.194136
  | .custodianReport =>
    ["In administration of the use tax the board may require the filing of reports by any person or class of persons having in his or their possession or custody information relating to sales of tangible personal property the storage, use, or other consumption of which is subject to the tax. The reports shall be filed when the board requires and shall set forth the names and addresses of purchasers of the tangible personal property, the sales price of the property, the date of sale, and such other information as the board may require."]
  -- CA:7058@RTC7058.1974610
  | .mailingCertificate =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:7060@RTC7060.19926711
  | .salesIncentive =>
    ["(a) The board, under regulations prescribed by the board, may establish a reward program for information resulting in the identification of underreported or unreported taxes due under this part. Any reward may not exceed 10 percent of the taxes collected as a result of the information provided. Any person employed by or under contract with any state or federal tax collection agency shall not be eligible for a reward provided pursuant to this section.",
     "(b) Within 21/2 years of the effective date of the act adding this subdivision or within 21/2 years of the commencement of a program pursuant to subdivision (a), whichever is later, the board shall report to the Legislature on all of the following:",
     "(1) The number of informant letters and telephone calls received during the 2-year period following the effective date of the act adding this subdivision or following the commencement of a program pursuant to subdivision (a), whichever is later.",
     "(2) The amount of additional taxes and penalties assessed and collected as a result of this program and the amount of rewards distributed.",
     "(3) The administrative costs incurred in implementing and operating this program.",
     "(c) Rewards paid pursuant to this section shall be paid from amounts appropriated by the Legislature for that purpose."]
  -- CA:7056@RTC7056.19977022
  | .inspectLocal =>
    ["(a) (1) Excepting the information set forth on permits issued under Article 2 (commencing with Section 6066) of Chapter 2, the information set forth on certificates of registration issued pursuant to Section 6226, and the terms of any settlement made pursuant to Section 19442 (as amended by Chapter 138 of the Statutes of 1994), it is unlawful for the board, any person having an administrative duty under this part or any person who obtains access to information contained in, or derived from, sales or transactions and use tax records of the board pursuant to subdivision (b), to make known in any manner whatever the business affairs, operations, or any other information pertaining to any retailer or any other person required to report to the board or pay a tax pursuant to this part, or the amount or source of income, profits, losses, expenditures, or any particular thereof, set forth or disclosed in any return, or to permit any return or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person.",
     "(2) It is also unlawful for any person, other than an officer or employee of a county, city and county, city, or district, who obtains access to information contained in, or derived from, sales or transactions and use tax records of the board pursuant to subdivision (b), to retain that information after that person’s contract with the county, city and county, city, or district has expired.",
     "(3) Notwithstanding paragraphs (1) and (2), the Governor may, by general or special order, authorize examination by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, by the tax officials of Mexico, if a reciprocal agreement exists, or by any other person of the records maintained by the board under this part. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public.",
     "(b) When requested by resolution of the legislative body of any county, city and county, city, or district, the board shall permit any duly authorized officer or employee of the county, city and county, city, or district, or other person designated by that resolution, to examine all of the sales or transactions and use tax records of the board pertaining to the ascertainment of those sales or transactions and use taxes to be collected for the county, city and county, city, or district by the board pursuant to contract entered into between the board and the county, city and county, city, or district under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)). Except as otherwise provided herein, this subdivision shall not be construed to allow any officer, employee, or other person authorized or designated by a county, city and county, city, or district to examine any sales or transactions and use tax records of any taxpayer. The costs that are incurred by the board in complying with a request made pursuant to this subdivision shall be deducted by the board from those revenues collected by the board on behalf of the county, city and county, city, or district making the request.",
     "(1) The resolution shall certify that any person designated by the resolution, other than an officer or employee, meets all of the following conditions:",
     "(A) Has an existing contract with the county, city and county, city, or district to examine those sales and use tax records.",
     "(B) Is required by that contract to disclose information contained in, or derived from, those sales or transactions and use tax records only to an officer or employee of the county, city and county, city, or district who is authorized by the resolution to examine the information.",
     "(C) Is prohibited by that contract from performing consulting services for a retailer during the term of that contract.",
     "(D) Is prohibited by that contract from retaining the information contained in, or derived from, those sales or transactions and use tax records, after that contract has expired.",
     "(2) Information obtained by examination of board records as permitted in this subdivision shall be used only for purposes related to the collection of local sales or transactions and use taxes by the board pursuant to the contract, or for purposes related to other governmental functions of the county, city and county, city, or district set forth in the resolution.",
     "(c) If the board believes that any information obtained pursuant to subdivision (b) has been disclosed to any person not authorized or designated by the resolution of the legislative body of the county, city and county, city, or district, or has been used for purposes not permitted by subdivision (b), then notwithstanding subdivision (b), the board may impose conditions on access to its sales and use tax records which the board considers reasonable, in order to protect the confidentiality of those records.",
     "(d) Predecessors, successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information as to the items included in the measure and amounts of any unpaid tax or amounts of tax required to be collected, interest, and penalties.",
     "(e) For purposes of this section, “reciprocal agreement” means a formal agreement to exchange information between national taxing officials of Mexico and taxing authorities of the State Board of Equalization, the Franchise Tax Board, and the Employment Development Department. Furthermore, the reciprocal agreement shall be limited to the exchange of information which is essential for tax administration purposes only. Taxing authorities of the State of California shall be granted tax information only on California residents. Taxing authorities of Mexico shall be granted tax information only on Mexican nationals."]
  -- CA:7056.5@RTC7056.5.19986232
  | .recordsMisuse =>
    ["(a) Except as otherwise provided by this article or other express provision of law, the information furnished or secured pursuant to this part shall be used solely for the purpose of administering the tax laws or other laws administered by the person or agency obtaining it. Any willful unauthorized inspection or unwarranted disclosure or use of the information by the person or agency, or the employees and officers thereof, is a misdemeanor. For purposes of this section, “inspection” means any examination of confidential information furnished or secured pursuant to this part.",
     "(b) The board shall notify a taxpayer of any known incidents of willful unauthorized inspection or unwarranted disclosure or use of the taxpayer’s confidential tax records, but only if criminal charges have been filed for the willful unauthorized inspection or unwarranted disclosure."]
  -- CA:7056.6@RTC7056.6.200010525
  | .preparerSecrecy =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 (commencing with Section 6451), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
     "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
     "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
     "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:7057@RTC7057.20114558
  | .licenseAccess =>
    ["(a) The board may disclose to state governmental licensing entities identifying information of persons appearing on the list of the 500 largest tax delinquencies pursuant to Section 7063 for purposes of administering Section 494.5 of the Business and Professions Code. “Identifying information” means the name, social security number or taxpayer identification number, and the last known address of the persons appearing on the list of the 500 largest tax delinquencies.",
     "(b) Neither the state governmental licensing entity, nor any officer, employee, or agent, or former officer, employee, or agent of a state governmental licensing entity, may disclose or use any information obtained from the board pursuant to this section, except to administer Section 494.5 of the Business and Professions Code or to inform the public of the denial, refusal to renew, or suspension of a license or the issuance of a temporary license pursuant to Section 494.5 of the Business and Professions Code.",
     "(c) For purposes of this section, state governmental licensing entity means a state governmental licensing entity as defined in Section 494.5 of the Business and Professions Code."]
  -- CA:7057.5@RTC7057.5.20114559
  | .contractAccess =>
    ["(a) The board may disclose to state agencies identifying information of persons appearing on the list of the 500 largest tax delinquencies pursuant to Section 7063 for purposes of administering Section 10295.4 of the Public Contract Code. “Identifying information” means the name, social security number or taxpayer identification number, and the last known address of the persons appearing on the list of the 500 largest tax delinquencies.",
     "(b) A state agency, and any officer, employee, or agent, or former officer, employee, or agent of a state agency, shall not disclose or use any information obtained from the board, pursuant to this section, except to administer Section 10295.4 of the Public Contract Code."]
  -- CA:7063@RTC7063.201145510
  | .listedArrears =>
    ["(a) Notwithstanding any other provision of law, the board shall make available as a matter of public record each quarter a list of the 500 largest tax delinquencies in excess of one hundred thousand dollars ($100,000) under this part. For purposes of compiling the list, a tax delinquency means an amount owed to the board which is all of the following:",
     "(1) Based on a determination made under Article 2 (commencing with Section 6481) or Article 3 (commencing with Section 6511) of Chapter 5 deemed final pursuant to Article 5 (commencing with Section 6561) of Chapter 5, or that is “due and payable” under Article 4 (commencing with Section 6536) of Chapter 5, or self-assessed by the taxpayer.",
     "(2) Recorded as a notice of state tax lien pursuant to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, in any county recorder’s office in this state.",
     "(3) For an amount of tax delinquent for more than 90 days.",
     "(b) For purposes of the list, a tax delinquency does not include any of the following and may not be included on the list:",
     "(1) A delinquency that is under litigation in a court of law.",
     "(2) A delinquency for which payment arrangements have been agreed to by both the taxpayer and the board and the taxpayer is in compliance with the arrangement.",
     "(3) A delinquency for which the taxpayer has filed for bankruptcy protection pursuant to Title 11 of the United States Code.",
     "(c) Each quarterly list shall, with respect to each delinquency, include all the following:",
     "(1) The name of the person or persons liable for payment of the tax and that person’s or persons’ last known address.",
     "(2) The amount of tax delinquency as shown on the notice or notices of state tax lien and any applicable interest or penalties, less any amounts paid.",
     "(3) The earliest date that a notice of state tax lien was filed.",
     "(4) The type of tax that is delinquent.",
     "(d) Prior to making a tax delinquency a matter of public record as required by this section, the board shall provide a preliminary written notice to the person or persons liable for the tax by certified mail, return receipt requested. If within 30 days after issuance of the notice, the person or persons do not remit the amount due or make arrangements with the board for payment of the amount due, the tax delinquency shall be included on the list.",
     "(e) The quarterly list described in subdivision (a) shall include the following:",
     "(1) The telephone number and address of the board office to contact if a person believes placement of his or her name on the list is in error.",
     "(2) The aggregate number of persons that have appeared on the list who have satisfied their delinquencies in their entirety and the dollar amounts, in the aggregate, that have been paid attributable to those delinquencies.",
     "(f) As promptly as feasible, but no later than 5 business days from the occurrence of any of the following, the board shall remove that taxpayer’s name from the list of tax delinquencies:",
     "(1) Tax delinquencies for which the person liable for the tax has contacted the board and resolution of the delinquency has been arranged.",
     "(2) Tax delinquencies for which the board has verified that an active bankruptcy proceeding has been initiated.",
     "(3) Tax delinquencies for which the board has verified that a bankruptcy proceeding has been completed and there are no assets available with which to pay the delinquent amount or amounts.",
     "(4) Tax delinquencies that the board has determined to be uncollectible.",
     "(g) A person whose delinquency appears on the quarterly list, and who satisfies that delinquency in whole or in part, may request the board to include in its quarterly list any payments that person made to satisfy the delinquency. Upon receipt of that request, the board shall include those payments on the list as promptly as feasible.",
     "(h) Notwithstanding subdivision (a), a person whose delinquency appeared on the quarterly list and whose name has been removed pursuant to paragraph (1) of subdivision (f) shall comply with the terms of the arranged resolution. If a person fails to do so, the board shall add that person’s name to the list of delinquencies without providing the prior written notice required by subdivision (d)."]
  -- CA:7070@RTC7070.20042266
  | .salesPardon =>
    ["The board shall develop and administer a tax amnesty program for taxpayers subject to Part 1 (commencing with Section 6001), as provided in this article."]
  -- CA:19730@RTC19730.200422611
  | .incomePardon =>
    ["The Franchise Tax Board shall administer a tax amnesty program for taxpayers subject to Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001), as provided in this chapter."]
  -- CA:7071@RTC7071.20042266
  | .salesTerms =>
    ["The tax amnesty program shall be conducted for a two month period beginning February 1, 2005 through March 31, 2005, inclusive, or during a timeframe ending no later than June 30, 2005. The program shall apply to tax liabilities due and payable for tax reporting periods beginning before January 1, 2003."]
  -- CA:19731@RTC19731.200422611
  | .incomeTerms =>
    ["The tax amnesty program shall be conducted during a two-month period beginning February 1, 2005, and ending March 31, 2005, inclusive, or during a timeframe ending no later than June 30, 2005, pursuant to Section 19733. The program shall apply to tax liabilities for taxable years beginning before January 1, 2003."]
  -- CA:7072@RTC7072.20042266
  | .amnestySales =>
    ["(a) For any taxpayer who meets the requirements of Section 7073:",
     "(1) The board shall waive all penalties imposed by this part, for the tax reporting periods for which tax amnesty is allowed for the nonreporting or underreporting of tax liabilities or the nonpayment of any taxes previously determined or proposed to be determined.",
     "(2) Except as provided in subdivision (b), no criminal action shall be brought against the taxpayer, for the tax reporting periods for which tax amnesty is requested, for the nonreporting or underreporting of tax liabilities.",
     "(b) This section does not apply to violations of this part for which, as of the first day of the amnesty period specified in Section 7071, (1) the taxpayer is on notice of a criminal investigation by a complaint having been filed against him or her or by written notice having been mailed to him or her that he or she is under criminal investigation, or (2) a court proceeding has already been initiated.",
     "(c) No refund or credit shall be granted of any penalty paid prior to the time the taxpayer makes a request for tax amnesty pursuant to Section 7073."]
  -- CA:19732@RTC19732.20053984
  | .amnestyIncome =>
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
  -- CA:7073@RTC7073.20042266
  | .amendSalesClaim =>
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
  -- CA:19733@RTC19733.20053985
  | .amendIncomeClaim =>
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
  -- CA:7074@RTC7074.20053982
  | .salesPastDue =>
    ["(a) Except for taxpayers who have entered into an installment payment agreement pursuant to subdivision (b) of Section 7073, there shall be added to the tax for each period for which amnesty could have been requested:",
     "(1) For amounts that are due and payable on the last date of the amnesty period, an amount equal to 50 percent of the accrued interest payable under Section 6591 for the period beginning on the date in which the tax was due and ending on the last day of the amnesty period specified in Section 7071.",
     "(2) An amount equal to 50 percent of the interest computed under Section 6591 on any final amount, including final deficiencies and self-assessed amounts, for the period beginning on the date in which the tax was due and ending on the last day of the amnesty period specified in Section 7071.",
     "(b) The penalty imposed by this section is in addition to any other penalty imposed under this part.",
     "(c) Article 2 (commencing with Section 6481) does not apply with respect to the assessment or collection of any penalty imposed by subdivision (a)."]
  -- CA:19777.5@RTC19777.5.20053988
  | .incomePastDue =>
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
  -- CA:7075@RTC7075.20042266
  | .salesOldPlan =>
    ["Any taxpayer who has an existing installment payment agreement under Section 6832 as of the start of the amnesty program, and who does not participate in the amnesty program, may not be subject to the penalty imposed under Section 7074."]
  -- CA:19738@RTC19738.20053987
  | .incomeOldPlan =>
    ["Any taxpayer who has an existing installment payment agreement under Section 19008 as of the start of the amnesty program, and who does not participate in the amnesty program, may not be subject to the penalty imposed under Section 19777.5 with respect to amounts payable under that agreement."]
  -- CA:19734@RTC19734.200422611
  | .incomeNoInterest =>
    ["Notwithstanding any other provision of this chapter, if any overpayment of tax shown on an original or amended return filed under this article is refunded or credited within 180 days after the return is filed, no interest shall be allowed under Section 19340 on that overpayment."]
  -- CA:19735@RTC19735.200422611
  | .incomeForms =>
    ["(a) The Franchise Tax Board may issue forms, instructions, notices, rules, or guidelines, and take any other necessary actions, needed to implement this chapter, specifically including any forms, instructions, notices, rules, or guidelines that specify the form and manner of any acceptable form of amnesty application described in Section 19733.",
     "(b) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this chapter."]
  -- CA:7076@RTC7076.20042266
  | .remissionForms =>
    ["The board shall issue forms and instructions and take other actions needed to implement this article. The provisions contained in subdivision (c) of Section 19735, to the extent feasible and practical, shall also apply to the board."]
  -- CA:7077@RTC7077.20042266
  | .publicProgram =>
    ["The board shall adequately publicize the tax penalty amnesty program so as to maximize public awareness of the participation in the program. The board shall coordinate to the highest degree possible its publicity efforts and other actions taken in implementing this article with similar programs administered by the Franchise Tax Board."]
  -- CA:7078@RTC7078.20042266
  | .salesNotice =>
    ["Subdivision (b) of Section 19736, to the extent feasible and practical, shall also apply to the board."]
  -- CA:19736@RTC19736.200422611
  | .incomeNotice =>
    ["(a) The Franchise Tax Board shall conduct a public outreach program and adequately publicize the tax amnesty program so as to maximize public awareness and to make taxpayers aware of the program. In addition, the Franchise Tax Board shall make taxpayers aware of the new and increased penalties associated with taxpayer failure to participate in the tax amnesty program.",
     "(b) The Franchise Tax Board shall make reasonable efforts to identify taxpayer liabilities and, to the extent practicable, will send written notice to taxpayers of their eligibility for the tax amnesty program. However, failure of the Franchise Tax Board to notify a taxpayer of the existence or correct amount of a tax liability eligible for amnesty shall not preclude the taxpayer from participating in the tax amnesty program, nor shall such failure be grounds for abating the penalty imposed under Section 19777.5."]
  -- CA:7076@RTC7076.2003871
  | .managedAssignment =>
    ["(a) The State Board of Equalization shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
     "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:7076.1@RTC7076.1.2003871
  | .auditPrerequisites =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
     "(a) The taxpayer’s business involves few or no statutory exemptions.",
     "(b) The taxpayer’s business involves a single or small number of clearly defined taxability issues.",
     "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
     "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:7076.2@RTC7076.2.2003871
  | .assignedReview =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
     "(1) The board shall identify all of the following:",
     "(A) The audit period covered by the managed audit.",
     "(B) The types of transactions covered by the managed audit.",
     "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
     "(D) The records to be reviewed by the taxpayer.",
     "(E) The manner in which the types of transactions are to be scheduled for review.",
     "(F) The time period for completion of the managed audit.",
     "(G) The time period for the payment of the liability and interest.",
     "(H) Any other criteria that the board may require for completion of the managed audit.",
     "(2) The taxpayer shall:",
     "(A) Examine its books, records, and equipment to determine if it has any unreported tax liability for the audit period.",
     "(B) Make available to the board for verification all computations, books, records, and equipment examined pursuant to subparagraph (A).",
     "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:7076.3@RTC7076.3.2003871
  | .freeToInspect =>
    ["Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 7054."]
  -- CA:7076.4@RTC7076.4.2003871
  | .halfInterestAfterAudit =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:7080@RTC7080.198815741
  | .salesRightsTitle =>
    ["This article shall be known and may be cited as “The Harris-Katz California Taxpayers’ Bill of Rights.”"]
  -- CA:7081@RTC7081.20016702
  | .legislativeAim =>
    ["The Legislature finds and declares that taxes are the most sensitive point of contact between citizens and their government, and that there is a delicate balance between revenue collection and freedom from government oppression. It is the intent of the Legislature to place guarantees in California law to ensure that the rights, privacy, and property of California taxpayers are adequately protected during the process of the assessment and collection of taxes.",
     "The Legislature further finds that the California tax system is based largely on voluntary compliance, and the development of understandable tax laws and taxpayers informed of those laws will improve both voluntary compliance and the relationship between taxpayers and government. It is the further intent of the Legislature to promote improved voluntary taxpayer compliance by improving the clarity of tax laws and efforts to inform the public of the proper application of those laws.",
     "The Legislature further finds and declares that the purpose of any tax proceeding between the State Board of Equalization and a taxpayer is the determination of the taxpayer’s correct amount of tax liability. It is the intent of the Legislature that, in furtherance of this purpose, the State Board of Equalization may inquire into, and shall allow the taxpayer every opportunity to present, all relevant information pertaining to the taxpayer’s liability."]
  -- CA:7082@RTC7082.198815741
  | .applicationOfBill =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:7083@RTC7083.198815741
  | .taxAdvocate =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest which would otherwise accrue shall not be affected by the granting of a stay.",
     "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:7084@RTC7084.19986126
  | .salesEducation =>
    ["(a) The board shall develop and implement a taxpayer education and information program directed at, but not limited to, all of the following groups:",
     "(1) Taxpayers newly registered with the board.",
     "(2) Taxpayer or industry groups identified in the annual report described in Section 7085.",
     "(3) Board audit and compliance staff.",
     "(b) The education and information program shall include all of the following:",
     "(1) Mailings to, or appropriate and effective contact with, the taxpayer groups specified in subdivision (a) which explain in simplified terms the most common areas of noncompliance the taxpayers or industry groups are likely to encounter.",
     "(2) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities as a holder of a seller’s permit or use tax registrant and the most common areas of noncompliance encountered by participants in their business or industry.",
     "(3) Participation in small business seminars and similar programs organized by federal, state, and local agencies.",
     "(4) Revision of taxpayer educational materials currently produced by the board which explain the most common areas of taxpayer nonconformance in simplified terms.",
     "(5) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
     "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:7085@RTC7085.198815741
  | .complianceReport =>
    ["(a) The board shall perform annually a systematic identification of areas of recurrent taxpayer noncompliance and shall report its findings in its annual report submitted pursuant to Section 15616 of the Government Code.",
     "(b) As part of the identification process described in subdivision (a), the board shall do both of the following:",
     "(1) Compile and analyze sample data from its audit process, including, but not limited to, all of the following:",
     "(A) The statute or regulation violated by the taxpayer.",
     "(B) The amount of tax involved.",
     "(C) The industry or business engaged in by the taxpayer.",
     "(D) The number of years covered in the audit period.",
     "(E) Whether or not professional tax preparation assistance was utilized by the taxpayer.",
     "(F) Whether sales and use tax returns were filed by the taxpayer.",
     "(2) Conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Sales and Use Tax Law which may further facilitate achievement of the legislative findings.",
     "(c) The board shall include in its report recommendations for improving taxpayer compliance and uniform administration, including, but not limited to, all of the following:",
     "(1) Changes in statute or board regulations.",
     "(2) Improvement of training of board personnel.",
     "(3) Improvement of taxpayer communication and education."]
  -- CA:7086@RTC7086.198815741
  | .simpleExplanation =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language which explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include the statement in the annual tax information bulletins which are mailed to taxpayers."]
  -- CA:7087@RTC7087.19914022
  | .quotaBan =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
     "(1) To evaluate individual officers or employees.",
     "(2) To impose or suggest revenue quotas or goals, other than quotas or goals with respect to accounts receivable.",
     "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
     "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:7088@RTC7088.198815741
  | .contactQuality =>
    ["(a) The board shall develop and implement a program which will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate.",
     "(b) The board shall report to the Legislature on the implementation of this program in its annual report."]
  -- CA:7089@RTC7089.198815741
  | .delayReview =>
    ["No later than July 1, 1989, the board shall, in cooperation with the State Bar of California, the California Society of Certified Public Accountants, the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard time frames and special review of cases which take more time than the appropriate standard time frame."]
  -- CA:7090@RTC7090.198815741
  | .recordingNotice =>
    ["Procedures of the board, relating to protest hearings before board hearing officers, shall include all of the following:",
     "(a) Any hearing shall be held at a reasonable time at a board office which is convenient to the taxpayer.",
     "(b) The hearing may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
     "(c) The taxpayer shall be informed prior to any hearing that he or she has a right to have present at the hearing his or her attorney, accountant, or other designated agent."]
  -- CA:7092@RTC7092.198815741
  | .discipline =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
     "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
     "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
     "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include sales and use tax violations.",
     "(e) For the purposes of this section:",
     "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
     "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:7094@RTC7094.20181811
  | .cdtfaLevy =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
     "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
     "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
     "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
     "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
     "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
     "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
     "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
     "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
     "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section does not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:7094.1@RTC7094.1.19986128
  | .returnedProperty =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
     "(1) The levy on the property was not in accordance with the law.",
     "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 6832 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
     "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
     "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 7096."]
  -- CA:21016@RTC21016.199993135
  | .ftbLevy =>
    ["(a) The board shall release any levy issued pursuant to Part 10.2 (commencing with Section 18401) on any property in the event of any circumstances deemed appropriate by the board, including, but not limited to, the following:",
     "(1) The expense of the sale process to the state exceeds the liability for which the levy is made.",
     "(2) The Taxpayers’ Rights Advocate orders the release of the levy upon his or her finding that the levy threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
     "(3) The proceeds from the sale would not result in a reasonable reduction of the debt.",
     "(4) The levy was issued not in accordance with administrative procedures.",
     "(5) The taxpayer has entered into an installment payment agreement under Section 19008 to satisfy the tax liability for which the levy was made, unless that or another agreement allows for the levy.",
     "(6) The release of the levy will facilitate the collection of the tax liability or will be in the best interest of the taxpayer and the state.",
     "(b) The board shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure.",
     "(c) This section shall not apply to the seizure of any property as a result of a jeopardy assessment authorized by Article 5 (commencing with Section 19081) of Chapter 4 of Part 10.2.",
     "(d) In the case of a levy on salary or wages payable to or received by the taxpayer, in accordance with Chapter 5 (commencing with Section 706.010) of Division 2 of Title 9 of the Code of Civil Procedure, upon agreement with the taxpayer that the tax is not collectible, the board shall release the levy as soon as practicable. This subdivision shall not apply if the debt for which the levy is issued has been discharged from collectibility pursuant to Section 16301.6 of the Government Code, except if the debt is satisfied.",
     "(e) The amendments made by the act adding this subdivision are operative for salary or wages subject to levy on or after the effective date of the act adding this subdivision."]
  -- CA:7095@RTC7095.198815741
  | .salesExemptLevy =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:21017@RTC21017.198815732
  | .incomeExemptLevy =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) of Division 2 to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:7096@RTC7096.20132531
  | .salesBankFee =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in the form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
     "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
     "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
     "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:21018@RTC21018.20053495
  | .incomeBankFee =>
    ["(a) A person may file a claim with the board for reimbursement of charges or fees imposed on the person by an unrelated business entity as the direct result of an erroneous levy, erroneous processing action, or erroneous collection action by the board. Charges that may be reimbursed include an unrelated business entity’s usual and customary charge for complying with the levy instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy, erroneous processing action, or erroneous collection action and are paid by the person and not waived by the unrelated business entity or otherwise reimbursed. Each claimant applying for reimbursement shall file a claim with the board which shall be in such form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that all of the following conditions have been satisfied:",
     "(1) The erroneous levy, erroneous processing action, or erroneous collection action was caused by an error made by the board.",
     "(2) Prior to the erroneous levy, erroneous processing action, or erroneous collection action, the person responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the person’s position. This provision may be waived by the board for reasonable cause.",
     "(3) The charge or fee has not been waived by the unrelated business entity or otherwise reimbursed.",
     "(b) Claims pursuant to this section shall be filed within 90 days from the date of the erroneous levy, erroneous processing action, or erroneous collection action. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies a claim, the claimant shall be notified in writing of the reason or reasons for the denial of the claim. The board may extend the period for filing a claim under this section.",
     "(c) Charges and fees that may be reimbursed under the authority of this section are limited to the usual and customary charges and fees imposed by a business entity in the ordinary course of business."]
  -- CA:7097@RTC7097.202247412
  | .lienCorrection =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
     "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 6536) of Chapter 5.",
     "(c) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and the receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
     "(d) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
     "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
     "(A) Release or subordination will facilitate the collection of the tax liability.",
     "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
     "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
     "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:21019@RTC21019.199760016
  | .incomeLien =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the board shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the board for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
     "(b) The lien shall not be filed or recorded if the taxpayer demonstrates to the board by substantial evidence, within 30 days after receiving the notice, that a filing or recording of a lien would be in error. The preliminary notice required by this section shall not apply to jeopardy assessments authorized by Article 5 (commencing with Section 19081) of Chapter 4 of Part 10.2.",
     "(c) If after filing or recording the lien, the board determines that its action was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but not later than seven working days, after this determination or the receipt of the lien recording information, whichever is later. The release shall contain a statement that the lien was filed in error. If the erroneous lien is obstructing a lawful transaction, the board shall immediately issue a release of lien to the appropriate party. Upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
     "(d) The procedures described in subdivision (c) shall apply to liens that are filed or recorded in either of the following ways:",
     "(1) Not in accordance with administrative procedures.",
     "(2) After the taxpayer has entered into an installment payment agreement under Section 19008 to satisfy the tax liability for which the lien was filed or recorded, unless the agreement provides for the filing or recording of the lien.",
     "(e) If after filing or recording the lien, the board determines that a release of the lien will facilitate the collection of the tax liability or will be in the best interest of the taxpayer and the state, it shall mail a release of that lien to the taxpayer and the entity recording the lien. If the lien is obstructing a lawful transaction and its release will facilitate the collection of the tax liability, or will be in the best interest of the taxpayer and the state, the board shall immediately do both of the following:",
     "(1) Issue a release of lien to the appropriate party.",
     "(2) Upon the request of the taxpayer, mail a copy of the release to the credit reporting companies, financial institutions, or any creditor whose name and address is provided by the taxpayer.",
     "(f) This section shall not limit the circumstances in which the Franchise Tax Board may release a lien. The Franchise Tax Board may release a lien under any circumstances to facilitate the collection of the tax liability or, if that release is in the best interest of the taxpayer and state, and take any action associated with the release of that lien it deems appropriate.",
     "(g) The amendments made by the act adding this subdivision are operative on or after January 1, 1998."]
  -- CA:7098@RTC7098.19896546
  | .permitMail =>
    ["For the purposes of this part only, the board shall not revoke or suspend a person’s permit pursuant to Section 6070 or 6072 unless the board has mailed a notice preliminary to revocation or suspension which indicates that the person’s permit will be revoked or suspended by a date certain pursuant to that section. The board shall mail the notice preliminary to revocation or suspension to the taxpayer at least 60 days before the date certain."]
  -- US:6325
  | .federalLien =>
    ["Subject to such regulations as the Secretary may prescribe, the Secretary shall issue a certificate of release of any lien imposed with respect to any internal revenue tax not later than 30 days after the day on which—",
     "The Secretary finds that the liability for the amount assessed, together with all interest in respect thereof, has been fully satisfied or has become legally unenforceable; or",
     "There is furnished to the Secretary and accepted by him a bond that is conditioned upon the payment of the amount assessed, together with all interest in respect thereof, within the time prescribed by law (including any extension of such time), and that is in accordance with such requirements relating to terms, conditions, and form of the bond and sureties thereon, as may be specified by such regulations.",
     "Subject to such regulations as the Secretary may prescribe, the Secretary may issue a certificate of discharge of any part of the property subject to any lien imposed under this chapter if the Secretary finds that the fair market value of that part of such property remaining subject to the lien is at least double the amount of the unsatisfied liability secured by such lien and the amount of all other liens upon such property which have priority over such lien.",
     "Subject to such regulations as the Secretary may prescribe, the Secretary may issue a certificate of discharge of any part of the property subject to the lien if—",
     "there is paid over to the Secretary in partial satisfaction of the liability secured by the lien an amount determined by the Secretary, which shall not be less than the value, as determined by the Secretary, of the interest of the United States in the part to be so discharged, or",
     "the Secretary determines at any time that the interest of the United States in the part to be so discharged has no value.",
     "In determining the value of the interest of the United States in the part to be so discharged, the Secretary shall give consideration to the value of such part and to such liens thereon as have priority over the lien of the United States.",
     "Subject to such regulations as the Secretary may prescribe, the Secretary may issue a certificate of discharge of any part of the property subject to the lien if such part of the property is sold and, pursuant to an agreement with the Secretary, the proceeds of such sale are to be held, as a fund subject to the liens and claims of the United States, in the same manner and with the same priority as such liens and claims had with respect to the discharged property.",
     "At the request of the owner of any property subject to any lien imposed by this chapter, the Secretary shall issue a certificate of discharge of such property if such owner—",
     "deposits with the Secretary an amount of money equal to the value of the interest of the United States (as determined by the Secretary) in the property; or",
     "furnishes a bond acceptable to the Secretary in a like amount.",
     "The Secretary shall refund the amount so deposited (and shall pay interest at the overpayment rate under section 6621), and shall release such bond, to the extent that the Secretary determines that—",
     "the unsatisfied liability giving rise to the lien can be satisfied from a source other than such property; or",
     "the value of the interest of the United States in the property is less than the Secretary’s prior determination of such value.",
     "If no action is filed under section 7426(a)(4) within the period prescribed therefor, the Secretary shall, within 60 days after the expiration of such period—",
     "apply the amount deposited, or collect on such bond, to the extent necessary to satisfy the unsatisfied liability secured by the lien; and",
     "refund (with interest as described in subparagraph (B)) any portion of the amount deposited which is not used to satisfy such liability.",
     "Subparagraph (A) shall not apply if the owner of the property is the person whose unsatisfied liability gave rise to the lien.",
     "Subject to such regulations as the Secretary may prescribe, the Secretary may issue a certificate of discharge of any or all of the property subject to any lien imposed by section 6324 if the Secretary finds that the liability secured by such lien has been fully satisfied or provided for.",
     "Subject to such regulations as the Secretary may prescribe, the Secretary may issue a certificate of subordination of any lien imposed by this chapter upon any part of the property subject to such lien if—",
     "there is paid over to the Secretary an amount equal to the amount of the lien or interest to which the certificate subordinates the lien of the United States,",
     "the Secretary believes that the amount realizable by the United States from the property to which the certificate relates, or from any other property subject to the lien, will ultimately be increased by reason of the issuance of such certificate and that the ultimate collection of the tax liability will be facilitated by such subordination, or",
     "in the case of any lien imposed by section 6324B, if the Secretary determines that the United States will be adequately secured after such subordination.",
     "If the Secretary determines that, because of confusion of names or otherwise, any person (other than the person against whom the tax was assessed) is or may be injured by the appearance that a notice of lien filed under section 6323 refers to such person, the Secretary may issue a certificate that the lien does not attach to the property of such person.",
     "Except as provided in paragraphs (2) and (3), if a certificate is issued pursuant to this section by the Secretary and is filed in the same office as the notice of lien to which it relates (if such notice of lien has been filed) such certificate shall have the following effect:",
     "in the case of a certificate of release, such certificate shall be conclusive that the lien referred to in such certificate is extinguished;",
     "in the case of a certificate of discharge, such certificate shall be conclusive that the property covered by such certificate is discharged from the lien;",
     "in the case of a certificate of subordination, such certificate shall be conclusive that the lien or interest to which the lien of the United States is subordinated is superior to the lien of the United States; and",
     "in the case of a certificate of nonattachment, such certificate shall be conclusive that the lien of the United States does not attach to the property of the person referred to in such certificate.",
     "If the Secretary determines that a certificate of release or nonattachment of a lien imposed by section 6321 was issued erroneously or improvidently, or if a certificate of release of such lien was issued pursuant to a collateral agreement entered into in connection with a compromise under section 7122 which has been breached, and if the period of limitation on collection after assessment has not expired, the Secretary may revoke such certificate and reinstate the lien—",
     "by mailing notice of such revocation to the person against whom the tax was assessed at his last known address, and",
     "by filing notice of such revocation in the same office in which the notice of lien to which it relates was filed (if such notice of lien had been filed).",
     "Such reinstated lien (i) shall be effective on the date notice of revocation is mailed to the taxpayer in accordance with the provisions of subparagraph (A), but not earlier than the date on which any required filing of notice of revocation is filed in accordance with the provisions of subparagraph (B), and (ii) shall have the same force and effect (as of such date), until the expiration of the period of limitation on collection after assessment, as a lien imposed by section 6321 (relating to lien for taxes).",
     "Notwithstanding any other provision of this subtitle, any lien imposed by this chapter shall attach to any property with respect to which a certificate of discharge has been issued if the person liable for the tax reacquires such property after such certificate has been issued.",
     "If a certificate or notice issued pursuant to this section may not be filed in the office designated by State law in which the notice of lien imposed by section 6321 is filed, such certificate or notice shall be effective if filed in the office of the clerk of the United States district court for the judicial district in which such office is situated.",
     "For provisions relating to bonds, see chapter 73 (sec. 7101 and following)."]
  -- US:7426
  | .challengeValue =>
    ["If a levy has been made on property or property has been sold pursuant to a levy, any person (other than the person against whom is assessed the tax out of which such levy arose) who claims an interest in or lien on such property and that such property was wrongfully levied upon may bring a civil action against the United States in a district court of the United States. Such action may be brought without regard to whether such property has been surrendered to or sold by the Secretary.",
     "If property has been sold pursuant to a levy, any person (other than the person against whom is assessed the tax out of which such levy arose) who claims an interest in or lien on such property junior to that of the United States and to be legally entitled to the surplus proceeds of such sale may bring a civil action against the United States in a district court of the United States.",
     "If property has been sold pursuant to an agreement described in section 6325(b)(3) (relating to substitution of proceeds of sale), any person who claims to be legally entitled to all or any part of the amount held as a fund pursuant to such agreement may bring a civil action against the United States in a district court of the United States.",
     "If a certificate of discharge is issued to any person under section 6325(b)(4) with respect to any property, such person may, within 120 days after the day on which such certificate is issued, bring a civil action against the United States in a district court of the United States for a determination of whether the value of the interest of the United States (if any) in such property is less than the value determined by the Secretary. No other action may be brought by such person for such a determination.",
     "The district court shall have jurisdiction to grant only such of the following forms of relief as may be appropriate in the circumstances:",
     "If a levy or sale would irreparably injure rights in property which the court determines to be superior to rights of the United States in such property, the court may grant an injunction to prohibit the enforcement of such levy or to prohibit such sale.",
     "If the court determines that such property has been wrongfully levied upon, the court may—",
     "order the return of specific property if the United States is in possession of such property;",
     "grant a judgment for the amount of money levied upon; or",
     "if such property was sold, grant a judgment for an amount not exceeding the greater of—",
     "the amount received by the United States from the sale of such property, or",
     "the fair market value of such property immediately before the levy.",
     "For the purposes of subparagraph (C), if the property was declared purchased by the United States at a sale pursuant to section 6335(e) (relating to manner and conditions of sale), the United States shall be treated as having received an amount equal to the minimum price determined pursuant to such section or (if larger) the amount received by the United States from the resale of such property.",
     "If the court determines that the interest or lien of any party to an action under this section was transferred to the proceeds of a sale of such property, the court may grant a judgment in an amount equal to all or any part of the amount of the surplus proceeds of such sale.",
     "If the court determines that a party has an interest in or lien on the amount held as a fund pursuant to an agreement described in section 6325(b)(3) (relating to substitution of proceeds of sale), the court may grant a judgment in an amount equal to all or any part of the amount of such fund.",
     "If the court determines that the Secretary’s determination of the value of the interest of the United States in the property for purposes of section 6325(b)(4) exceeds the actual value of such interest, the court shall grant a judgment ordering a refund of the amount deposited, and a release of the bond, to the extent that the aggregate of the amounts thereof exceeds such value determined by the court.",
     "For purposes of an adjudication under this section, the assessment of tax upon which the interest or lien of the United States is based shall be conclusively presumed to be valid.",
     "No action may be maintained against any officer or employee of the United States (or former officer or employee) or his personal representative with respect to any acts for which an action could be maintained under this section.",
     "If an action, which could be brought against the United States under this section, is improperly brought against any officer or employee of the United States (or former officer or employee) or his personal representative, the court shall order, upon such terms as are just, that the pleadings be amended to substitute the United States as a party for such officer or employee as of the time such action was commenced upon proper service of process on the United States.",
     "The provisions of section 7422(a) (relating to prohibition of suit prior to filing claim for refund) shall not apply to actions under this section.",
     "Interest shall be allowed at the overpayment rate established under section 6621—",
     "in the case of a judgment pursuant to subsection (b)(2)(B), from the date the Secretary receives the money wrongfully levied upon to the date of payment of such judgment;",
     "in the case of a judgment pursuant to subsection (b)(2)(C), from the date of the sale of the property wrongfully levied upon to the date of payment of such judgment; and",
     "in the case of a judgment pursuant to subsection (b)(5) which orders a refund of any amount, from the date the Secretary received such amount to the date of payment of such judgment.",
     "Notwithstanding subsection (b), if, in any action brought under this section, there is a finding that any officer or employee of the Internal Revenue Service recklessly or intentionally, or by reason of negligence, disregarded any provision of this title the defendant shall be liable to the plaintiff in an amount equal to the lesser of $1,000,000 ($100,000 in the case of negligence) or the sum of—",
     "actual, direct economic damages sustained by the plaintiff as a proximate result of the reckless or intentional or negligent disregard of any provision of this title by the officer or employee (reduced by any amount of such damages awarded under subsection (b)); and",
     "the costs of the action.",
     "The rules of section 7433(d) shall apply for purposes of this subsection.",
     "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
     "For period of limitation, see section 6532(c)."]
  -- CA:19226@RTC19226.199993121
  | .ownerReview =>
    ["(a) At the request of the owner whose property is subject to any lien under Section 19221, the Franchise Tax Board shall issue a release of lien from that property if the owner is not the person whose unsatisfied liability gave rise to the lien and the owner does either of the following:",
     "(1) Deposits with the Franchise Tax Board an amount of money equal to the value of the interest of the state (as determined by the Franchise Tax Board) in the property.",
     "(2) Furnishes a bond acceptable to the Franchise Tax Board in a like amount.",
     "(b) The Franchise Tax Board shall refund the amount so deposited, pay interest at the overpayment rate under Section 19521, and release the bond, to the extent the Franchise Tax Board determines that either of the following apply:",
     "(1) The unsatisfied liability giving rise to the lien can be satisfied from a source other than the property for which the deposit or bond is made.",
     "(2) The value of the interest of the state in the property is less than the Franchise Tax Board’s prior determination of the value.",
     "(c) If no request is made under subdivision (d), within the period prescribed, the Franchise Tax Board shall do both of the following within 60 days after the expiration of the period:",
     "(1) Apply the amount deposited or collected on the bond, to the extent necessary to satisfy the unsatisfied liability secured by the lien.",
     "(2) Refund (with interest at the overpayment rate under Section 19521) any portion of the amount deposited which is not used to satisfy the liability.",
     "(d) If a release is issued pursuant to this section, the owner may, within 60 days after the day on which the release is issued, request the Franchise Tax Board as provided under subdivision (f) to determine whether the value of the interest of the state (if any) is less than the Franchise Tax Board’s prior determination of the value. No other action may be brought by the owner for a determination.",
     "(e) This section shall not limit the circumstances in which the Franchise Tax Board may release a lien under any circumstances to facilitate the collection of the tax liability or, if that release is in the best interest of the taxpayer and the state, take any action associated with the release of that lien it deems appropriate.",
     "(f) The Taxpayers’ Rights Advocate shall establish procedures for an independent departmental administrative review for requests made under subdivision (d). This administrative review shall not be subject to Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of the Government Code. If the administrative review determines that the Franchise Tax Board’s previous determination of the value of the interest of the state in the property for purposes of this section exceeds the actual value of the state’s interest, the board shall provide a refund of the amount deposited and a release of the bond, to the extent that the aggregate of the amounts thereof exceeds the value so determined. In the case of a refund issued pursuant to this subdivision, interest shall be allowed at the rate prescribed for overpayments from the date the Franchise Tax Board receives the amount to the date of refund.",
     "(g) This section shall be operative on the effective date of the act adding this section."]
  -- US:6343
  | .hardshipLevy =>
    ["Under regulations prescribed by the Secretary, the Secretary shall release the levy upon all, or part of, the property or rights to property levied upon and shall promptly notify the person upon whom such levy was made (if any) that such levy has been released if—",
     "the liability for which such levy was made is satisfied or becomes unenforceable by reason of lapse of time,",
     "release of such levy will facilitate the collection of such liability,",
     "the taxpayer has entered into an agreement under section 6159 to satisfy such liability by means of installment payments, unless such agreement provides otherwise,",
     "the Secretary has determined that such levy is creating an economic hardship due to the financial condition of the taxpayer, or",
     "the fair market value of the property exceeds such liability and release of the levy on a part of such property could be made without hindering the collection of such liability.",
     "For purposes of subparagraph (C), the Secretary is not required to release such levy if such release would jeopardize the secured creditor status of the Secretary.",
     "In the case of any tangible personal property essential in carrying on the trade or business of the taxpayer, the Secretary shall provide for an expedited determination under paragraph (1) if levy on such tangible personal property would prevent the taxpayer from carrying on such trade or business.",
     "The release of levy on any property under paragraph (1) shall not prevent any subsequent levy on such property.",
     "If the Secretary determines that property has been wrongfully levied upon, it shall be lawful for the Secretary to return—",
     "the specific property levied upon,",
     "an amount of money equal to the amount of money levied upon, or",
     "an amount of money equal to the amount of money received by the United States from a sale of such property.",
     "Property may be returned at any time. An amount equal to the amount of money levied upon or received from such sale may be returned at any time before the expiration of 2 years from the date of such levy. For purposes of paragraph (3), if property is declared purchased by the United States at a sale pursuant to section 6335(e) (relating to manner and conditions of sale), the United States shall be treated as having received an amount of money equal to the minimum price determined pursuant to such section or (if larger) the amount received by the United States from the resale of such property.",
     "Interest shall be allowed and paid at the overpayment rate established under section 6621—",
     "in a case described in subsection (b)(2), from the date the Secretary receives the money to a date (to be determined by the Secretary) preceding the date of return by not more than 30 days, or",
     "in a case described in subsection (b)(3), from the date of the sale of the property to a date (to be determined by the Secretary) preceding the date of return by not more than 30 days.",
     "If—",
     "any property has been levied upon, and",
     "the Secretary determines that—",
     "the levy on such property was premature or otherwise not in accordance with administrative procedures of the Secretary,",
     "the taxpayer has entered into an agreement under section 6159 to satisfy the tax liability for which the levy was imposed by means of installment payments, unless such agreement provides otherwise,",
     "the return of such property will facilitate the collection of the tax liability, or",
     "with the consent of the taxpayer or the National Taxpayer Advocate, the return of such property would be in the best interests of the taxpayer (as determined by the National Taxpayer Advocate) and the United States,",
     "the provisions of subsection (b) shall apply in the same manner as if such property had been wrongly levied upon, except that no interest shall be allowed under subsection (c).",
     "In the case of a levy on the salary or wages payable to or received by the taxpayer, upon agreement with the taxpayer that the tax is not collectible, the Secretary shall release such levy as soon as practicable.",
     "If the Secretary determines that an individual’s account or benefit under an eligible retirement plan (as defined in section 402(c)(8)(B)) has been levied upon in a case to which subsection (b) or (d)(2)(A) applies and property or an amount of money is returned to the individual—",
     "the individual may contribute such property or an amount equal to the sum of—",
     "the amount of money so returned by the Secretary, and",
     "interest paid under subsection (c) on such amount of money,",
     "into such eligible retirement plan if such contribution is permitted by the plan, or into an individual retirement plan (other than an endowment contract) to which a rollover contribution of a distribution from such eligible retirement plan is permitted, but only if such contribution is made not later than the due date (not including extensions) for filing the return of tax for the taxable year in which such property or amount of money is returned, and",
     "the Secretary shall, at the time such property or amount of money is returned, notify such individual that a contribution described in subparagraph (A) may be made.",
     "The distribution on account of the levy and any contribution under paragraph (1) with respect to the return of such distribution shall be treated for purposes of this title as if such distribution and contribution were described in section 402(c), 402A(c)(3), 403(a)(4), 403(b)(8), 408(d)(3), 408A(d)(3), or 457(e)(16), whichever is applicable; except that—",
     "the contribution shall be treated as having been made for the taxable year in which the distribution on account of the levy occurred, and the interest paid under subsection (c) shall be treated as earnings within the plan after the contribution and shall not be included in gross income, and",
     "such contribution shall not be taken into account under section 408(d)(3)(B).",
     "If any amount is includible in gross income for a taxable year by reason of a distribution on account of a levy referred to in paragraph (1) and any portion of such amount is treated as a rollover contribution under paragraph (2), any tax imposed by chapter 1 on such portion shall not be assessed, and if assessed shall be abated, and if collected shall be credited or refunded as an overpayment made on the due date for filing the return of tax for such taxable year.",
     "Subparagraph (A) shall not apply to a rollover contribution under this subsection which is made from an eligible retirement plan which is not a Roth IRA or a designated Roth account (within the meaning of section 402A) to a Roth IRA or a designated Roth account under an eligible retirement plan.",
     "Notwithstanding subsection (d), interest shall be allowed under subsection (c) in a case in which the Secretary makes a determination described in subsection (d)(2)(A) with respect to a levy upon an individual retirement plan.",
     "For purposes of paragraph (1)(A), section 408(d)(3)(C) shall be disregarded in determining whether an individual retirement plan is a plan to which a rollover contribution of a distribution from the plan levied upon is permitted."]
  -- US:7432
  | .failureToRelease =>
    ["If any officer or employee of the Internal Revenue Service knowingly, or by reason of negligence, fails to release a lien under section 6325 on property of the taxpayer, such taxpayer may bring a civil action for damages against the United States in a district court of the United States.",
     "In any action brought under subsection (a), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the sum of—",
     "actual, direct economic damages sustained by the plaintiff which, but for the actions of the defendant, would not have been sustained, plus",
     "the costs of the action.",
     "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
     "A judgment for damages shall not be awarded under subsection (b) unless the court determines that the plaintiff has exhausted the administrative remedies available to such plaintiff within the Internal Revenue Service.",
     "The amount of damages awarded under subsection (b)(1) shall be reduced by the amount of such damages which could have reasonably been mitigated by the plaintiff.",
     "Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy and may be brought only within 2 years after the date the right of action accrues.",
     "The Secretary shall by regulation prescribe reasonable procedures for a taxpayer to notify the Secretary of the failure to release a lien under section 6325 on property of the taxpayer."]
  -- US:7433
  | .collectionHarm =>
    ["If, in connection with any collection of Federal tax with respect to a taxpayer, any officer or employee of the Internal Revenue Service recklessly or intentionally, or by reason of negligence, disregards any provision of this title, or any regulation promulgated under this title, such taxpayer may bring a civil action for damages against the United States in a district court of the United States. Except as provided in section 7432, such civil action shall be the exclusive remedy for recovering damages resulting from such actions.",
     "In any action brought under subsection (a) or petition filed under subsection (e), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the lesser of $1,000,000 ($100,000, in the case of negligence) or the sum of—",
     "actual, direct economic damages sustained by the plaintiff as a proximate result of the reckless or intentional or negligent actions of the officer or employee, and",
     "the costs of the action.",
     "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
     "A judgment for damages shall not be awarded under subsection (b) unless the court determines that the plaintiff has exhausted the administrative remedies available to such plaintiff within the Internal Revenue Service.",
     "The amount of damages awarded under subsection (b)(1) shall be reduced by the amount of such damages which could have reasonably been mitigated by the plaintiff.",
     "Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy and may be brought only within 2 years after the date the right of action accrues.",
     "If, in connection with any collection of Federal tax with respect to a taxpayer, any officer or employee of the Internal Revenue Service willfully violates any provision of section 362 (relating to automatic stay) or 524 (relating to effect of discharge) of title 11, United States Code (or any successor provision), or any regulation promulgated under such provision, such taxpayer may petition the bankruptcy court to recover damages against the United States.",
     "Except as provided in subparagraph (B), notwithstanding section 105 of such title 11, such petition shall be the exclusive remedy for recovering damages resulting from such actions.",
     "Subparagraph (A) shall not apply to an action under section 362(h) of such title 11 for a violation of a stay provided by section 362 of such title; except that—",
     "administrative and litigation costs in connection with such an action may only be awarded under section 7430; and",
     "administrative costs may be awarded only if incurred on or after the date that the bankruptcy petition is filed."]
  -- CA:7099@RTC7099.198815741
  | .salesDamages =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
     "(b) In any action brought under subdivision (a), upon a finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
     "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
     "(2) Reasonable litigation costs, as defined for purposes of Section 7156.",
     "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
     "(d) Whenever it appears to the court that the taxpayer’s position in the proceedings brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:21021@RTC21021.201686290
  | .incomeDamages =>
    ["(a) If any officer or employee of the board recklessly disregards board published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
     "(b) In any action brought under subdivision (a), upon a finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
     "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
     "(2) Reasonable litigation costs, as defined for purposes of Section 19717.",
     "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
     "(d) Whenever it appears to the court that the taxpayer’s position in the proceedings brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)."]
  -- US:7435
  | .irsExchanged =>
    ["If any officer or employee of the United States intentionally compromises the determination or collection of any tax due from an attorney, certified public accountant, or enrolled agent representing a taxpayer in exchange for information conveyed by the taxpayer to the attorney, certified public accountant, or enrolled agent for purposes of obtaining advice concerning the taxpayer’s tax liability, such taxpayer may bring a civil action for damages against the United States in a district court of the United States. Such civil action shall be the exclusive remedy for recovering damages resulting from such actions.",
     "In any action brought under subsection (a), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the lesser of $500,000 or the sum of—",
     "actual, direct economic damages sustained by the plaintiff as a proximate result of the information disclosure, and",
     "the costs of the action.",
     "Damages shall not include the taxpayer’s liability for any civil or criminal penalties, or other losses attributable to incarceration or the imposition of other criminal sanctions.",
     "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
     "Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy and may be brought only within 2 years after the date the actions creating such liability would have been discovered by exercise of reasonable care.",
     "Upon a certification by the Commissioner or the Commissioner’s delegate that there is an ongoing investigation or prosecution of the taxpayer, the district court before which an action under this section is pending shall stay all proceedings with respect to such action pending the conclusion of the investigation or prosecution.",
     "Subsection (a) shall not apply to information conveyed to an attorney, certified public accountant, or enrolled agent for the purpose of perpetrating a fraud or crime."]
  -- CA:21022@RTC21022.199760017
  | .ftbExchanged =>
    ["(a) Except as provided in subdivision (f), if any officer or employee of the board intentionally settles the determination or compromises the collection of any tax due from an attorney, certified public accountant, or tax preparer (as defined in subdivision (b) of Section 19169) representing a taxpayer, in exchange for information conveyed by the taxpayer to the attorney, certified public accountant, or tax preparer for purposes of obtaining advice concerning the taxpayer’s tax liability, the taxpayer may bring a civil action for damages against the State of California in superior court. The civil action shall be the exclusive remedy for recovering damages resulting from the acts described in this subdivision.",
     "(b) In any action brought under subdivision (a), upon the finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the lesser of five hundred thousand dollars ($500,000) or the sum of all the following:",
     "(1) Actual, direct economic damages sustained by the plaintiff as a proximate result of the information disclosure.",
     "(2) The costs of the action.",
     "(c) Damages shall not include the taxpayer’s liability for any civil or criminal penalties or other losses attributable to incarceration or the imposition of other criminal sanctions.",
     "(d) Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy, and may be brought only within two years after the date the actions creating the liability would have been discovered by the exercise of reasonable care.",
     "(e) Upon certification of the executive officer of the board, or the executive officer’s delegate, that criminal charges have been filed against the taxpayer, the court before which an action under this section is pending shall stay all proceedings with respect to the action, pending the resolution of those criminal charges. Certification authorized by this subdivision shall comply with the requirements of Section 19542.",
     "(f) Subdivision (a) shall not apply to information conveyed to an attorney, certified public accountant, or tax preparer for the purpose of perpetrating a fraud or crime.",
     "(g) This section is operative for actions filed on or after January 1, 1998."]
  -- US:7525
  | .irsPrivilege =>
    ["With respect to tax advice, the same common law protections of confidentiality which apply to a communication between a taxpayer and an attorney shall also apply to a communication between a taxpayer and any federally authorized tax practitioner to the extent the communication would be considered a privileged communication if it were between a taxpayer and an attorney.",
     "Paragraph (1) may only be asserted in—",
     "any noncriminal tax matter before the Internal Revenue Service; and",
     "any noncriminal tax proceeding in Federal court brought by or against the United States.",
     "For purposes of this subsection—",
     "The term “federally authorized tax practitioner” means any individual who is authorized under Federal law to practice before the Internal Revenue Service if such practice is subject to Federal regulation under section 330 of title 31 , United States Code.",
     "The term “tax advice” means advice given by an individual with respect to a matter which is within the scope of the individual’s authority to practice described in subparagraph (A).",
     "The privilege under subsection (a) shall not apply to any written communication which is—",
     "between a federally authorized tax practitioner and—",
     "any person,",
     "any director, officer, employee, agent, or representative of the person, or",
     "any other person holding a capital or profits interest in the person, and",
     "in connection with the promotion of the direct or indirect participation of the person in any tax shelter (as defined in section 6662(d)(2)(C)(ii))."]
  -- CA:7099.1@RTC7099.1.20094111
  | .salesPrivilege =>
    ["(a) (1) With respect to tax advice, the protections of confidentiality that apply to a communication between a client and an attorney, as set forth in Article 3 (commencing with Section 950) of Chapter 4 of Division 8 of the Evidence Code, also shall apply to a communication between a taxpayer and any federally authorized tax practitioner to the extent the communication would be considered a privileged communication if it were between a client and an attorney. A federally authorized tax practitioner has the legal obligation and duty to maintain confidentiality with respect to such communication.",
     "(2) Paragraph (1) may only be asserted in any noncriminal tax matter before the State Board of Equalization.",
     "(3) For purposes of this section:",
     "(A) “Federally authorized tax practitioner” means any individual who is authorized under federal law to practice before the Internal Revenue Service if the practice is subject to federal regulation under Section 330 of Title 31 of the United States Code, as provided by federal law as of January 1, 2000.",
     "(B) “Tax advice” means advice given by an individual with respect to a state tax matter, which may include federal tax advice if it relates to the state tax matter. For purposes of this subparagraph, “federal tax advice” means advice given by an individual within the scope of his or her authority to practice before the federal Internal Revenue Service on noncriminal tax matters.",
     "(C) “Tax shelter” means a partnership or other entity, any investment plan or arrangement, or any other plan or arrangement if a significant purpose of that partnership, entity, plan, or arrangement is the avoidance or evasion of federal income tax.",
     "(b) The privilege under subdivision (a) shall not apply to any written communication between a federally authorized tax practitioner and a director, shareholder, officer, or employee, agent, or representative of a corporation in connection with the promotion of the direct or indirect participation of the corporation in any tax shelter, or in any proceeding to revoke or otherwise discipline any license or right to practice by any governmental agency.",
     "(c) This section shall be operative for communications made on or after the effective date of the act adding this section."]
  -- CA:21028@RTC21028.20094112
  | .incomePrivilege =>
    ["(a) (1) With respect to tax advice, the protections of confidentiality that apply to a communication between a client and an attorney, as set forth in Article 3 (commencing with Section 950) of Chapter 4 of Division 8 of the Evidence Code, also shall apply to a communication between a taxpayer and any federally authorized tax practitioner to the extent the communication would be considered a privileged communication if it were between a client and an attorney. A federally authorized tax practitioner has the legal obligation and duty to maintain confidentiality with respect to such communication.",
     "(2) Paragraph (1) may only be asserted in any noncriminal tax matter before the Franchise Tax Board.",
     "(3) For purposes of this section:",
     "(A) “Federally authorized tax practitioner” means any individual who is authorized under federal law to practice before the Internal Revenue Service if the practice is subject to federal regulation under Section 330 of Title 31 of the United States Code, as provided by federal law as of January 1, 2000.",
     "(B) “Tax advice” means advice given by an individual with respect to a state tax matter, which may include federal tax advice if it relates to the state tax matter. For purposes of this subparagraph, “federal tax advice” means advice given by an individual within the scope of his or her authority to practice before the federal Internal Revenue Service on noncriminal tax matters.",
     "(C) “Tax shelter” means a partnership or other entity, any investment plan or arrangement, or any other plan or arrangement if a significant purpose of that partnership, entity, plan, or arrangement is the avoidance or evasion of federal income tax or the avoidance or evasion of the tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(b) The privilege under subdivision (a) does not apply to any written communication between a federally authorized tax practitioner and any person, or any director, officer, employee, agent, or representative of the person, or any other person holding a capital or profits interest in the person in connection with the promotion of the direct or indirect participation of the person in any tax shelter (as defined in Section 6662(d)(2)(C)(ii) of the Internal Revenue Code as modified by substituting the phrase “income or franchise tax” for “Federal income tax”), or in any proceeding to revoke or otherwise discipline any license or right to practice by any governmental agency.",
     "(c) This section shall be operative for communications made on or after the effective date of the act adding this section."]
  -- US:7430
  | .federalCosts =>
    ["In any administrative or court proceeding which is brought by or against the United States in connection with the determination, collection, or refund of any tax, interest, or penalty under this title, the prevailing party may be awarded a judgment or a settlement for—",
     "reasonable administrative costs incurred in connection with such administrative proceeding within the Internal Revenue Service, and",
     "reasonable litigation costs incurred in connection with such court proceeding.",
     "A judgment for reasonable litigation costs shall not be awarded under subsection (a) in any court proceeding unless the court determines that the prevailing party has exhausted the administrative remedies available to such party within the Internal Revenue Service. Any failure to agree to an extension of the time for the assessment of any tax shall not be taken into account for purposes of determining whether the prevailing party meets the requirements of the preceding sentence.",
     "An award under subsection (a) shall be made only for reasonable litigation and administrative costs which are allocable to the United States and not to any other party.",
     "No award for reasonable litigation and administrative costs may be made under subsection (a) with respect to any portion of the administrative or court proceeding during which the prevailing party has unreasonably protracted such proceeding.",
     "An award may be made under subsection (a) by the Internal Revenue Service for reasonable administrative costs only if the prevailing party files an application with the Internal Revenue Service for such costs before the 91st day after the date on which the final decision of the Internal Revenue Service as to the determination of the tax, interest, or penalty is mailed to such party.",
     "For purposes of this section—",
     "The term “reasonable litigation costs” includes—",
     "reasonable court costs, and",
     "based upon prevailing market rates for the kind or quality of services furnished—",
     "the reasonable expenses of expert witnesses in connection with a court proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the United States,",
     "the reasonable cost of any study, analysis, engineering report, test, or project which is found by the court to be necessary for the preparation of the party’s case, and",
     "reasonable fees paid or incurred for the services of attorneys in connection with the court proceeding, except that such fees shall not be in excess of $125 per hour unless the court determines that a special factor, such as the limited availability of qualified attorneys for such proceeding, the difficulty of the issues presented in the case, or the local availability of tax expertise, justifies a higher rate.",
     "In the case of any calendar year beginning after 1996, the dollar amount referred to in clause (iii) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for such calendar year, by substituting “calendar year 1995” for “calendar year 2016” in subparagraph (A)(ii) thereof. If any dollar amount after being increased under the preceding sentence is not a multiple of $10, such dollar amount shall be rounded to the nearest multiple of $10.",
     "The term “reasonable administrative costs” means—",
     "any administrative fees or similar charges imposed by the Internal Revenue Service, and",
     "expenses, costs, and fees described in paragraph (1)(B), except that any determination made by the court under clause (ii) or (iii) thereof shall be made by the Internal Revenue Service in cases where the determination under paragraph (4)(C) of the awarding of reasonable administrative costs is made by the Internal Revenue Service.",
     "Such term shall only include costs incurred on or after whichever of the following is the earliest: (i) the date of the receipt by the taxpayer of the notice of the decision of the Internal Revenue Service Independent Office of Appeals; (ii) the date of the notice of deficiency; or (iii) the date on which the first letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals is sent.",
     "For purposes of paragraphs (1) and (2), fees for the services of an individual (whether or not an attorney) who is authorized to practice before the Tax Court or before the Internal Revenue Service shall be treated as fees for the services of an attorney.",
     "The court may award reasonable attorneys’ fees under subsection (a) in excess of the attorneys’ fees paid or incurred if such fees are less than the reasonable attorneys’ fees because an individual is representing the prevailing party for no fee or for a fee which (taking into account all the facts and circumstances) is no more than a nominal fee. This subparagraph shall apply only if such award is paid to such individual or such individual’s employer.",
     "The term “prevailing party” means any party in any proceeding to which subsection (a) applies (other than the United States or any creditor of the taxpayer involved)—",
     "which—",
     "has substantially prevailed with respect to the amount in controversy, or",
     "has substantially prevailed with respect to the most significant issue or set of issues presented, and",
     "which meets the requirements of the 1st sentence of section 2412(d)(1)(B) of title 28 , United States Code (as in effect on October 22, 1986 ) except to the extent differing procedures are established by rule of court and meets the requirements of section 2412(d)(2)(B) of such title 28 (as so in effect).",
     "A party shall not be treated as the prevailing party in a proceeding to which subsection (a) applies if the United States establishes that the position of the United States in the proceeding was substantially justified.",
     "For purposes of clause (i), the position of the United States shall be presumed not to be substantially justified if the Internal Revenue Service did not follow its applicable published guidance in the administrative proceeding. Such presumption may be rebutted.",
     "In determining for purposes of clause (i) whether the position of the United States was substantially justified, the court shall take into account whether the United States has lost in courts of appeal for other circuits on substantially similar issues.",
     "For purposes of clause (ii), the term “applicable published guidance” means—",
     "regulations, revenue rulings, revenue procedures, information releases, notices, and announcements, and",
     "any of the following which are issued to the taxpayer: private letter rulings, technical advice memoranda, and determination letters.",
     "Any determination under this paragraph as to whether a party is a prevailing party shall be made by agreement of the parties or—",
     "in the case where the final determination with respect to the tax, interest, or penalty is made at the administrative level, by the Internal Revenue Service, or",
     "in the case where such final determination is made by a court, the court.",
     "In applying the requirements of section 2412(d)(2)(B) of title 28 , United States Code, for purposes of subparagraph (A)(ii) of this paragraph—",
     "the net worth limitation in clause (i) of such section shall apply to—",
     "an estate but shall be determined as of the date of the decedent’s death, and",
     "a trust but shall be determined as of the last day of the taxable year involved in the proceeding, and",
     "individuals filing a joint return shall be treated as separate individuals for purposes of clause (i) of such section.",
     "A party to a court proceeding meeting the requirements of subparagraph (A)(ii) shall be treated as the prevailing party if the liability of the taxpayer pursuant to the judgment in the proceeding (determined without regard to interest) is equal to or less than the liability of the taxpayer which would have been so determined if the United States had accepted a qualified offer of the party under subsection (g).",
     "This subparagraph shall not apply to—",
     "any judgment issued pursuant to a settlement; or",
     "any proceeding in which the amount of tax liability is not in issue, including any declaratory judgment proceeding, any proceeding to enforce or quash any summons issued pursuant to this title, and any action to restrain disclosure under section 6110(f).",
     "If this subparagraph applies to any court proceeding—",
     "the determination under clause (i) shall be made by reference to the last qualified offer made with respect to the tax liability at issue in the proceeding; and",
     "reasonable administrative and litigation costs shall only include costs incurred on and after the date of such offer.",
     "This subparagraph shall not apply to a party which is a prevailing party under any other provision of this paragraph.",
     "The term “administrative proceeding” means any procedure or other action before the Internal Revenue Service.",
     "The term “court proceeding” means any civil action brought in a court of the United States (including the Tax Court and the United States Court of Federal Claims).",
     "The term “position of the United States” means—",
     "the position taken by the United States in a judicial proceeding to which subsection (a) applies, and",
     "the position taken in an administrative proceeding to which subsection (a) applies as of the earlier of—",
     "the date of the receipt by the taxpayer of the notice of the decision of the Internal Revenue Service Independent Office of Appeals, or",
     "the date of the notice of deficiency.",
     "An award for reasonable administrative costs shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
     "An award for reasonable litigation costs shall be payable in the case of the Tax Court in the same manner as such an award by a district court.",
     "For purposes of this section, in the case of—",
     "multiple actions which could have been joined or consolidated, or",
     "a case or cases involving a return or returns of the same taxpayer (including joint returns of married individuals) which could have been joined in a single court proceeding in the same court,",
     "such actions or cases shall be treated as 1 court proceeding regardless of whether such joinder or consolidation actually occurs, unless the court in which such action is brought determines, in its discretion, that it would be inappropriate to treat such actions or cases as joined or consolidated.",
     "An order granting or denying (in whole or in part) an award for reasonable litigation or administrative costs under subsection (a) in a court proceeding, may be incorporated as a part of the decision or judgment in the court proceeding and shall be subject to appeal in the same manner as the decision or judgment.",
     "A decision granting or denying (in whole or in part) an award for reasonable administrative costs under subsection (a) by the Internal Revenue Service shall be subject to the filing of a petition for review with the Tax Court under rules similar to the rules under section 7463 (without regard to the amount in dispute). If the Secretary sends by certified or registered mail a notice of such decision to the petitioner, no proceeding in the Tax Court may be initiated under this paragraph unless such petition is filed before the 91st day after the date of such mailing.",
     "An order of the Tax Court disposing of a petition under paragraph (2) shall be reviewable in the same manner as a decision of the Tax Court, but only with respect to the matters determined in such order.",
     "For purposes of subsection (c)(4)—",
     "The term “qualified offer” means a written offer which—",
     "is made by the taxpayer to the United States during the qualified offer period;",
     "specifies the offered amount of the taxpayer’s liability (determined without regard to interest);",
     "is designated at the time it is made as a qualified offer for purposes of this section; and",
     "remains open during the period beginning on the date it is made and ending on the earliest of the date the offer is rejected, the date the trial begins, or the 90th day after the date the offer is made.",
     "For purposes of this subsection, the term “qualified offer period” means the period—",
     "beginning on the date on which the first letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals is sent, and",
     "ending on the date which is 30 days before the date the case is first set for trial."]
  -- CA:7156@RTC7156.198815742
  | .salesCosts =>
    ["(a) In the case of any civil proceeding which is—",
     "(1) Brought by or against the State of California in connection with the determination, collection, or refund of any tax, interest, or penalty under this part, and",
     "(2) Brought in a court of record of this state,",
     "the prevailing party may be awarded a judgment for reasonable litigation costs incurred in that proceeding.",
     "(b) (1) A judgment for reasonable litigation costs shall not be awarded under subdivision (a) unless the court determines that the prevailing party has exhausted the administrative remedies available to that party under this part.",
     "(2) An award under subdivision (a) shall be made only for reasonable litigation costs which are allocable to the State of California and not to any other party to the action or proceeding.",
     "(3) No award for reasonable litigation costs may be made under subdivision (a) with respect to any declaratory judgment proceeding.",
     "(4) No award for reasonable litigation costs may be made under subdivision (a) with respect to any portion of the civil proceeding during which the prevailing party has unreasonably protracted that proceeding.",
     "(c) For purposes of this section—",
     "(1) The term “reasonable litigation costs” includes any of the following:",
     "(A) Reasonable court costs.",
     "(B) Based upon prevailing market rates for the kind or quality of services furnished any of the following:",
     "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
     "(ii) The reasonable cost of any study, analysis, engineering report, test, or project which is found by the court to be necessary for the preparation of the party’s case.",
     "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
     "(2) (A) The term “prevailing party” means any party to any proceeding described in subdivision (a) (other than the State of California or any creditor of the taxpayer involved) which—",
     "(i) Establishes that the position of the State of California in the civil proceeding was not substantially justified, and",
     "(ii) (I) Has substantially prevailed with respect to the amount in controversy, or",
     "(II) Has substantially prevailed with respect to the most significant issue or set of issues presented.",
     "(B) Any determination under subparagraph (A) as to whether a party is a prevailing party shall be made—",
     "(i) By the court, or",
     "(ii) By agreement of the parties.",
     "(3) The term “civil proceeding” includes a civil action.",
     "(d) For purposes of this section, in the case of—",
     "(1) Multiple actions which could have been joined or consolidated, or",
     "(2) A case or cases involving a return or returns of the same taxpayer which could have been joined in a single proceeding in the same court,",
     "these actions or cases shall be treated as one civil proceeding regardless of whether the joinder or consolidation actually occurs, unless the court in which the action is brought determines, in its discretion, that it would be inappropriate to treat these actions or cases as joined or consolidated for purposes of this section.",
     "(e) An order granting or denying an award for reasonable litigation costs under subdivision (a), in whole or in part, shall be incorporated as a part of the decision or judgment in the case and shall be subject to appeal in the same manner as the decision or judgment.",
     "(f) For purposes of this section, “position of the State of California” includes either of the following:",
     "(1) The position taken by the State of California in the civil proceeding.",
     "(2) Any administrative action or inaction by the State Board of Equalization (and all subsequent administrative action or inaction) upon which that proceeding is based."]
  -- CA:19717@RTC19717.199993133
  | .incomeCosts =>
    ["(a) The prevailing party may be awarded a judgment for reasonable litigation costs incurred, in the case of any civil proceeding brought by or against the State of California in a court of record of this state in connection with the determination, collection, or refund of any tax, interest, or penalty under this part.",
     "(b) (1) A judgment for reasonable litigation costs shall not be awarded under subdivision (a) unless the court determines that the prevailing party has exhausted all administrative remedies available to that party under this part, including the filing of an appeal as provided in Section 19324. Any failure to agree to an extension of the time for the assessment of any tax shall not be taken into account for purposes of determining whether the prevailing party meets the requirements of the preceding sentence.",
     "(2) An award under subdivision (a) shall be made only for reasonable litigation costs which are allocable to the State of California and not to any other party to the action or proceeding.",
     "(3) No award for reasonable litigation costs may be made under subdivision (a) with respect to any portion of the civil proceeding during which the prevailing party has unreasonably protracted that proceeding.",
     "(c) For purposes of this section:",
     "(1) “Reasonable litigation costs” includes any of the following:",
     "(A) Reasonable court costs.",
     "(B) Based upon prevailing market rates for the kind or quality of services furnished, any of the following:",
     "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
     "(ii) The reasonable cost of any study, analysis, engineering report, test, or project which is found by the court to be necessary for the preparation of the party’s case.",
     "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of one hundred twenty-five dollars ($125) per hour unless the court determines that a special factor, such as the limited availability of qualified attorneys for the proceeding, the difficulty of the issues presented in the case, or the local availability of tax expertise justifies a higher rate. In the case of each calendar year beginning with calendar year 2001, the Franchise Tax Board shall recompute the dollar amount referred to in the preceding sentence. That computation shall be made by increasing the amount in this clause by an amount equal to the cost-of-living adjustment determined under subdivision (h) of Section 17041. If any resulting dollar amount is not a multiple of ten dollars ($10), that dollar amount shall be rounded to the nearest multiple of ten dollars ($10).",
     "(iv) The court may award reasonable attorney fees under subdivision (a) in excess of the attorney fees paid or incurred if the fees are less than the reasonable attorneys’ fees because the attorney is representing the prevailing party for no fee or for a fee which (taking into account all the facts and circumstances) is no more than a nominal fee. This clause shall apply only if the award is paid to the attorney or the attorney’s employer.",
     "(2) (A) “Prevailing party” means any party to any proceeding described in subdivision (a) (other than the State of California or any creditor of the taxpayer involved) that meets either of the following criteria:",
     "(i) Has substantially prevailed with respect to the amount in controversy.",
     "(ii) Has substantially prevailed with respect to the most significant issue or set of issues presented.",
     "(B) (i) A party shall not be treated as the prevailing party in a proceeding to which subdivision (a) applies if the State of California establishes that its position in the proceeding was substantially justified.",
     "(ii) For purposes of clause (i), the position of the State of California shall be presumed not to be substantially justified if the Franchise Tax Board did not follow its applicable published guidance in the administrative proceeding. This presumption may be rebutted.",
     "(iii) For purposes of clause (ii), the term “applicable published guidance” means either of the following:",
     "(I) A regulation, legal ruling, notice, information release, or announcement.",
     "(II) Any chief counsel ruling or determination letter issued to the taxpayer.",
     "(iv) For purposes of clause (i), in determining whether the position of the Franchise Tax Board was substantially justified, the court shall take into account whether the Franchise Tax Board has lost in any California Court of Appeal in another district on substantially similar issues, as reflected in a decision certified for publication.",
     "(C) Any determination under this paragraph as to whether a party is a prevailing party shall be made by either of the following:",
     "(i) The court.",
     "(ii) An agreement of the parties.",
     "(3) The term “civil proceeding” includes a civil action.",
     "(d) For purposes of this section, in the case of multiple actions which could have been joined or consolidated, or a case or cases involving a return or returns of the same taxpayer (including joint returns of married individuals) which could have been joined in a single proceeding in the same court, the actions or cases shall be treated as one civil proceeding regardless of whether the joinder or consolidation actually occurs, unless the court in which the action is brought determines, in its discretion, that it would be inappropriate to treat the actions or cases as joined or consolidated for purposes of this section.",
     "(e) An order granting or denying an award for reasonable litigation costs under subdivision (a), in whole or in part, shall be incorporated as a part of the decision or judgment in the case and shall be subject to appeal in the same manner as the decision or judgment.",
     "(f) For purposes of this section, “position of the State of California” includes either of the following:",
     "(1) The position taken by the State of California in the civil proceeding.",
     "(2) Any administrative action or inaction by the Franchise Tax Board (and all subsequent administrative action or inaction) upon which that proceeding is based.",
     "(g) The amendments made by the act amending this subdivision are effective for costs incurred and services performed more than 180 days after the effective date of the act amending this subdivision."]
  -- CA:7091@RTC7091.200010526
  | .feesOnAppeal =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
     "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
     "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
     "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
     "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
     "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
     "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
     "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those which relate to the issues where the staff was unreasonable.",
     "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.",
     "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 1999."]
  -- CA:21013@RTC21013.199993134
  | .incomeAppealFees =>
    ["(a) (1) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to an appeal before the State Board of Equalization if all of the following conditions are met:",
     "(A) The taxpayer files a claim for the fee and expenses with the State Board of Equalization.",
     "(B) The State Board of Equalization, in its sole discretion, finds that the action taken by the Franchise Tax Board staff was unreasonable.",
     "(2) For purposes of this section:",
     "(A) Fees and expenses related to an appeal before the State Board of Equalization do not include fees and expenses incurred in cases where an appeal has been filed, but resolved before the Franchise Tax Board’s written statement of its position has been submitted to the State Board of Equalization.",
     "(B) Fees may be awarded in excess of the fees paid or incurred if the fees are less than the reasonable fees because an individual representing the taxpayer is entitled to be reimbursed for no fee or for a fee which, taking into account all the facts and circumstances, is no more than a nominal fee. This subparagraph shall apply only if the award is paid to the individual or the individual’s employer.",
     "(b) (1) To determine whether the Franchise Tax Board staff has been unreasonable, the State Board of Equalization shall consider whether the Franchise Tax Board has established that its position in the appeal was substantially justified.",
     "(2) For purposes of paragraph (1), the position of the Franchise Tax Board shall be presumed not to be substantially justified if its staff did not follow its applicable published guidance in the appeal. This presumption may be rebutted.",
     "(3) For purposes of paragraph (2), the term “applicable published guidance” means either of the following:",
     "(A) A regulation, legal ruling, notice, information release, or announcement.",
     "(B) Any chief counsel ruling or determination letter issued to a taxpayer.",
     "(c) The amount of reimbursed fees and expenses shall be determined by the State Board of Equalization and shall be limited to the following:",
     "(1) Fees and expenses incurred after the date of a notice of proposed deficiency assessment or jeopardy assessment, or a denial of a claim for refund.",
     "(2) If the State Board of Equalization finds that the Franchise Tax Board staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those which relate to the issues where the Franchise Tax Board staff was unreasonable.",
     "(d) Any proposed determination by the State Board of Equalization pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of that determination.",
     "(e) The amendments made by the act amending this subdivision are effective for fees and expenses incurred more than 180 days after the effective date of the act amending this subdivision."]
  -- US:7121
  | .irsClosing =>
    ["The Secretary is authorized to enter into an agreement in writing with any person relating to the liability of such person (or of the person or estate for whom he acts) in respect of any internal revenue tax for any taxable period.",
     "If such agreement is approved by the Secretary (within such time as may be stated in such agreement, or later agreed to) such agreement shall be final and conclusive, and, except upon a showing of fraud or malfeasance, or misrepresentation of a material fact—",
     "the case shall not be reopened as to the matters agreed upon or the agreement modified by any officer, employee, or agent of the United States, and",
     "in any suit, action, or proceeding, such agreement, or any determination, assessment, collection, payment, abatement, refund, or credit made in accordance therewith, shall not be annulled, modified, set aside, or disregarded."]
  -- CA:19441@RTC19441.199472638
  | .ftbClosing =>
    ["(a) The Franchise Tax Board or any person authorized in writing by the Franchise Tax Board is authorized to enter into an agreement in writing with any person (or the person or estate for whom that person acts) in respect of any tax, interest, penalty, or addition to tax levied under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part for any taxable period.",
     "(b) If the agreement is approved by the Franchise Tax Board, itself, within the time as may be stated in the agreement, or later agreed to, the agreement shall be final and conclusive, and except upon a showing of fraud or malfeasance, or misrepresentation of a material fact:",
     "(1) The case shall not be reopened as to the matters agreed upon or the agreement modified, by any officer, employee, or agent of the state, and",
     "(2) In any suit, action, or proceeding, the agreement, or any determination, assessment, collection, payment, abatement, refund, or credit made in accordance therewith, shall not be annulled, modified, set aside, or disregarded."]
  -- US:7122
  | .irsCompromise =>
    ["The Secretary may compromise any civil or criminal case arising under the internal revenue laws prior to reference to the Department of Justice for prosecution or defense; and the Attorney General or his delegate may compromise any such case after reference to the Department of Justice for prosecution or defense.",
     "Whenever a compromise is made by the Secretary in any case, there shall be placed on file in the office of the Secretary the opinion of the General Counsel for the Department of the Treasury or his delegate, with his reasons therefor, with a statement of—",
     "The amount of tax assessed,",
     "The amount of interest, additional amount, addition to the tax, or assessable penalty, imposed by law on the person against whom the tax is assessed, and",
     "The amount actually paid in accordance with the terms of the compromise.",
     "Notwithstanding the foregoing provisions of this subsection, no such opinion shall be required with respect to the compromise of any civil case in which the unpaid amount of tax assessed (including any interest, additional amount, addition to the tax, or assessable penalty) is less than $50,000. However, such compromise shall be subject to continuing quality review by the Secretary.",
     "The submission of any lump-sum offer-in-compromise shall be accompanied by the payment of 20 percent of the amount of such offer.",
     "For purposes of this section, the term “lump-sum offer-in-compromise” means any offer of payments made in 5 or fewer installments.",
     "The submission of any periodic payment offer-in-compromise shall be accompanied by the payment of the amount of the first proposed installment.",
     "Any failure to make an installment (other than the first installment) due under such offer-in-compromise during the period such offer is being evaluated by the Secretary may be treated by the Secretary as a withdrawal of such offer-in-compromise.",
     "The application of any payment made under this subsection to the assessed tax or other amounts imposed under this title with respect to such tax may be specified by the taxpayer.",
     "In the case of any assessed tax or other amounts imposed under this title with respect to such tax which is the subject of an offer-in-compromise to which this subsection applies, such tax or other amounts shall be reduced by any user fee imposed under this title with respect to such offer-in-compromise.",
     "The Secretary may issue regulations waiving any payment required under paragraph (1) in a manner consistent with the practices established in accordance with the requirements under subsection (d)(3).",
     "Paragraph (1), and any user fee otherwise required in connection with the submission of an offer-in-compromise, shall not apply to any offer-in-compromise with respect to a taxpayer who is an individual with adjusted gross income, as determined for the most recent taxable year for which such information is available, which does not exceed 250 percent of the applicable poverty level (as determined by the Secretary).",
     "The Secretary shall prescribe guidelines for officers and employees of the Internal Revenue Service to determine whether an offer-in-compromise is adequate and should be accepted to resolve a dispute.",
     "In prescribing guidelines under paragraph (1), the Secretary shall develop and publish schedules of national and local allowances designed to provide that taxpayers entering into a compromise have an adequate means to provide for basic living expenses.",
     "The guidelines shall provide that officers and employees of the Internal Revenue Service shall determine, on the basis of the facts and circumstances of each taxpayer, whether the use of the schedules published under subparagraph (A) is appropriate and shall not use the schedules to the extent such use would result in the taxpayer not having adequate means to provide for basic living expenses.",
     "The guidelines under paragraph (1) shall provide that—",
     "an officer or employee of the Internal Revenue Service shall not reject an offer-in-compromise from a low-income taxpayer solely on the basis of the amount of the offer,",
     "in the case of an offer-in-compromise which relates only to issues of liability of the taxpayer—",
     "such offer shall not be rejected solely because the Secretary is unable to locate the taxpayer’s return or return information for verification of such liability; and",
     "the taxpayer shall not be required to provide a financial statement, and",
     "any offer-in-compromise which does not meet the requirements of subparagraph (A)(i) or (B)(i), as the case may be, of subsection (c)(1) may be returned to the taxpayer as unprocessable.",
     "The Secretary shall establish procedures—",
     "for an independent administrative review of any rejection of a proposed offer-in-compromise or installment agreement made by a taxpayer under this section or section 6159 before such rejection is communicated to the taxpayer; and",
     "which allow a taxpayer to appeal any rejection of such offer or agreement to the Internal Revenue Service Independent Office of Appeals.",
     "Any offer-in-compromise submitted under this section shall be deemed to be accepted by the Secretary if such offer is not rejected by the Secretary before the date which is 24 months after the date of the submission of such offer. For purposes of the preceding sentence, any period during which any tax liability which is the subject of such offer-in-compromise is in dispute in any judicial proceeding shall not be taken into account in determining the expiration of the 24-month period.",
     "Notwithstanding any other provision of this section, if the Secretary determines that any portion of an application for an offer-in-compromise or installment agreement submitted under this section or section 6159 meets the requirement of clause (i) or (ii) of section 6702(b)(2)(A), then the Secretary may treat such portion as if it were never submitted and such portion shall not be subject to any further administrative or judicial review."]
  -- US:7123
  | .referralAppeals =>
    ["The Secretary shall prescribe procedures by which any taxpayer may request early referral of 1 or more unresolved issues from the examination or collection division to the Internal Revenue Service Independent Office of Appeals.",
     "The Secretary shall prescribe procedures under which a taxpayer or the Internal Revenue Service Independent Office of Appeals may request non-binding mediation on any issue unresolved at the conclusion of—",
     "appeals procedures; or",
     "unsuccessful attempts to enter into a closing agreement under section 7121 or a compromise under section 7122.",
     "The Secretary shall establish a pilot program under which a taxpayer and the Internal Revenue Service Independent Office of Appeals may jointly request binding arbitration on any issue unresolved at the conclusion of—",
     "appeals procedures; or",
     "unsuccessful attempts to enter into a closing agreement under section 7121 or a compromise under section 7122.",
     "The Secretary shall prescribe procedures under which an organization which claims to be described in section 501(c) may request an administrative appeal (including a conference relating to such appeal if requested by the organization) to the Internal Revenue Service Independent Office of Appeals of an adverse determination described in paragraph (2).",
     "For purposes of paragraph (1), an adverse determination is described in this paragraph if such determination is adverse to an organization with respect to—",
     "the initial qualification or continuing qualification of the organization as exempt from tax under section 501(a) or as an organization described in section 170(c)(2),",
     "the initial classification or continuing classification of the organization as a private foundation under section 509(a), or",
     "the initial classification or continuing classification of the organization as a private operating foundation under section 4942(j)(3)."]
  -- CA:19442@RTC19442.20073091
  | .ftbSettlement =>
    ["(a) It is the intent of the Legislature that the Franchise Tax Board, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
     "(b) (1) Except as provided in paragraph (3) and subject to paragraph (2), the executive officer or chief counsel, if authorized by the executive officer, of the Franchise Tax Board may recommend to the Franchise Tax Board, itself, a settlement of any civil tax matter in dispute.",
     "(2) No recommendation of settlement shall be submitted to the Franchise Tax Board, itself, unless and until that recommendation has been submitted by the executive officer or chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise in writing the executive officer or chief counsel of the Franchise Tax Board of his or her conclusions as to whether the recommendation is reasonable from an overall perspective. The executive officer or chief counsel shall, with each recommendation of settlement submitted to the Franchise Tax Board, itself, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
     "(3) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed seven thousand five hundred dollars ($7,500), may be approved by the executive officer and chief counsel, jointly. The executive officer shall notify the Franchise Tax Board, itself, of any settlement approved pursuant to this paragraph.",
     "(B) On January 1 of each calendar year beginning on or after January 1, 2004, the Franchise Tax Board shall increase the amount specified in subparagraph (A) to the amount computed under this subparagraph. That adjustment shall be made as follows:",
     "(i) The Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index, as modified for rental equivalent homeownership for all items, from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
     "(ii) The Franchise Tax Board shall then:",
     "(I) Compute the percentage change in the California Consumer Price Index from the later of June 2003 or June of the calendar year prior to the last increase in the amount specified in subparagraph (A).",
     "(II) Compute the inflation adjustment factor by adding 100 percent to the percentage change so computed, and converting the resulting percentage to the decimal equivalent.",
     "(III) Multiply the amount specified in subparagraph (A) for the immediately preceding calendar year, as adjusted under this paragraph, by the inflation adjustment factor determined in subclause (II), and round off the resulting product to the nearest one hundred dollars ($100).",
     "(c) Whenever a reduction of tax or penalties or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file in the office of the executive officer of the Franchise Tax Board a public record with respect to that settlement. The public record shall include all of the following information:",
     "(1) The name or names of the taxpayers who are parties to the settlement.",
     "(2) The total amount in dispute.",
     "(3) The amount agreed to pursuant to the settlement.",
     "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
     "(5) For any settlement approved by the Franchise Tax Board, itself, the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
     "The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or the national defense.",
     "(d) The members of the Franchise Tax Board shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
     "(e) (1) Any recommendation for settlement shall be approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of that recommendation. Any recommendation for settlement that is not either approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of that recommendation shall be deemed approved. Upon approval of a recommendation for settlement, the matter shall be referred back to the executive officer or chief counsel in accordance with the decision of the Franchise Tax Board.",
     "(2) Disapproval of a recommendation for settlement shall be made only by a majority vote of the Franchise Tax Board. Where the Franchise Tax Board disapproves a recommendation for settlement, the matter shall be remanded to Franchise Tax Board staff for further negotiation, and may be resubmitted to the Franchise Tax Board, in the same manner and subject to the same requirements as the initial submission, at the discretion of the executive officer or chief counsel.",
     "(f) (1) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
     "(2) A settlement may include matters that may otherwise be included in an agreement under Section 19441.",
     "(3) Settlements pursuant to this section do not preclude assessments or refunds under Section 19059, 19060, or 19311 (relating to application of federal adjustments).",
     "(g) (1) Any proceedings undertaken by the Franchise Tax Board itself pursuant to a settlement as described in this section shall be conducted in a closed session or sessions.",
     "(2) Except as provided in subdivision (c), any settlement entered into pursuant to this section shall constitute confidential tax information for purposes of Article 2 (commencing with Section 19542) of Chapter 7.",
     "(3) Notwithstanding any other provision of law, no evidence of an offer of settlement made during settlement negotiations is admissible in any adjudicative proceeding or civil action, including, without limitation, any appeal to the board, whether as affirmative evidence, by way of impeachment, or for any other purpose, and no evidence of conduct or statements related to the settlement negotiations is admissible to prove liability for any tax, penalty, fee, or interest, except to the extent provided for in Section 1152 of the Evidence Code.",
     "(4) A settlement approved by the Franchise Tax Board, itself, shall be final and conclusive, to the same extent as an agreement under Section 19441 approved by the Franchise Tax Board, itself.",
     "(h) This section shall apply only to civil tax matters in dispute existing on or after the effective date of the act adding this subdivision.",
     "(i) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the Franchise Tax Board in implementing and administering the settlement program authorized by this section.",
     "(j) The amendments made to this section by Section 1 of Chapter 258 of the Statutes of 2002 shall apply to any settlements approved on or after January 1, 2003.",
     "(k) The amendments made to this section by the act adding this subdivision shall apply to any settlement negotiations entered into on or after the date of enactment, without regard to a taxable year."]
  -- CA:7093.5@RTC7093.5.20235113
  | .salesSettlement =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
     "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel in writing of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
     "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
     "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
     "(c) Whenever a reduction of tax or penalties or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director a public record with respect to that settlement. The public record shall include all of the following information:",
     "(1) The name or names of the taxpayers who are parties to the settlement.",
     "(2) The total amount in dispute.",
     "(3) The amount agreed to pursuant to the settlement.",
     "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
     "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
     "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
     "(d) The director shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
     "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director, within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
     "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
     "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
     "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 7056.",
     "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
     "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:19443@RTC19443.20101453
  | .ftbCompromise =>
    ["(a) (1) The Executive Officer and Chief Counsel of the Franchise Tax Board, jointly, or their delegates, may compromise any final tax liability in which the reduction of tax is seven thousand five hundred dollars ($7,500) or less.",
     "(2) Except as provided in paragraph (3), the Franchise Tax Board, upon recommendation by its executive officer and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax in excess of seven thousand five hundred dollars ($7,500). Any recommendation for approval of an offer in compromise that is not either approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of the recommendation shall be deemed approved.",
     "(3) The Franchise Tax Board, itself, may by resolution delegate to the executive officer and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500) but less than ten thousand dollars ($10,000).",
     "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) or related interest, additions to tax, penalties, or other amounts assessed under this part.",
     "(c) For an amount to be compromised under this section, the following conditions shall exist:",
     "(1) The taxpayer shall establish that the:",
     "(A) Amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income, and",
     "(B) Taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
     "(2) The Franchise Tax Board shall have determined that acceptance of the compromise is in the best interest of the state.",
     "(d) A determination by the Franchise Tax Board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
     "(e) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the Franchise Tax Board shall notify the taxpayer in writing.",
     "(f) In the case of a joint and several liability, the acceptance of an offer in compromise from one liable spouse shall not relieve the other spouse from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
     "(g) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the Executive Officer of the Franchise Tax Board a public record with respect to that compromise. The public record shall include all of the following information:",
     "(1) The name of the taxpayer.",
     "(2) The amount of unpaid tax, and related penalties, additions to tax, interest, or other amounts involved.",
     "(3) The amount offered.",
     "(4) A summary of the reason why the compromise is in the best interest of the state.",
     "The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or the national defense. No list shall be prepared and no releases distributed by the Franchise Tax Board in connection with these statements.",
     "(h) Any compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
     "(1) The Franchise Tax Board determines that any person did any of the following acts regarding the making of the offer:",
     "(A) Concealed from the Franchise Tax Board any property belonging to the estate of any taxpayer or other person liable for the tax.",
     "(B) Received, withheld, destroyed, mutilated, or falsified any book, document, or record or made any false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
     "(2) The taxpayer fails to either:",
     "(A) Comply with any of the terms and conditions relative to the offer.",
     "(B) File subsequent required returns and pay subsequent final tax liabilities within 20 days after the Franchise Tax Board issues notice and demand to the person stating that the continued failure to file or pay the tax may result in rescission of the compromise.",
     "(i) Notwithstanding any other provision of this section, if the Franchise Tax Board determines that any portion of an application for an offer in compromise or installment agreement submitted under this section or Section 19008 meets the requirements of clause (i) or (ii) of Section 6702(b)(2)(A) of the Internal Revenue Code, as modified by Section 19179, then the Franchise Tax Board may treat that portion as if it were never submitted and that portion shall not be subject to any further administrative or judicial review.",
     "(j) This section shall become operative on the effective date of Chapter 931 of the Statutes of 1999 without regard to the taxable year at issue."]
  -- CA:7093.6@RTC7093.6.202247410
  | .expandedSales =>
    ["(a) Beginning January 1, 2003, the director of the department, or their delegates, may compromise any final tax liability.",
     "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) or related interest, additions to tax, penalties, or other amounts assessed under this part.",
     "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
     "(2) Notwithstanding paragraph (1), a qualified final tax liability may be compromised regardless of whether the business has been discontinued or transferred or whether the taxpayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final tax liability shall also apply to a qualified final tax liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final tax liability” means any of the following:",
     "(A) That part of a final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the taxpayer collected sales tax reimbursement or use tax from the purchaser or other person and which was determined against the taxpayer under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 5 (commencing with Section 6561) of Chapter 5.",
     "(B) A final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising under Article 7 (commencing with Section 6811) of Chapter 6.",
     "(C) That part of a final tax liability for use tax, including related interest, additions to tax, penalties, or other amounts assessed under this part, determined under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 5 (commencing with Section 6561) of Chapter 5, against a taxpayer who is a consumer that is not required to hold a permit under Section 6066.",
     "(3) A qualified final tax liability may not be compromised with any of the following:",
     "(A) A taxpayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the taxpayer is making the offer.",
     "(B) A business that was transferred by a taxpayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
     "(C) A business in which a taxpayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the taxpayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
     "(d) The department may, in its discretion, enter into a written agreement that permits the taxpayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that the installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
     "(e) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the taxpayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
     "(f) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required sales and use tax returns for a five-year period from the date the liability is compromised, or until the taxpayer is no longer required to file sales and use tax returns, whichever period is earlier.",
     "(g) For amounts to be compromised under this section, the following conditions shall exist:",
     "(1) The taxpayer shall establish that:",
     "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
     "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
     "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
     "(h) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
     "(i) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
     "(j) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable taxpayer shall not relieve the other taxpayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
     "(k) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
     "(1) The name of the taxpayer.",
     "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
     "(3) The amount offered.",
     "(4) A summary of the reason why the compromise is in the best interest of the state.",
     "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 7056. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
     "(l) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
     "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
     "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
     "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
     "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
     "(m) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
     "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
     "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
     "(n) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
     "(o) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:7093.6@RTC7093.6.202247411
  | .limitedSales =>
    ["(a) The director of the department, or their delegates, may compromise any final tax liability.",
     "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) or related interest, additions to tax, penalties, or other amounts assessed under this part.",
     "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
     "(d) For amounts to be compromised under this section, the following conditions shall exist:",
     "(1) The taxpayer shall establish that:",
     "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
     "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
     "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
     "(e) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
     "(f) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
     "(g) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable taxpayer shall not relieve the other taxpayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
     "(h) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
     "(1) The name of the taxpayer.",
     "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
     "(3) The amount offered.",
     "(4) A summary of the reason why the compromise is in the best interest of the state.",
     "The public record shall not include any information that relates to trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 7056. No list shall be prepared and no releases distributed by the department in connection with these statements.",
     "(i) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
     "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
     "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
     "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
     "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
     "(j) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
     "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
     "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
     "(k) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
     "(l) This section shall become operative on January 1, 2028."]
  -- CA:7101@RTC7101.201172711
  | .depositRetail =>
    ["All fees, taxes, interest, and penalties imposed and all amounts of tax required to be paid to the state under this part, and restitution orders or any other amounts otherwise authorized by law to be collected by the board, or any other amounts imposed by a court of competent jurisdiction to be paid to the board shall, except as provided in Section 6452.1, be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Retail Sales Tax Fund."]
  -- CA:7101.3@RTC7101.3.2003137
  | .fiscalFund =>
    ["Notwithstanding Section 7101, all revenues, less refunds, derived from the taxes imposed to Sections 6051.5 and 6201.5 shall be deposited in the State Treasury to the credit of the Fiscal Recovery Fund, as established pursuant to Section 99008 of the Government Code."]
  -- CA:7102@RTC7102.201892186
  | .quarterlyNet =>
    ["The money in the fund shall, upon order of the Controller, be drawn therefrom for refunds under this part, credits or refunds pursuant to Section 60202, and refunds pursuant to Section 1793.25 of the Civil Code, or be transferred in the following manner:",
     "(a) (1) All revenues, less refunds, derived under this part at the 43/4-percent rate, including the imposition of sales and use taxes with respect to the sale, storage, use, or other consumption of motor vehicle fuel that would not have been received if the sales and use tax rate had been 5 percent and if motor vehicle fuel, as defined for purposes of the Motor Vehicle Fuel License Tax Law (Part 2 (commencing with Section 7301)), had been exempt from sales and use taxes, shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and shall be transferred quarterly to the Public Transportation Account, a trust fund in the State Transportation Fund, except as modified as follows:",
     "(A) For the 2001–02 fiscal year, those transfers may not be more than eighty-one million dollars ($81,000,000) plus one-half of the amount computed pursuant to this paragraph that exceeds eighty-one million dollars ($81,000,000).",
     "(B) For the 2002–03 fiscal year, those transfers may not be more than thirty-seven million dollars ($37,000,000) plus one-half of the amount computed pursuant to this paragraph that exceeds thirty-seven million dollars ($37,000,000).",
     "(C) For the 2003–04 fiscal year, no transfers shall be made pursuant to this paragraph, except that if the amount to be otherwise transferred pursuant to this paragraph is in excess of eighty-seven million four hundred fifty thousand dollars ($87,450,000), then the amount of that excess shall be transferred.",
     "(D) For the 2004–05 fiscal year, no transfers shall be made pursuant to this paragraph, and of the amount that would otherwise have been transferred, one hundred forty million dollars ($140,000,000) shall instead be transferred to the Traffic Congestion Relief Fund as partial repayment of amounts owed by the General Fund pursuant to Item 2600-011-3007 of the Budget Act of 2002 (Chapter 379 of the Statutes of 2002).",
     "(E) For the 2005–06 fiscal year, no transfers shall be made pursuant to this paragraph.",
     "(F) For the 2006–07 fiscal year, the revenues estimated pursuant to this paragraph shall, notwithstanding any other provision of this paragraph or any other provision of law, be transferred and allocated as follows:",
     "(i) The first two hundred million dollars ($200,000,000) shall be transferred to the Transportation Deferred Investment Fund as partial repayment of the amounts owed by the General Fund to that fund pursuant to Section 7106.",
     "(ii) The next one hundred twenty-five million dollars ($125,000,000) shall be transferred to the Bay Area Toll Account for expenditure pursuant to Section 188.6 of the Streets and Highways Code.",
     "(iii) Of the remaining revenues, thirty-three million dollars ($33,000,000) shall be transferred to the Public Transportation Account to support appropriations from that account in the Budget Act of 2006.",
     "(iv) The remaining revenues shall be transferred to the Public Transportation Account for allocation as follows:",
     "(I) Twenty percent to the Department of Transportation for purposes of Section 99315 of the Public Utilities Code.",
     "(II) Forty percent to the Controller, for allocation pursuant to Section 99314 of the Public Utilities Code.",
     "(III) Forty percent to the Controller, for allocation pursuant to Section 99313 of the Public Utilities Code.",
     "(G) For the 2007–08 fiscal year, the first one hundred fifty-five million four hundred ninety-one thousand eight hundred thirty-seven dollars ($155,491,837) in revenue estimated pursuant to this paragraph each quarter shall, notwithstanding any other provision of this paragraph or any other provision of law, be transferred quarterly to the Mass Transportation Fund. If revenue in any quarter is less than that amount, the transfer in the subsequent quarter or quarters shall be increased so that the total transferred for the fiscal year is six hundred twenty-one million nine hundred sixty-seven thousand three hundred forty-eight dollars ($621,967,348).",
     "(H) For the 2008–09 fiscal year and every fiscal year thereafter, 50 percent of the revenue estimated pursuant to this paragraph each quarter shall, notwithstanding any other provision of this paragraph or any other provision of law, and except as provided in subparagraph (I), be transferred to the Mass Transportation Fund. Notwithstanding this requirement, for the 2008–09 fiscal year, the amount of three hundred eight million seven hundred thirty-five thousand dollars ($308,735,000) for each of the first three quarters, and the amount of one hundred fifteen million twenty-nine thousand dollars ($115,029,000) for the fourth quarter, shall be transferred to the Mass Transportation Fund. If revenue for any quarter is less than the specified amount, the transfer in the subsequent quarter or quarters shall be increased so that the total transfer for the fiscal year is one billion forty-one million two hundred thirty-four thousand dollars ($1,041,234,000).",
     "(I) For the 2009–10 to 2012–13 fiscal years, inclusive, all revenue estimated pursuant to this paragraph shall, notwithstanding any other provision of this paragraph or any other provision of law, be transferred quarterly to the Mass Transportation Fund.",
     "(2) All revenues, less refunds, derived under this part at the 43/4-percent rate, resulting from increasing, after December 31, 1989, the rate of tax imposed pursuant to the Motor Vehicle Fuel License Tax Law on motor vehicle fuel, as defined for purposes of that law, shall be transferred quarterly to the Public Transportation Account, a trust fund in the State Transportation Fund.",
     "(3) All revenues, less refunds, derived under this part at the 43/4-percent rate from the imposition of sales and use taxes on fuel, as defined for purposes of the Use Fuel Tax Law (Part 3 (commencing with Section 8601)) and the Diesel Fuel Tax Law (Part 31 (commencing with Section 60001)), shall be estimated by the California Department of Tax and Fee Administration with the concurrence of the Department of Finance, and shall be transferred quarterly to the Public Transportation Account, a trust fund in the State Transportation Fund.",
     "(4) (A) All revenues, less refunds, derived under this part from the taxes imposed pursuant to Sections 6051.2 and 6201.2 shall be transferred to the Sales Tax Account of the Local Revenue Fund for allocation to cities and counties as prescribed by statute.",
     "(B) Notwithstanding subparagraph (A), if the Director of Finance determines that the California Department of Tax and Fee Administration has allocated more revenue to the Local Revenue Fund for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, than required by subparagraph (A), the total amount of revenue credited to the Local Revenue Fund for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, for allocation to cities and counties as prescribed by statute shall be considered to have fulfilled the requirements of subparagraph (A), and an allocation adjustment for this period shall not be made.",
     "(5) All revenues, less refunds, derived from the taxes imposed pursuant to Section 35 of Article XIII of the California Constitution shall be transferred to the Public Safety Account in the Local Public Safety Fund created in Section 30051 of the Government Code for allocation to counties as prescribed by statute.",
     "(6) Notwithstanding paragraph (5), if the Director of Finance determines that the California Department of Tax and Fee Administration has allocated more revenue to the Public Safety Account for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, than required by paragraph (5), the total amount of revenue credited to the Public Safety Account for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, shall be considered to have fulfilled the requirements of paragraph (5), and an allocation adjustment for this period shall not be made.",
     "(b) The balance shall be transferred to the General Fund.",
     "(c) The estimates required by subdivision (a) shall be based on taxable transactions occurring during a calendar year, and the transfers required by subdivision (a) shall be made during the fiscal year that commences during that same calendar year. Transfers required by paragraphs (1), (2), and (3) of subdivision (a) shall be estimated by the California Department of Tax and Fee Administration, with the concurrence of the Department of Finance, and shall be made quarterly.",
     "(d) Notwithstanding the designation of the Public Transportation Account as a trust fund pursuant to subdivision (a), the Controller may use the Public Transportation Account for loans to the General Fund as provided in Sections 16310 and 16381 of the Government Code. The loans shall be repaid with interest from the General Fund at the Pooled Money Investment Account rate.",
     "(e) The Legislature may amend this section, by statute passed in each house of the Legislature by rollcall vote entered in the journal, two-thirds of the membership concurring, if the statute is consistent with, and furthers the purposes of this section."]
  -- CA:7102.1@RTC7102.1.2022553
  | .dieselTransfer =>
    ["(a) On and after April 1, 2023, and before April 1, 2024, the California Department of Tax and Fee Administration, with the concurrence of the Department of Finance, shall, on a quarterly basis, estimate the revenues, less refunds, that, if not for Section 6357.4, would have been derived under this part at the 43/4-percent rate, excluding the portion of the 43/4-percent rate that is deposited in the State Treasury and credited to the Local Revenue Fund 2011 pursuant to Section 6051.15 or 6201.15, from the imposition of sales and use taxes on fuel, as defined for purposes of the Diesel Fuel Tax Law (Part 31 (commencing with Section 60001)).",
     "(b) The Controller shall, on a quarterly basis, transfer the estimated amount from the Retail Sales Tax Fund to the Public Transportation Account, a trust fund in the State Transportation Fund.",
     "(c) The quarterly estimates required by subdivision (a) shall be based on taxable transactions from October 1, 2022, to September 30, 2023, inclusive."]
  -- CA:7103@RTC7103.20243414
  | .venueFund =>
    ["(a) For purposes of this section:",
     "(1) “City” means a city within the geographic boundaries of a county.",
     "(2) “Confirmed historic venue” means a historic venue that has received a confirmation by the department pursuant to subdivision (g).",
     "(3) “County” means the County of Alameda, the County of Santa Clara, and the County of Los Angeles.",
     "(4) “Fund” means the Historic Venue Restoration and Resiliency Fund created pursuant to subdivision (c).",
     "(5) “Historic venue” means a venue in the state that meets all of the following criteria:",
     "(A) The venue meets any of the following criteria:",
     "(i) The venue contains a structure built before 1940.",
     "(ii) The venue contains a structure officially designated by the United States National Park Service or the United States Department of the Interior as a National Historic Landmark.",
     "(iii) The venue is located at a site continuously used for live, ticketed events for more than 50 years.",
     "(B) The venue has total fixed seating capacity of at least 15,000 people.",
     "(C) The venue hosts live entertainment or sporting events.",
     "(D) The venue is owned by a public entity.",
     "(6) “Qualified event” means a live event at a confirmed historic venue to which tickets are offered for public sale.",
     "(b) Notwithstanding any other law, a return filed with the department to report gross receipts for sales tax purposes shall, for each confirmed historic venue, segregate the taxable sales made at a qualified event on a line or a separate form, as prescribed by the department, if the place of sale in this state is on or within the real property of a confirmed historic venue on the day of a qualified event that occurred on or before June 30, 2029.",
     "(c) (1) The Historic Venue Restoration and Resiliency Fund is hereby created in the State Treasury.",
     "(2) Notwithstanding Section 13340 of the Government Code, moneys in the fund shall be continuously appropriated without regard to fiscal year and allocated pursuant to subdivisions (e) and (f).",
     "(d) (1) The department shall, for each confirmed historic venue, report the total amount of taxable sales made at a qualified event that were segregated on the returns filed for the prior fiscal year pursuant to subdivision (b) to the Department of Finance on or before November 1 of each year.",
     "(2) (A) The total taxable sales made at a qualified event that were reported pursuant to paragraph (1) shall be subject to review, which may be a review of a sample of returns, by the department for errors.",
     "(B) The department shall note any errors identified in the review and the approximate impact of those errors on the total taxable sales made at a qualified event that were in the report to the Department of Finance required by this subdivision to allow an adjusted total taxable sales amount to be determined.",
     "(e) (1) An amount equal to 5 percent of the total amount of taxable sales, or adjusted taxable sales, for the prior fiscal year reported to the Department of Finance by the department pursuant to subdivision (d) shall be included in the next annual Governor’s Budget for deposit into the fund for the Controller to allocate to cities and counties pursuant to subdivision (f).",
     "(2) (A) No later than 15 days after enactment of the annual Budget Act, the Department of Finance shall, for each confirmed historic venue located within the geographic boundaries of a city or county, report to the Controller the amounts to be allocated from the fund to each city and county.",
     "(B) The amounts to be allocated pursuant to subparagraph (A) to each city and county shall be in proportion to the taxable sales subject to subdivision (b) derived from qualified events at each confirmed historic venue identified by that city or county.",
     "(3) No later than 30 days after the enactment of the annual Budget Act, the amount appropriated by the Legislature to the Controller pursuant to this subdivision shall be transferred by the Controller to the fund.",
     "(f) (1) Beginning January 1, 2025, the Controller shall annually allocate, as promptly as feasible, the moneys in the fund to each city or county pursuant to the report required by paragraph (2) of subdivision (e).",
     "(2) (A) A city or county shall distribute funds received pursuant to this subdivision only for any of the following purposes and pursuant to subparagraph (B):",
     "(i) Capital infrastructure improvements and preservation of a confirmed historic venue.",
     "(ii) Preventive maintenance of a confirmed historic venue related to patrons safety.",
     "(iii) Technological improvements at a confirmed historic venue.",
     "(iv) Security enhancements at a confirmed historic venue.",
     "(v) Bringing a confirmed historic venue into compliance with the federal Americans with Disabilities Act of 1990 (42 U.S.C. Sec. 12101 et seq.).",
     "(vi) Energy efficiency improvements at a confirmed historic venue.",
     "(vii) Upgrades related to implementation of federal and state policies at a confirmed historic venue.",
     "(B) A city or county shall distribute funds to each confirmed historic venue within the geographic boundaries of that city or county in accordance with the amounts allocated by the Controller for that purpose pursuant to paragraph (1).",
     "(g) (1) (A) A city or county shall identify a historic venue within its jurisdiction to the department, in a form and manner prescribed by the department, for a confirmation as a historic venue.",
     "(B) (i) Subject to clause (ii), if the venue identified pursuant to subparagraph (A) is a historic venue, the department shall issue a confirmation to the city or county as promptly as feasible.",
     "(ii) The department shall not issue a confirmation pursuant to clause (i) if a city or county is currently receiving revenue transmitted pursuant to subdivision (f) with respect to the historic venue.",
     "(2) A city or county, or its designee, that receives a confirmation from the department pursuant to paragraph (1) shall, at least 10 days before a qualified event scheduled to take place at a confirmed historic venue within the geographic boundaries of that city or county, notify any retailers subject to subdivision (b) that the city or county, or its designee, knows, or has reason to know, will be making sales during that qualified event of their reporting obligation pursuant to subdivision (b).",
     "(h) On or before November 1 of each year, the department shall deliver a report to the Assembly Committee on Revenue and Taxation and the Senate Committee on Governance and Finance concerning both of the following:",
     "(1) The identity of any confirmed historic venue and the city or county that identified that venue pursuant to subdivision (g).",
     "(2) (A) The amount of revenue allocated in the preceding fiscal year pursuant to this section to a city or county with respect to each confirmed historic venue.",
     "(B) On or before September 1 of each year, the Controller shall provide to the department the information required to be included in the report pursuant to subparagraph (A).",
     "(i) This section shall remain operative only until November 1, 2030, and as of that date is repealed."]
  -- CA:7104@RTC7104.2011296274
  | .trafficRelief =>
    ["(a) The Transportation Investment Fund (hereafter the fund) is hereby created in the State Treasury. Notwithstanding Section 13340 of the Government Code, the moneys in the fund are continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
     "(b) All of the following shall occur on a quarterly basis:",
     "(1) The State Board of Equalization, in consultation with the Department of Finance, shall estimate the amount that is transferred to the General Fund under subdivision (b) of Section 7102 that is attributable to revenue collected for the sale, storage, use, or other consumption in this state of motor vehicle fuel, as defined in Section 7326.",
     "(2) The State Board of Equalization shall inform the Controller, in writing, of the amount estimated under paragraph (1).",
     "(3) Commencing with the 2003–04 fiscal year, the Controller shall transfer the amount estimated under paragraph (1) from the General Fund to the fund.",
     "(c) For each quarter during the period commencing on July 1, 2003, and ending on June 30, 2008, the Controller shall make all of the following transfers and apportionments from the funds identified for transfer under paragraph (2) of subdivision (b) in the following order:",
     "(1) To the Traffic Congestion Relief Fund created in the State Treasury by Section 14556.5 of the Government Code, the sum of one hundred sixty-nine million five hundred thousand dollars ($169,500,000), except that the transfer for the final quarter shall be ninety-three million four hundred thousand dollars ($93,400,000), for a total transfer of three billion three hundred thirteen million nine hundred thousand dollars ($3,313,900,000).",
     "(2) To the Public Transportation Account, a trust fund in the State Transportation Fund, 20 percent of the amount remaining after the transfer required under paragraph (1). Funds transferred under this paragraph shall be made available as follows:",
     "(A) To the Department of Transportation, 50 percent for purposes of subdivision (a) or (b) of Section 99315 of the Public Utilities Code, subject to appropriation by the Legislature.",
     "(B) To the Controller, 25 percent for allocation pursuant to Section 99314 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99314 of the Public Utilities Code. For the 2007–08 fiscal year, these funds are continuously appropriated to the Controller for purposes of this subparagraph.",
     "(C) To the Controller, 25 percent for allocation pursuant to Section 99313 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99313 of the Public Utilities Code. For the 2007–08 fiscal year, these funds are continuously appropriated to the Controller for purposes of this subparagraph.",
     "(3) To the Department of Transportation for expenditure for programming for transportation capital improvement projects subject to all of the provisions governing the State Transportation Improvement Program, 40 percent of the amount remaining after the transfer required under paragraph (1), except that in the 2006–07 and 2007–08 fiscal years, the transfer shall be 80 percent of the amount remaining after the transfer required under paragraph (1).",
     "(4) To the Controller for apportionment to the counties, including a city and county, 20 percent of the amount remaining after the transfer required under paragraph (1), except that in the 2006–07 and 2007–08 fiscal years, no transfer may be made under this paragraph. Funds transferred under this paragraph shall be allocated in accordance with the following formulas:",
     "(A) Seventy-five percent of the funds payable under this paragraph shall be apportioned among the counties in the proportion that the number of fee-paid and exempt vehicles that are registered in the county bears to the number of fee-paid and exempt vehicles registered in the state.",
     "(B) Twenty-five percent of the funds payable under this paragraph shall be apportioned among the counties in the proportion that the number of miles of maintained county roads in each county bears to the total number of miles of maintained county roads in the state. For the purposes of apportioning funds under this subparagraph, any roads within the boundaries of a city and county that are not state highways shall be deemed to be county roads.",
     "(5) To the Controller for apportionment to cities, including a city and county, 20 percent of the amount remaining after the transfer required under paragraph (1), except that in the 2006–07 and 2007–08 fiscal years, no transfer may be made under this paragraph. Funds transferred under this paragraph shall be apportioned among the cities in the proportion that the total population of the city bears to the total population of all the cities in the state.",
     "(d) Funds received under paragraph (4) or (5) of subdivision (c) shall be deposited as follows in order to avoid the commingling of those funds with other local funds:",
     "(1) In the case of a city, into the city account that is designated for the receipt of state funds allocated for transportation purposes.",
     "(2) In the case of a county, into the county road fund.",
     "(3) In the case of a city and county, into a local account that is designated for the receipt of state funds allocated for transportation purposes.",
     "(e) Funds allocated to a city, county, or city and county under paragraph (4) or (5) of subdivision (c) shall be used only for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair. For purposes of this section, the following terms have the following meanings:",
     "(1) “Maintenance” means either or both of the following:",
     "(A) Patching.",
     "(B) Overlay and sealing.",
     "(2) “Reconstruction” includes any overlay, sealing, or widening of the roadway, if the widening is necessary to bring the roadway width to the desirable minimum width consistent with the geometric design criteria of the department for 3R (reconstruction, resurfacing, and rehabilitation) projects that are not on a freeway, but does not include widening for the purpose of increasing the traffic capacity of a street or highway.",
     "(3) “Storm damage repair” is repair or reconstruction of local streets and highways and related drainage improvements that have been damaged due to winter storms and flooding, and construction of drainage improvements to mitigate future roadway flooding and damage problems, in those jurisdictions that have been declared disaster areas by the President of the United States, where the costs of those repairs are ineligible for emergency funding with Federal Emergency Relief (ER) funds or Federal Emergency Management Administration (FEMA) funds.",
     "(f) (1) Cities and counties shall maintain their existing commitment of local funds for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair in order to remain eligible for the allocation of funds pursuant to paragraph (4) or (5) of subdivision (c).",
     "(2) In order to receive any allocation pursuant to paragraph (4) or (5) of subdivision (c), the city or county shall annually expend from its general fund for street, road, and highway purposes an amount not less than the annual average of its expenditures from its general fund during the 1996–97, 1997–98, and 1998–99 fiscal years, as reported to the Controller pursuant to Section 2151 of the Streets and Highways Code. For purposes of this paragraph, in calculating a city’s or county’s annual general fund expenditures and its average general fund expenditures for the 1996–97, 1997–98, and 1998–99 fiscal years, any unrestricted funds that the city or county may expend at its discretion, including vehicle in-lieu tax revenues and revenues from fines and forfeitures, expended for street and highway purposes shall be considered expenditures from the general fund. One-time allocations that have been expended for street and highway purposes, but which may not be available on an ongoing basis, including revenue provided under the Teeter Plan Bond Law of 1994 (Chapter 6.6 (commencing with Section 54773) of Part 1 of Division 2 of Title 5 of the Government Code), may not be considered when calculating a city’s or county’s annual general fund expenditures.",
     "(3) For any city incorporated after July 1, 1996, the Controller shall calculate an annual average of expenditure for the period between July 1, 1996, and December 31, 2000, inclusive, that the city was incorporated.",
     "(4) For purposes of paragraph (2), the Controller may request fiscal data from cities and counties in addition to data provided pursuant to Section 2151, for the 1996–97, 1997–98, and 1998–99 fiscal years. Each city and county shall furnish the data to the Controller not later than 120 days after receiving the request. The Controller may withhold payment to cities and counties that do not comply with the request for information or that provide incomplete data.",
     "(5) The Controller may perform audits to ensure compliance with paragraph (2) when deemed necessary. Any city or county that has not complied with paragraph (2) shall reimburse the state for the funds it received during that fiscal year. Any funds withheld or returned as a result of a failure to comply with paragraph (2) shall be reallocated to the other counties and cities whose expenditures are in compliance.",
     "(6) If a city or county fails to comply with the requirements of paragraph (2) in a particular fiscal year, the city or county may expend during that fiscal year and the following fiscal year a total amount that is not less than the total amount required to be expended for those fiscal years for purposes of complying with paragraph (2).",
     "(7) The allocation made under paragraph (4) or (5) of subdivision (c) shall be expended not later than the end of the fiscal year following the fiscal year in which the allocation was made, and any funds not expended within that period shall be returned to the Controller and shall be reallocated to the other cities and counties pursuant to the allocation formulas set forth in paragraph (4) or (5) of subdivision (c).",
     "(g) The Los Angeles County Metropolitan Transportation Authority shall give first priority for using its share of the funds made available under subparagraphs (B) and (C) of paragraph (2) of subdivision (c) to providing the levels of bus service mandated under the consent decree entered into by the authority on October 29, 1996, in the case of Labor/Community Strategy Center, et al. v. Los Angeles County Metropolitan Transportation Authority.",
     "(h) (1) For the purpose of allocating funds under paragraph (4) or (5) of subdivision (c) to counties, cities, and a city and county, the Controller shall use the most recent population estimates prepared by the Demographic Research Unit of the Department of Finance. For a city that incorporated after January 1, 1998, that does not appear on the most recent population estimates prepared by the Demographic Research Unit, the Controller shall use the population determined for that city under Section 11005.3 of the Revenue and Taxation Code.",
     "(2) The amendments made to Section 11005.3 by the act adding this paragraph shall not apply to a population determination under paragraph (1).",
     "(i) This section shall become inoperative on the date that all encumbrances incurred for the projects funded under paragraph (3) of subdivision (c) have been liquidated or on June 30, 2008, whichever date is later, and as of the January 1 immediately following that date is repealed."]
  -- CA:7104.1@RTC7104.1.20037161
  | .noCityFunds =>
    ["Notwithstanding any other provision of law, the requirements imposed on cities and counties by subdivision (f) of Section 7104 shall not apply for any fiscal year in which the transfer of revenues from the General Fund to the Transportation Investment Fund is suspended pursuant to Article XIXB of the California Constitution and funds consequently are not made available for allocation to cities or counties pursuant to paragraphs (4) and (5) of subdivision (c) of Section 7104."]
  -- CA:7104.2@RTC7104.2.201215
  | .investLater =>
    ["(a) The Transportation Investment Fund (hereafter the fund) in the State Treasury is hereby continued in existence. All revenues transferred to the fund pursuant to Article XIXB of the California Constitution beginning with the 2008–09 fiscal year shall be available for expenditure as provided in this section. Notwithstanding Section 13340 of the Government Code or any other provision of law, moneys in the fund are continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
     "(b) All of the following shall occur on a quarterly basis:",
     "(1) The State Board of Equalization, in consultation with the Department of Finance, shall estimate the amount that is transferred to the General Fund under subdivision (b) of Section 7102 that is attributable to revenue collected for the sale, storage, use, or other consumption in this state of motor vehicle fuel, as defined in Section 7326.",
     "(2) The State Board of Equalization shall inform the Controller, in writing, of the amount estimated under paragraph (1).",
     "(3) Commencing with the 2008–09 fiscal year, the Controller shall transfer the amount estimated under paragraph (1) from the General Fund to the fund.",
     "(c) For each quarter, commencing with the 2008–09 fiscal year, the Controller shall make all of the following transfers and apportionments from the fund:",
     "(1) To the Public Transportation Account, a trust fund in the State Transportation Fund, 20 percent of the revenues deposited in the fund. Funds transferred under this paragraph shall be made available as follows:",
     "(A) Twenty-five percent for purposes of Section 99315 of the Public Utilities Code, subject to appropriation by the Legislature.",
     "(B) Thirty-seven and one-half percent to the Controller, for allocation pursuant to Section 99314 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99314 of the Public Utilities Code. These funds are continuously appropriated to the Controller for purposes of this subparagraph.",
     "(C) Thirty-seven and one-half percent to the Controller, for allocation pursuant to Section 99313 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99313 of the Public Utilities Code. These funds are continuously appropriated to the Controller for purposes of this subparagraph.",
     "(D) Notwithstanding subparagraphs (A), (B), and (C), for the 2009–10 to 2012–13 fiscal years, inclusive, all funds transferred under this paragraph shall be made available only for purposes of Section 99315 of the Public Utilities Code, subject to appropriation by the Legislature.",
     "(2) To the Department of Transportation for expenditure for transportation capital improvement projects subject to all of the rules governing the State Transportation Improvement Program, 40 percent of the revenues deposited in the fund.",
     "(3) To the Controller for apportionment pursuant to subparagraphs (A) and (B), 40 percent of the revenues deposited in the fund.",
     "(A) Of the amount available under this paragraph, 50 percent shall be apportioned by the Controller to the counties, including a city and county, in accordance with the following formulas:",
     "(i) Seventy-five percent of the funds payable under this subparagraph shall be apportioned among the counties in the proportion that the number of fee-paid and exempt vehicles that are registered in the county bears to the number of fee-paid and exempt vehicles registered in the state.",
     "(ii) Twenty-five percent of the funds payable under this subparagraph shall be apportioned among the counties in the proportion that the number of miles of maintained county roads in each county bears to the total number of miles of maintained county roads in the state. For the purposes of apportioning funds under this subparagraph, any roads within the boundaries of a city and county that are not state highways shall be deemed to be county roads.",
     "(B) Of the amount available under this paragraph, 50 percent shall be apportioned by the Controller to cities, including a city and county, in the proportion that the total population of the city bears to the total population of all the cities in the state.",
     "(d) Funds received under subparagraph (A) or (B) of paragraph (3) of subdivision (c) shall be deposited as follows in order to avoid the commingling of those funds with other local funds:",
     "(1) In the case of a city, into the city account that is designated for the receipt of state funds allocated for transportation purposes.",
     "(2) In the case of a county, into the county road fund.",
     "(3) In the case of a city and county, into a local account that is designated for the receipt of state funds allocated for transportation purposes.",
     "(e) Funds allocated to a city, county, or city and county under subparagraph (A) or (B) of paragraph (3) of subdivision (c) shall be used only for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair. For purposes of this section, the following terms have the following meanings:",
     "(1) “Maintenance” means either or both of the following:",
     "(A) Patching.",
     "(B) Overlay and sealing.",
     "(2) “Reconstruction” includes any overlay, sealing, or widening of the roadway, if the widening is necessary to bring the roadway width to the desirable minimum width consistent with the geometric design criteria of the department for 3R (reconstruction, resurfacing, and rehabilitation) projects that are not on a freeway, but does not include widening for the purpose of increasing the traffic capacity of a street or highway.",
     "(3) “Storm damage repair” is repair or reconstruction of local streets and highways and related drainage improvements that have been damaged due to winter storms and flooding, and construction of drainage improvements to mitigate future roadway flooding and damage problems, in those jurisdictions that have been declared disaster areas by the President of the United States, where the costs of those repairs are ineligible for emergency funding with Federal Emergency Relief (ER) funds or Federal Emergency Management Administration (FEMA) funds.",
     "(f) (1) Cities and counties shall maintain their existing commitment of local funds for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair in order to remain eligible for the allocation of funds pursuant to subparagraph (A) or (B) of paragraph (3) of subdivision (c).",
     "(2) In order to receive any allocation pursuant to subparagraph (A) or (B) of paragraph (3) of subdivision (c), the city or county shall annually expend from its general fund for street, road, and highway purposes an amount not less than the annual average of its expenditures from its general fund during the 1996–97, 1997–98, and 1998–99 fiscal years, as reported to the Controller pursuant to Section 2151 of the Streets and Highways Code. For purposes of this paragraph, in calculating a city’s or county’s annual general fund expenditures and its average general fund expenditures for the 1996–97, 1997–98, and 1998–99 fiscal years, any unrestricted funds that the city or county may expend at its discretion, including vehicle in-lieu tax revenues and revenues from fines and forfeitures, expended for street and highway purposes shall be considered expenditures from the general fund. One-time allocations that have been expended for street and highway purposes, but which may not be available on an ongoing basis, including revenue provided under the Teeter Plan Bond Law of 1994 (Chapter 6.6 (commencing with Section 54773) of Part 1 of Division 2 of Title 5 of the Government Code), may not be considered when calculating a city’s or county’s annual general fund expenditures.",
     "(3) For any city incorporated after July 1, 1996, the Controller shall calculate an annual average of expenditure for the period between July 1, 1996, and December 31, 2000, inclusive, that the city was incorporated.",
     "(4) For purposes of paragraph (2), the Controller may request fiscal data from cities and counties in addition to data provided pursuant to Section 2151, for the 1996–97, 1997–98, and 1998–99 fiscal years. Each city and county shall furnish the data to the Controller not later than 120 days after receiving the request. The Controller may withhold payment to cities and counties that do not comply with the request for information or that provide incomplete data.",
     "(5) The Controller may perform audits to ensure compliance with paragraph (2) when deemed necessary. Any city or county that has not complied with paragraph (2) shall reimburse the state for the funds it received during that fiscal year. Any funds withheld or returned as a result of a failure to comply with paragraph (2) shall be reallocated to the other counties and cities whose expenditures are in compliance.",
     "(6) If a city or county fails to comply with the requirements of paragraph (2) in a particular fiscal year, the city or county may expend during that fiscal year and the following fiscal year a total amount that is not less than the total amount required to be expended for those fiscal years for purposes of complying with paragraph (2).",
     "(7) The allocation made under subparagraph (A) or (B) of paragraph (3) of subdivision (c) shall be expended not later than the end of the fiscal year following the fiscal year in which the allocation was made, and any funds not expended within that period shall be returned to the Controller and shall be reallocated to the other cities and counties pursuant to the allocation formulas set forth in subparagraph (A) or (B) of paragraph (3) of subdivision (c).",
     "(g) For the purpose of allocating funds under subparagraph (A) or (B) of paragraph (3) of subdivision (c) to counties, cities, and a city and county, the Controller shall use the most recent population estimates prepared by the Demographic Research Unit of the Department of Finance. For a city that incorporated after January 1, 2008, that does not appear on the most recent population estimates prepared by the Demographic Research Unit, the Controller shall use the population determined for that city under Section 11005.3.",
     "(h) (1) Notwithstanding any other law, the quarterly apportionments scheduled to be made in October 2009 and January 2010 pursuant to paragraph (3) of subdivision (c) shall be suspended and deferred until May 31, 2010.",
     "(2) For the purpose of meeting the cash obligations associated with ongoing budgeted costs, a city or county may make use of any cash balance in its city or county road fund, including that resulting from the receipt of funds pursuant to the Highway Safety, Traffic Reduction, Air Quality, and Port Security Bond Act of 2006 (Chapter 12.49 (commencing with Section 8879.20) of Division 1 of Title 2 of the Government Code (hereafter bond act)) for local street and road maintenance, during the period of this suspension, without the use of this cash being reflected as an expenditure of bond act funds, provided the cash is replaced once this suspension is repaid. Nothing in this paragraph shall change the fact that expenditures must be accrued and reflected from the appropriate funding sources for which the moneys were received and meet all requirements of those funding sources.",
     "(i) Notwithstanding any other provision of law, the Controller may use the funds in the Transportation Investment Fund for cashflow loans to the General Fund as provided in Sections 16310 and 16381 of the Government Code. Any such loan shall be exempt from paragraph (2) of subdivision (b) of Section 16310 of the Government Code. Interest shall be paid on all moneys loaned to the General Fund and shall be computed at a rate determined by the Pooled Money Investment Board to be the current earning rate of the fund from which the money is loaned. This subdivision does not authorize any transfer that would interfere with the carrying out of the object for which these funds were created."]
  -- CA:7104.3@RTC7104.3.2013359
  | .financeOrder =>
    ["(a) Notwithstanding any other provision of law, upon order of the Department of Finance, all or some of the state agencies collecting revenue for, or spending from, the Transportation Investment Fund shall adjust budgeting, accounting, and reporting systems and documents so that unliquidated encumbrances, payables, and other accruals are not reflected in the fund balance in the Governor’s Budget fund condition display or the fund balance in the financial statements submitted to the Controller for the budgetary-legal basis annual report.",
     "(b) For the purposes of the Governor’s Budget, the balance of cash advanced from the Transportation Investment Fund to the Transportation Revolving Account, as jointly determined by the Department of Finance and the state agencies referenced in subdivision (a), shall be deemed as resources and cash available to the Transportation Investment Fund for budgeting purposes.",
     "(c) This method shall be effective with the 2013–14 Governor’s Budget development process and may be applied to the 2011–12 data."]
  -- CA:7104.4@RTC7104.4.2015125
  | .highwayAll =>
    ["(a) The State Highway Account in the State Transportation Fund is the successor account to the Transportation Investment Fund.",
     "(b) All assets and liabilities of the Transportation Investment Fund shall become assets and liabilities of the State Highway Account on or before June 30, 2016."]
  -- CA:7105@RTC7105.20133510
  | .deferredEarlier =>
    ["(a) The Transportation Deferred Investment Fund is hereby created in the State Treasury. The Transportation Deferred Investment Fund is to be considered part of the Transportation Investment Fund, except as specifically required for accounting purposes, in order to facilitate the repayment and allocation of revenues consistent with paragraph (1) of subdivision (f) of Section 1 of Article XIXB of the California Constitution as provided in this section and Section 7106.",
     "(b) Pursuant to Section 14557 of the Government Code, the transfer of revenues from the General Fund to the Transportation Investment Fund that would have otherwise been required under subdivision (a) of Section 1 of Article XIXB of the California Constitution was partially suspended for the 2003–04 fiscal year. The amount of the transfer for the 2003–04 fiscal year was two hundred eighty-nine million dollars ($289,000,000). According to the State Board of Equalization calculations, with the concurrence of the Department of Finance, the amount of the transfer suspended for the 2003–04 fiscal year was eight hundred sixty-seven million five hundred sixty-eight thousand dollars ($867,568,000). On or before June 30 of each fiscal year until June 30, 2016, the Controller shall transfer an amount from the General Fund to the Transportation Deferred Investment Fund that is equal to the minimum repayment required by Article XIXB of the California Constitution. The repayment shall also include interest calculated at the Pooled Money Investment Account rate relative to the amounts that would otherwise have been available for the transportation programs described in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104. The amount to be repaid by June 30, 2016, from the General Fund to the Transportation Deferred Investment Fund shall be reduced by the amount of any payment made to the Transportation Deferred Investment Fund from any funding source, excluding subdivision (d). The moneys deposited in the Transportation Deferred Investment Fund pursuant to this subdivision are continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
     "(c) The Controller, from the moneys deposited in the Transportation Deferred Investment Fund pursuant to subdivision (b) and Article XIXB of the California Constitution, shall make transfers and apportionments of those funds in the same manner and amounts that would have been made in the 2003–04 fiscal year from the Transportation Investment Fund pursuant to Section 7104, as that section read on January 1, 2003, if the transfer of funds from the General Fund to the Transportation Investment Fund had not been partially suspended for the 2003–04 fiscal year pursuant to Section 14557 of the Government Code, except that in the 2007–08 fiscal year any remaining principle or interest owed to the Public Transportation Account shall be repaid first before any other transfers are made. However, in making those transfers and apportionments, the Controller shall take into account and deduct therefrom any transfers and apportionments that were made from the Transportation Investment Fund in the 2003–04 fiscal year from funds made available pursuant to subdivision (b) of Section 14557 of the Government Code. It is the intent of the Legislature that, upon completion of the transfer of funds pursuant to subdivision (b) from the General Fund to the Transportation Deferred Investment Fund, each of the transportation programs that was to have been funded during the 2003–04 fiscal year from the Transportation Investment Fund pursuant to Section 7104 of this code shall have received the amount of funding that the program would have received in the absence of the suspension of the transfer pursuant to Section 14557 of the Government Code.",
     "(d) The interest that is to be deposited in the Transportation Deferred Investment Fund pursuant to subdivision (b) shall be allocated proportionately to each program element in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104, based on the amount that each program did not receive in the 2003–04 fiscal year due to suspension of the transfer pursuant to Section 14557 of the Government Code.",
     "(e) Four hundred ninety-five million dollars ($495,000,000) is hereby appropriated from the General Fund to the Transportation Deferred Investment Fund for the purpose of paying a portion of the amount required to be paid pursuant to subdivision (b). The Controller shall make the payment immediately upon enactment of the statute amending this section in the 2005–06 Regular Session. Notwithstanding subdivision (c), these funds, shall be distributed as follows:",
     "(1) The first one hundred ninety-two million dollars ($192,000,000) and any interest due pursuant to this section shall remain in the Transportation Deferred Investment Fund to be used for projects in the State Transportation Improvement Program pursuant to paragraph (3) of subdivision (c) of Section 7104.",
     "(2) The next one hundred ninety-two million dollars ($192,000,000) and any interest due pursuant to this section shall be distributed to cities and counties, as follows:",
     "(A) Ninety-six million dollars ($96,000,000) and any interest due pursuant to this section shall be transferred to cities for the purposes specified in Section 7104 pursuant to the formula in paragraph (5) of subdivision (c) of that section.",
     "(B) Ninety-six million dollars ($96,000,000) and any interest due pursuant to this section shall be transferred to counties for the purposes specified in Section 7104 pursuant to the formula in paragraph (4) of subdivision (c) of that section.",
     "(3) Ninety-six million dollars ($96,000,000) and any interest due pursuant to this section shall be transferred to the Public Transportation Account for allocation pursuant to Section 99312 of the Public Utilities Code.",
     "(4) Any funds remaining following the distributions required by paragraphs (1), (2), and (3) shall be transferred to the Traffic Congestion Relief Fund, and shall be deemed to be funds received by that fund in the 2003–04 fiscal year.",
     "(f) The Legislature finds and declares that continued investment in transportation is essential for the California economy. That investment reduces traffic congestion, assists in economic development, improves the condition of local streets and roads, and provides high-quality public transportation.",
     "(g) (1) Notwithstanding any other provision of law, upon order of the Department of Finance, all or some of the state agencies collecting revenues for, or spending from, the Transportation Deferred Investment Fund shall adjust budgeting, accounting, and reporting systems and documents so that unliquidated encumbrances, payables, and other accruals are not reflected in the fund balance in the Governor’s Budget fund condition display or the fund balance in the financial statements submitted to the Controller for the budgetary-legal basis annual report.",
     "(2) For the purposes of the Governor’s Budget, the balance of cash advanced from the Transportation Deferred Investment Fund to the Transportation Revolving Account, as jointly determined by the Department of Finance and the state agencies referenced in paragraph (1), shall be deemed as resources and cash available to the Transportation Deferred Investment Fund for budgeting purposes.",
     "(3) This method shall be effective with the 2013–14 Governor’s Budget development process and may be applied to the 2011–12 data."]
  -- CA:7105.1@RTC7105.1.20193210
  | .deferredHighway =>
    ["(a) The State Highway Account in the State Transportation Fund is the successor account to the Transportation Deferred Investment Fund.",
     "(b) All assets and liabilities of the Transportation Deferred Investment Fund shall become assets and liabilities of the State Highway Account on or before January 1, 2020."]
  -- CA:7106@RTC7106.20071737
  | .deferredLater =>
    ["(a) Pursuant to Section 14558 of the Government Code, the transfer of revenues from the General Fund to the Transportation Investment Fund that would have otherwise been required under subdivision (a) of Section 1 of Article XIXB of the California Constitution was suspended for the 2004–05 fiscal year. According to the State Board of Equalization calculations, with the concurrence of the Department of Finance, the amount of the transfer suspended for the 2004–05 fiscal year was one billion two hundred fifty-seven million nine hundred forty-six thousand dollars ($1,257,946,000). On or before June 30 of each fiscal year until June 30, 2016, the Controller shall transfer an amount from the General Fund to the Transportation Deferred Investment Fund that is equal to the minimum repayment required by Article XIXB of the California Constitution. The repayment shall also include interest calculated at the Pooled Money Investment Account rate relative to the amounts that would otherwise have been available for the transportation programs described in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104. The amount to be repaid by June 30, 2016, from the General Fund to the Transportation Deferred Investment Fund shall be reduced by the amount of any payment made to the Transportation Deferred Investment Fund from any funding source.",
     "(b) The money deposited in the Transportation Deferred Investment Fund pursuant to this section is continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
     "(c) The Controller, from the money deposited in the Transportation Deferred Investment Fund pursuant to subdivision (a) and Article XIXB of the California Constitution, shall make transfers and apportionments of those funds in the same manner and amounts that would have been made in the 2004–05 fiscal year from the Transportation Investment Fund pursuant to Section 7104, as that section read on January 1, 2003, if the transfer of funds from the General Fund to the Transportation Investment Fund had not been suspended for the 2004–05 fiscal year pursuant to Section 14558 of the Government Code. It is the intent of the Legislature that upon completion of the transfer of funds pursuant to subdivision (a) from the General Fund to the Transportation Deferred Investment Fund that each of the transportation programs that was to have been funded during the 2004–05 fiscal year from the Transportation Investment Fund pursuant to Section 7104 shall have received the amount of funding that the program would have received in the absence of the suspension of the transfer pursuant to Section 14558 of the Government Code.",
     "(d) The interest that is to be deposited in the Transportation Deferred Investment Fund pursuant to subdivision (a) shall be allocated proportionately to each program element in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104, based on the amount that each program did not receive in the 2004–05 fiscal year due to suspension of the transfer pursuant to Section 14558 of the Government Code.",
     "(e) Seven hundred twenty million dollars ($720,000,000) is hereby appropriated from the General Fund to the Transportation Deferred Investment Fund for the purpose of paying a portion of the amount required to be paid pursuant to subdivision (a). The Controller shall make the payment immediately upon enactment of the statute amending this section in the 2005–06 Regular Session. In addition, two hundred million dollars ($200,000,000) transferred to the Transportation Deferred Investment Fund pursuant to subparagraph (F) of paragraph (1) of subdivision (a) of Section 7102 shall also be available for that purpose. Notwithstanding subdivision (c), these funds, totaling nine hundred twenty million dollars ($920,000,000), shall be distributed as follows:",
     "(1) The first two hundred thirty-two million dollars ($232,000,000) and any interest due pursuant to this section shall remain in the Transportation Deferred Investment Fund to be used for projects in the State Transportation Improvement Program pursuant to paragraph (3) of subdivision (c) of Section 7104.",
     "(2) The next two hundred thirty-two million dollars ($232,000,000) and any interest due pursuant to this section shall be distributed to cities and counties, as follows:",
     "(A) One hundred sixteen million dollars ($116,000,000) and any interest due pursuant to this section shall be transferred to cities for the purposes specified in Section 7104 pursuant to the formula in paragraph (5) of subdivision (c) of that section.",
     "(B) One hundred sixteen million dollars ($116,000,000) and any interest due pursuant to this section shall be transferred to counties for the purposes specified in Section 7104 pursuant to the formula in paragraph (4) of subdivision (c) of that section.",
     "(3) One hundred sixteen million dollars ($116,000,000) and any interest due pursuant to this section shall be transferred to the Public Transportation Account for allocation pursuant to Section 99312 of the Public Utilities Code.",
     "(4) Any funds remaining following the distributions required by paragraphs (1), (2), and (3) shall be transferred to the Traffic Congestion Relief Fund, and shall be deemed to be funds received by that fund in the 2004–05 fiscal year. It is estimated that the amount to be available under this subparagraph will be three hundred fifteen million dollars ($315,000,000)."]
  -- CA:7107@RTC7107.2005766
  | .continuousFund =>
    ["Pursuant to the requirements of paragraph (1) of subdivision (b) of Section 1 of Article XIX B of the California Constitution, moneys in the Transportation Investment Fund derived from the 2005-06, 2006-07, and 2007-08 fiscal year transfers from the General Fund made pursuant to subdivision (a) and paragraph (1) of subdivision (b) of Section 1 of Article XIX B of the California Constitution are hereby continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in Section 7104 as that section read on March 6, 2002."]
  -- CA:7152@RTC7152.19949039
  | .falseFiling =>
    ["(a) Any person required to make, render, sign, or verify any report who makes any false or fraudulent return, with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a misdemeanor punishable as provided in Section 7153.",
     "(b) Any person who willfully aids or assists in, or procures, counsels, or advises in, the preparation or presentation, in connection with any matter arising under this part, of a return, affidavit, claim, or other document that is fraudulent or false as to any material matter, whether or not the falsity or fraud is with the knowledge or consent of the person authorized or required to present the return, affidavit, claim, or document, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:7153@RTC7153.1984149015
  | .generalOffense =>
    ["Any violation of this part by any person, except as otherwise provided, is a misdemeanor. Each offense shall be punished by a fine of not less than one thousand dollars ($1,000) and not more than five thousand dollars ($5,000), or imprisonment not exceeding one year in the county jail, or both the fine and imprisonment in the discretion of the court."]
  -- CA:7153.5@RTC7153.5.199490310
  | .rollingFelony =>
    ["Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the reporting, assessment, or payment of a tax or an amount due required by law to be made is guilty of a felony when the amount of unreported tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, two years, or three years, or both the fine and imprisonment in the discretion of the court."]
  -- CA:7153.6@RTC7153.6.20135321
  | .deviceOffenses =>
    ["(a) Notwithstanding any other provision of this part, any person who purchases, installs, or uses in this state any automated sales suppression device or zapper or phantom-ware with the intent to defeat or evade the determination of an amount due pursuant to this part is guilty of a misdemeanor.",
     "(b) (1) Any person who, for commercial gain, sells, purchases, installs, transfers, or possesses in this state any automated sales suppression device or zapper or phantom-ware with the knowledge that the sole purpose of the device is to defeat or evade the determination of an amount due pursuant to this part is guilty of an offense punishable by a fine as specified in paragraph (2), by imprisonment in a county jail for not more than one year, or, pursuant to subdivision (h) of Section 1170 of the Penal Code, for 16 months, or two or three years, or by both that fine and imprisonment. In addition, any person who uses an automated sales suppression device or zapper or phantom-ware shall be liable for all taxes, interest, and penalties due as a result of the use of that device.",
     "(2) (A) Where a person is guilty of the offense described in paragraph (1) and the person sold, installed, transferred, or possessed three or fewer automated sales suppression devices or zappers or phantom-ware, that person shall be guilty of an offense punishable by a fine of not more than five thousand dollars ($5,000).",
     "(B) Where a person is guilty of the offense described in paragraph (1) and the person sold, installed, transferred, or possessed more than three automated sales suppression devices or zappers or phantom-ware, that person shall be guilty of an offense punishable by a fine of not more than ten thousand dollars ($10,000).",
     "(3) This subdivision shall not apply to a person that is a corporation that possesses any automated sales suppression device or zapper or phantom-ware for the sole purpose of developing hardware or software to combat the evasion of taxes by use of automated sales suppression devices or zappers or phantom-ware.",
     "(c) For purposes of this section:",
     "(1) “Automated sales suppression device” or “zapper” means a software program carried on a memory stick or removable compact disc, accessed through an Internet link, or accessed through any other means, that falsifies the electronic records of electronic cash registers and other point-of-sale systems, including, but not limited to, transaction data and transaction reports.",
     "(2) “Electronic cash register” means a device that keeps a register or supporting documents through the means of an electronic device or computer system designed to record transaction data for the purpose of computing, compiling, or processing retail sales transaction data in whatever manner.",
     "(3) “Phantom-ware” means a hidden, preinstalled, or installed at a later time programming option embedded in the operating system of an electronic cash register or hardwired into the electronic cash register that can be used to create a virtual second till or may eliminate or manipulate transaction records that may or may not be preserved in digital formats to represent the true or manipulated record of transactions in the electronic cash register.",
     "(4) “Transaction data” includes information regarding items purchased by a customer, the price for each item, a taxability determination for each item, a segregated tax amount for each of the taxed items, the amount of cash or credit tendered, the net amount returned to the customer in change, the date and time of the purchase, the name, address, and identification number of the vendor, and the receipt or invoice number of the transaction.",
     "(d) This section shall not preclude prosecution under any other law."]
  -- CA:7154@RTC7154.19929028
  | .criminalCalendar =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within five years after the commission of the offense, or within two years after the violation is discovered, whichever is later."]
  -- CA:7155@RTC7155.1984149016
  | .missingPermit =>
    ["(a) Any person who, for the purpose of evading the payment of taxes due under this part, knowingly fails to obtain a valid permit prior to the date on which the first tax return is due shall be liable for a penalty of 50 percent of any tax determined to be due for the period during which the person engaged in business in this state as a seller without a valid permit.",
     "(b) This section shall not apply to any person whose measure of tax liability over the period during which he or she was engaged in business in this state as a seller without a valid permit averaged one thousand dollars ($1,000) or less per month.",
     "(c) This section shall not apply to the amount of taxes due on the sale or use of a vehicle, vessel, or aircraft, if the amount is subject to the penalty imposed by Section 6485.1 or Section 6514.1."]
  -- CA:7157@RTC7157.201172712
  | .courtRestitution =>
    ["(a) (1) Restitution orders or any other amounts imposed by a court of competent jurisdiction for criminal offenses upon a person or any other entity that are due and payable to the board may be collected by the board in any manner provided by law for collection of a delinquent sales and use tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
     "(2) Amounts imposed by a court of competent jurisdiction as an order of restitution for criminal offenses shall be treated as final and due and payable to the State of California on the date that amount is established on the records of the board.",
     "(b) Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7285) shall apply to amounts collected under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
     "(c) Notwithstanding Chapter 7 (commencing with Section 6901), a refund or credit shall not be allowed for any amounts paid or payments applied under this section.",
     "(d) Amounts authorized to be collected pursuant to this section may accrue interest at the greater of the rate applicable to the amounts being collected or the rate provided under Section 6591.5 from and after the date the amounts are established on the records of the board.",
     "(e) Amounts authorized to be collected pursuant to this section shall not be subject to any statute of limitations set forth in Chapter 6 (commencing with Section 6701).",
     "(f) Notwithstanding Section 6738 or Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, any portion of the amounts authorized to be collected under this section that remain unsatisfied may be collected by the recording of a notice of state tax lien. The board may record or extend a recorded notice of state tax lien at any time until the amount due, including any accrued interest, is paid in full.",
     "(g) This section shall apply on and after January 1, 2012, to amounts authorized to be collected pursuant to this section that are due and payable to the board before, on, or after January 1, 2012."]
  -- CA:7176@RTC7176.194136
  | .sameQuarter =>
    ["In the determination of any case arising under this part the rule of res judicata is applicable only if the liability involved is for the same quarterly period as was involved in another case previously determined."]
end TaxLaw.ReturnsAndCollectionLaw
