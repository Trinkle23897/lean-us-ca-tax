import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedCollectionLaw
open Lean

inductive Code where
  | serviceCA11475
  | enforceCA11524
  | clearanceCA38563
  | enforceCA38564
  | enforceCA46454
  | enforceCA60474
  | securityDepositCA7916
  | notifyCA7956
  | identifyCA7957
  | accelerateCA7958
  | enforceCA9024
  | noInjunctionCA11571
  | assignmentCA11577
  | specificGroundsCA30363
  | assignmentCA30407
  | noInjunctionCA32411
  | assignmentCA32418
  | noInjunctionCA38611
  | noInjunctionCA40125
  | noInjunctionCA41108
  | specificGroundsCA46503
  | invoiceCA60502_1
  | taxBusCA60502_2
  | misuseCA60503_1
  | dyeCA60504
  | payCA60505
  | authenticatedCA60505_5
  | threeYearsCA60507
  | insteadCA60508
  | insteadCA60508_3
  | noInjunctionCA60541
  | agricultureCA8101_1
  | noAircraftCA8101_5
  | boatsCA8101_7
  | payCA8103
  | felonyCA8103_5
  | inspectCA8104
  | extendCA8104_5
  | threeYearsCA8105
  | insteadCA8106
  | lossCA8107
  | noInjunctionCA8146
  | assignmentCA8152
  | noInjunctionCA9171
  | assignmentCA9175
  | cigaretteReportCA30459_8
  | surtaxFundCA32230
  | booksCA32453
  | primaryFundCA32501
  | transferCA32502
  | specifiedCA32551
  | divertCA32553
  | otherCA32554
  | felonyCA32555
  | unpaidCA32557
  | connectionsCA35002
  | carrierSavedCA6012_5
  | wheelsCA6022
  | affidavitCA6388_3
  | advertiseCA6205
  | criminalCA6207
  | registerCA6226
  | import1941CA6246
  | localNumberCA6066_4
  | warnedCA6066_5
  | movedCA6068
  | againCA6069
  | illicitCA6071
  | inactiveSupportCA6160
  | retentionCA6164
  | inspectionCA6166
  | falseRecordsUS7124
  | promotionCA7077
  | salesLettersCA7078
  | simpleCA7086
  | appropriationCA7107
  | authorityUS6202
  | handlingUS6804
  | timeWithdrawnUS6864
  | restrainingUS6904
  | auditorDelayCA19105
  | hardshipCA19112
  | auditedCA19193
  | federalTaxUS6301
  | foreignCurrencyUS6316
  | roundCreditOrDemandCA19256
  | report2002CA19283
  | trustPaymentCA19289
  | calRegCA19290_1
  | additionalResourcesCA19290
  | installmentsUS6403
  | officerReviewUS6406
  | escheatUS6408
  | informationUS6631
  | roundingUS7504
  | postalExpenseUS7509
  | treasurySealUS7514
  | courseUS7516
  | priceLevyUS7261
  | taxStillDueUS7262
  | taxableGoodsUS7268
  | estateMaterialsUS7269
  | fraudulentDrawbackUS7304
  | seizureUS7321
  | custodyUS7322
  | customsReliefUS7327
  | entryRefusalsUS7342
  | corporatePersonUS7343
  | revenueOfficerUS7344
  | unpaidEstateUS7404
  | suitProceedsUS7406
  | preparerProofUS7427
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .serviceCA11475 => "11475"
  | .enforceCA11524 => "11524"
  | .clearanceCA38563 => "38563"
  | .enforceCA38564 => "38564"
  | .enforceCA46454 => "46454"
  | .enforceCA60474 => "60474"
  | .securityDepositCA7916 => "7916"
  | .notifyCA7956 => "7956"
  | .identifyCA7957 => "7957"
  | .accelerateCA7958 => "7958"
  | .enforceCA9024 => "9024"
  | .noInjunctionCA11571 => "11571"
  | .assignmentCA11577 => "11577"
  | .specificGroundsCA30363 => "30363"
  | .assignmentCA30407 => "30407"
  | .noInjunctionCA32411 => "32411"
  | .assignmentCA32418 => "32418"
  | .noInjunctionCA38611 => "38611"
  | .noInjunctionCA40125 => "40125"
  | .noInjunctionCA41108 => "41108"
  | .specificGroundsCA46503 => "46503"
  | .invoiceCA60502_1 => "60502.1"
  | .taxBusCA60502_2 => "60502.2"
  | .misuseCA60503_1 => "60503.1"
  | .dyeCA60504 => "60504"
  | .payCA60505 => "60505"
  | .authenticatedCA60505_5 => "60505.5"
  | .threeYearsCA60507 => "60507"
  | .insteadCA60508 => "60508"
  | .insteadCA60508_3 => "60508.3"
  | .noInjunctionCA60541 => "60541"
  | .agricultureCA8101_1 => "8101.1"
  | .noAircraftCA8101_5 => "8101.5"
  | .boatsCA8101_7 => "8101.7"
  | .payCA8103 => "8103"
  | .felonyCA8103_5 => "8103.5"
  | .inspectCA8104 => "8104"
  | .extendCA8104_5 => "8104.5"
  | .threeYearsCA8105 => "8105"
  | .insteadCA8106 => "8106"
  | .lossCA8107 => "8107"
  | .noInjunctionCA8146 => "8146"
  | .assignmentCA8152 => "8152"
  | .noInjunctionCA9171 => "9171"
  | .assignmentCA9175 => "9175"
  | .cigaretteReportCA30459_8 => "30459.8"
  | .surtaxFundCA32230 => "32230"
  | .booksCA32453 => "32453"
  | .primaryFundCA32501 => "32501"
  | .transferCA32502 => "32502"
  | .specifiedCA32551 => "32551"
  | .divertCA32553 => "32553"
  | .otherCA32554 => "32554"
  | .felonyCA32555 => "32555"
  | .unpaidCA32557 => "32557"
  | .connectionsCA35002 => "35002"
  | .carrierSavedCA6012_5 => "6012.5"
  | .wheelsCA6022 => "6022"
  | .affidavitCA6388_3 => "6388.3"
  | .advertiseCA6205 => "6205"
  | .criminalCA6207 => "6207"
  | .registerCA6226 => "6226"
  | .import1941CA6246 => "6246"
  | .localNumberCA6066_4 => "6066.4"
  | .warnedCA6066_5 => "6066.5"
  | .movedCA6068 => "6068"
  | .againCA6069 => "6069"
  | .illicitCA6071 => "6071"
  | .inactiveSupportCA6160 => "6160"
  | .retentionCA6164 => "6164"
  | .inspectionCA6166 => "6166"
  | .falseRecordsUS7124 => "US:7124"
  | .promotionCA7077 => "7077"
  | .salesLettersCA7078 => "7078"
  | .simpleCA7086 => "7086"
  | .appropriationCA7107 => "7107"
  | .authorityUS6202 => "US:6202"
  | .handlingUS6804 => "US:6804"
  | .timeWithdrawnUS6864 => "US:6864"
  | .restrainingUS6904 => "US:6904"
  | .auditorDelayCA19105 => "19105"
  | .hardshipCA19112 => "19112"
  | .auditedCA19193 => "19193"
  | .federalTaxUS6301 => "US:6301"
  | .foreignCurrencyUS6316 => "US:6316"
  | .roundCreditOrDemandCA19256 => "19256"
  | .report2002CA19283 => "19283"
  | .trustPaymentCA19289 => "19289"
  | .calRegCA19290_1 => "19290.1"
  | .additionalResourcesCA19290 => "19290"
  | .installmentsUS6403 => "US:6403"
  | .officerReviewUS6406 => "US:6406"
  | .escheatUS6408 => "US:6408"
  | .informationUS6631 => "US:6631"
  | .roundingUS7504 => "US:7504"
  | .postalExpenseUS7509 => "US:7509"
  | .treasurySealUS7514 => "US:7514"
  | .courseUS7516 => "US:7516"
  | .priceLevyUS7261 => "US:7261"
  | .taxStillDueUS7262 => "US:7262"
  | .taxableGoodsUS7268 => "US:7268"
  | .estateMaterialsUS7269 => "US:7269"
  | .fraudulentDrawbackUS7304 => "US:7304"
  | .seizureUS7321 => "US:7321"
  | .custodyUS7322 => "US:7322"
  | .customsReliefUS7327 => "US:7327"
  | .entryRefusalsUS7342 => "US:7342"
  | .corporatePersonUS7343 => "US:7343"
  | .revenueOfficerUS7344 => "US:7344"
  | .unpaidEstateUS7404 => "US:7404"
  | .suitProceedsUS7406 => "US:7406"
  | .preparerProofUS7427 => "US:7427"

def Code.words : Code → List String
  -- CA:11475@RTC11475.199869511
  | .serviceCA11475 =>
    ["In any action brought under this part, process may be served according to the Code of Civil Procedure and the Civil Code or may be served upon any agent or clerk in this state employed by any private railroad car company in a place of business maintained by the private railroad car company in this state. In the latter case, a copy of the process shall be sent by registered mail to the private railroad car company at its principal or home office."]
  -- CA:11524@RTC11524.199123615
  | .enforceCA11524 =>
    ["The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of assessment, not later than three years after the date the board is notified of the purchase of the business. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 11336) of Chapter 2. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. The provisions of this chapter with respect to the collection of any amount required to be paid under this part shall apply when the notice becomes final."]
  -- CA:38563@RTC38563.198518615
  | .clearanceCA38563 =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of this certificate, or after the payment of the amounts is secured to the satisfaction of the board. This security is not subject to the limitations contained in Section 38501."]
  -- CA:38564@RTC38564.199123618
  | .enforceCA38564 =>
    ["The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of a deficiency determination, not later than three years after the date the board is notified of the purchase of the business. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 38441) of Chapter 5. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. The provisions of this chapter with respect to the collection of any amount required to be paid under this part shall apply when the notice becomes final."]
  -- CA:46454@RTC46454.19913006
  | .enforceCA46454 =>
    ["The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of a deficiency determination, not later than three years after the date the board is notified of the purchase of the business or stock of goods. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 46351) of Chapter 3. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. This chapter, with respect to the collection of any amount required to be paid under this part, shall apply when the notice becomes final."]
  -- CA:60474@RTC60474.199491217
  | .enforceCA60474 =>
    ["The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of a deficiency determination, not later than three years after the date the board is notified of the purchase of the business or stock of goods. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 60350) of Chapter 6. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. This chapter, with respect to the collection of any amount required to be paid under this part, shall apply when the notice becomes final."]
  -- CA:7916@RTC7916.1987387
  | .securityDepositCA7916 =>
    ["Upon receipt of a certificate of the Controller setting forth the amount of a taxpayer’s delinquencies, the board shall pay to the Controller the amount so certified from the money deposited with the board by the taxpayer or from the amounts received from the sale of bonds or other obligations deposited with the board by the taxpayer. Securities deposited with the board which have a prevailing market price may be sold by the board for the purposes of this section at private sale at a price not lower than the prevailing market price thereof."]
  -- CA:7956@RTC7956.2000105324
  | .notifyCA7956 =>
    ["Whenever a supplier ceases to engage in business as a supplier within the state by reason of the discontinuance, sale, or transfer of the business, the supplier shall give notice in writing thereof to the board on or before the date of the discontinuance, sale, or transfer."]
  -- CA:7957@RTC7957.194137
  | .identifyCA7957 =>
    ["The notice shall give the date of discontinuance or, in the event of a sale or transfer of the business, the date thereof and the name and address of the purchaser or transferee."]
  -- CA:7958@RTC7958.2000105325
  | .accelerateCA7958 =>
    ["All amounts under this part, not yet due and payable under other provisions hereof, become due and payable concurrently with the discontinuance, sale, or transfer. The supplier shall forthwith make a report and pay all of the amounts due and shall surrender the supplier’s license to the board."]
  -- CA:9024@RTC9024.1990742
  | .enforceCA9024 =>
    ["The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of a deficiency determination, not later than three years after the date the board is notified of the purchase of the business or stock of goods. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 8851) of Chapter 4. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. This chapter, with respect to the collection of any amount required to be paid under this part, shall apply when the notice becomes final."]
  -- CA:11571@RTC11571.194141
  | .noInjunctionCA11571 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this State or against any officer of the State to prevent or enjoin under this part the assessment of property or the collection of any amount required to be collected."]
  -- CA:11577@RTC11577.1945501
  | .assignmentCA11577 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person who paid the amount."]
  -- CA:30363@RTC30363.19591040
  | .specificGroundsCA30363 =>
    ["Every claim for refund or credit shall be in writing and shall state the specific grounds upon which it is founded."]
  -- CA:30407@RTC30407.19591040
  | .assignmentCA30407 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person making the payment or by any person other than the person making the payment."]
  -- CA:32411@RTC32411.19551842
  | .noInjunctionCA32411 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this State or against any officer of the State to prevent or enjoin the collection of any tax sought to be collected."]
  -- CA:32418@RTC32418.19551842
  | .assignmentCA32418 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any tax paid when the action is brought by or in the name of an assignee of the taxpayer paying the tax or by any person other than the person who has paid the tax."]
  -- CA:38611@RTC38611.1976176
  | .noInjunctionCA38611 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any officer of the state to prevent or enjoin the collection under this part of any tax or any amount of tax required to be collected."]
  -- CA:40125@RTC40125.1974991
  | .noInjunctionCA40125 =>
    ["No injunction, or writ of mandate, judgment of declaratory relief, or other legal or equitable process shall issue in any suit, action, or proceeding in any court against the state or against any officer of the state to prevent or enjoin the collection under this part of any surcharge, or any amount of surcharge required to be collected."]
  -- CA:41108@RTC41108.1976443
  | .noInjunctionCA41108 =>
    ["No injunction, or writ of mandate, judgment of declaratory relief, or other legal or equitable process shall issue in any suit, action, or proceeding in any court against the state or against any officer of the state to prevent or enjoin the collection under this part of any tax or any amount of tax required to be collected."]
  -- CA:46503@RTC46503.19913006
  | .specificGroundsCA46503 =>
    ["Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:60502.1@RTC60502.1.199491217
  | .invoiceCA60502_1 =>
    ["No tax shall be included in the sales price or on the sales invoice by the ultimate vendor on diesel fuel sold to an ultimate purchaser."]
  -- CA:60502.2@RTC60502.2.199491217
  | .taxBusCA60502_2 =>
    ["Notwithstanding the refund provided for by Section 60502 and the exemption provided for by subparagraph (B) of paragraph (5) of subdivision (a) of Section 60100, any exempt bus operation using diesel fuel on which the tax has been refunded under Section 60502 or exempt from tax under subparagraph (B) of paragraph (5) of subdivision (a) of Section 60100 shall, for the privilege of operating buses on state highways and freeways, make a payment equal to one cent ($0.01) for each gallon of the refunded or exempt diesel fuel used. The payments required by this subdivision shall be paid to the State Board of Equalization in the manner prescribed by the board, and the payments shall be treated as a tax for all purposes of this part."]
  -- CA:60503.1@RTC60503.1.200142973
  | .misuseCA60503_1 =>
    ["If a purchaser gives a Section 60503 exemption certificate to an ultimate vendor to the effect that the diesel fuel purchased will be used on a farm for farming purposes or in an exempt bus operation, and sells the diesel fuel or uses the diesel fuel in some other manner or for some other purpose, the purchaser will be liable for payment of the tax under Chapter 2 (commencing with Section 60050) of this part. The tax, applicable penalties, and interest shall become due and payable and shall be ascertained and determined in the same manner as the backup tax under Section 60361.5."]
  -- CA:60504@RTC60504.199491217
  | .dyeCA60504 =>
    ["For the purpose of refund claims filed pursuant to this article, diesel fuel containing a de minimis quantity of dye shall not be considered diesel fuel containing visible evidence of dye."]
  -- CA:60505@RTC60505.19977616
  | .payCA60505 =>
    ["The board, upon the presentation of the claim and the invoice, shall cause to be paid to the claimant from the taxes collected under this part an amount equal to the taxes collected on the diesel fuel with respect to which the refund is claimed under this article. If no original invoice was created, electronic invoicing shall be accepted as reflected by a computerized facsimile when accompanied by an original copy of the bill of lading or fuel manifest that can be directly tied to the electronic invoice."]
  -- CA:60505.5@RTC60505.5.20154812
  | .authenticatedCA60505_5 =>
    ["The claim for refund forms prescribed in subdivision (d) of Section 60501 and subdivision (d) of Section 60502 may include, but not be limited to, electronic media. The claim for refund forms shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:60507@RTC60507.200360518
  | .threeYearsCA60507 =>
    ["All applications for refund provided under this article shall be filed within three years from the date of the purchase of the diesel fuel or, if the tax was not invoiced at the time of the purchase of the diesel fuel, the application for refund shall be filed within six months after the receipt of an invoice for the tax, whichever period expires later. Any application filed after the time prescribed shall not be considered for any purpose by the board, the Treasurer, or the state."]
  -- CA:60508@RTC60508.20095459
  | .insteadCA60508 =>
    ["In lieu of the collection and refund of the tax on tax-paid diesel fuel exported, removed, sold, or used by a supplier in a manner that would entitle the supplier to claim a refund under this article, credit may be given the supplier upon the supplier’s tax return and the determination of the amount of the supplier’s tax shall be in accordance with any rules and regulations the board may prescribe."]
  -- CA:60508.3@RTC60508.3.19953415
  | .insteadCA60508_3 =>
    ["In lieu of the refund of tax on diesel fuel used by a government entity in the manner as would entitle a government entity to claim a refund under this article, credit may be given to the government entity upon the government entity’s tax return and the demonstration of the amount of the government entity’s tax."]
  -- CA:60541@RTC60541.199491217
  | .noInjunctionCA60541 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any officer of the state to prevent or enjoin the collection under this part of any tax or other amounts required to be collected or to prevent or enjoin the revocation of any permit issued under this part or any other action whereby it is sought to enforce the payment of any tax or other amounts required to be paid."]
  -- CA:8101.1@RTC8101.1.19671682
  | .agricultureCA8101_1 =>
    ["For the purposes of subdivision (a) of Section 8101, the tax shall be refunded to any person with respect to fuel used in the operation of a motor vehicle on any highway which is under the jurisdiction of the United States Department of Agriculture and with respect to the use of such highway such person pays, or contributes to, the cost of construction or maintenance thereof pursuant to an agreement with or permission of, the United States Department of Agriculture."]
  -- CA:8101.5@RTC8101.5.198910278
  | .noAircraftCA8101_5 =>
    ["No refund of any tax shall be granted on motor vehicle fuel used in propelling an aircraft in this state."]
  -- CA:8101.7@RTC8101.7.19711400
  | .boatsCA8101_7 =>
    ["No refund of any tax shall be granted which is attributable to the distribution of motor vehicle fuel for use or used in propelling a vessel in the state, except any tax which is attributable to the distribution of motor vehicle fuel for use or used in propelling a vessel operated by its owner on waters located on private property owned or controlled by him."]
  -- CA:8103@RTC8103.20036973
  | .payCA8103 =>
    ["The Controller, upon the presentation of the properly completed claim and the invoice or other evidence of each purchase that is satisfactory to the Controller, shall cause to be paid to the claimant from the taxes collected under this part an amount equal to the taxes collected on the motor vehicle fuel in respect to which the refund is claimed."]
  -- CA:8103.5@RTC8103.5.194715
  | .felonyCA8103_5 =>
    ["Any person who wilfully makes or subscribes to a claim for refund under this article which he does not believe to be true and correct as to every material matter, shall be guilty of a felony, and upon conviction thereof shall be subject to the penalties prescribed for perjury by the Penal Code."]
  -- CA:8104@RTC8104.20036974
  | .inspectCA8104 =>
    ["In order to establish the validity of any claim the Controller may, upon demand, examine the books and records of the claimant for that purpose. The failure of the claimant to accede to that demand constitutes a waiver of all right to the refund claimed on account of the transactions questioned. The examination may be made either through employees of the office of the Controller or of the office of the board. Supporting evidence of all purchases included in a claim for refund shall be maintained by the claimant for inspection by the Controller or the office of the board for four years after the date of refund."]
  -- CA:8104.5@RTC8104.5.1943459
  | .extendCA8104_5 =>
    ["If any person does not use motor vehicle fuel as provided in subdivision (a) of Section 8101 within the time required for filing an application for a refund, he may within that time file a written request with the Controller for an extension of time within which to apply for a refund. The request shall state the amount of fuel involved, the date of its purchase, and the manner and the equipment in which the fuel is intended to be used. Thereupon the Controller may extend the time within which an application for refund may be filed."]
  -- CA:8105@RTC8105.20036056
  | .threeYearsCA8105 =>
    ["All applications for refund provided under this article shall be filed within three years from the date of the purchase of the motor vehicle fuel or, if the tax was not invoiced at the time of the purchase of the motor vehicle fuel, the application for refund shall be filed within six months after the receipt of an invoice for the tax, whichever period expires later. Any application filed after the time prescribed shall not be considered for any purpose by the Controller, the Treasurer, or the state."]
  -- CA:8106@RTC8106.20063642
  | .insteadCA8106 =>
    ["In lieu of the collection and refund of the tax on tax-paid motor vehicle fuel exported, removed, sold, or used by a supplier in a manner that would entitle the supplier to claim a refund under Section 8101, credit may be given the supplier upon the supplier’s tax return, and the determination of the amount of tax shall be determined in accordance with any rules and regulations the board may prescribe."]
  -- CA:8107@RTC8107.194137
  | .lossCA8107 =>
    ["No refund shall be granted for losses in handling, transporting, or storing motor vehicle fuel."]
  -- CA:8146@RTC8146.2000105336
  | .noInjunctionCA8146 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any officer of the state to prevent or enjoin the collection under this part of any tax determined by the board."]
  -- CA:8152@RTC8152.2000105338
  | .assignmentCA8152 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the State Treasurer to recover any tax paid when the action is brought by or in the name of an assignee of the supplier paying the tax or by any person other than the person who paid the tax."]
  -- CA:9171@RTC9171.1941870
  | .noInjunctionCA9171 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this State or against any officer of the State to prevent or enjoin the collection under this part of any excise tax or other amounts required to be collected or to prevent or enjoin the revocation of any permit issued under this part or any other action whereby it is sought to enforce the payment of any excise tax or other amounts required to be paid."]
  -- CA:9175@RTC9175.194138
  | .assignmentCA9175 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the user."]
  -- CA:30459.8@RTC30459.8.20046342
  | .cigaretteReportCA30459_8 =>
    ["The board shall, in each calendar quarter, post on its Web site the amounts of cigarette and tobacco products revenues collected and disbursed for the previous calendar quarter to the General Fund, Breast Cancer Fund, the Cigarette and Tobacco Products Surtax Fund, and the California Children and Families Trust Fund Account."]
  -- CA:32230@RTC32230.1991861
  | .surtaxFundCA32230 =>
    ["All surtaxes, interest, and penalties imposed and required to be paid under this chapter shall be made in remittances to the State Board of Equalization and shall be deposited in the General Fund."]
  -- CA:32453@RTC32453.19551842
  | .booksCA32453 =>
    ["The board may make such examinations of the books and records of any person selling, manufacturing, warehousing, or transporting alcoholic beverages as it may deem necessary in carrying out the provisions of this part."]
  -- CA:32501@RTC32501.19551842
  | .primaryFundCA32501 =>
    ["All taxes, interest, and penalties imposed and all amounts of tax required to be paid to the State under this part shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the State Treasurer to be deposited in the State Treasury to the credit of the Alcohol Beverage Control Fund."]
  -- CA:32502@RTC32502.19551842
  | .transferCA32502 =>
    ["The money in the fund shall, upon order of the Controller, be drawn therefrom for refunds under this part or be transferred to the General Fund of the State."]
  -- CA:32551@RTC32551.19551842
  | .specifiedCA32551 =>
    ["Any person who knowingly or wilfully files a false tax return with the board, and any person who refuses to permit the board or any of its representatives to make any inspection or examination for which provision is made in this part, or who fails to keep books of account as prescribed by the board, or who fails to preserve such books for the inspection of the board for such time as the board deems necessary, or who alters, cancels, or obliterates entries in such books of account for the purpose of falsifying the records of sales of alcoholic beverages made under this part, is guilty of a misdemeanor and shall be punished by a fine of not less than one hundred dollars ($100) nor more than one thousand dollars ($1,000), or by imprisonment in the county jail for not less than one month nor more than six months, or by both such fine and imprisonment."]
  -- CA:32553@RTC32553.19551842
  | .divertCA32553 =>
    ["Any person who diverts or conspires with others to divert for beverage use any alcohol or other distilled spirits or wine sold tax free for use in the trades, professions, or industries is guilty of a felony."]
  -- CA:32554@RTC32554.19831092374
  | .otherCA32554 =>
    ["Every person convicted for a violation of any of the provisions of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of not more than one thousand dollars ($1,000) or by imprisonment in the county jail for not more than six months, or by both such fine and imprisonment."]
  -- CA:32555@RTC32555.201115578
  | .felonyCA32555 =>
    ["Every person convicted of a felony for a violation of any of the provisions of this part for which another punishment is not specifically provided for in this part shall be punished by a fine of not more than ten thousand dollars ($10,000) or by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both such fine and imprisonment."]
  -- CA:32557@RTC32557.1996108747.5
  | .unpaidCA32557 =>
    ["Any person who knowingly possesses, keeps, stores, or retains for the purpose of sale, or sells or offers to sell, any container or containers of alcoholic beverage with a tax value greater than five hundred dollars ($500) where the taxes imposed under this part have not been paid is guilty of a misdemeanor."]
  -- CA:35002@RTC35002.19635
  | .connectionsCA35002 =>
    ["A subscription television corporation shall have authority to engage in the subscription television business in this State and within all or part of any local agency, local agencies, or combinations thereof, and in connection therewith to connect the establishments of subscribers, or to cause such establishments to be connected, with communication conduits by erecting, installing, constructing, repairing, replacing, reconstructing, maintaining and retaining such poles, wires, cables, conductors, ducts, conduits, vaults, manholes, amplifiers, appliances, attachments and other property as may be necessary for such purpose, in, on, over, along and across any public street, road, highway or freeway or in, on, over, along and across any of the waters within this State in such manner and at such points as not to incommode the public use of the street, road, highway or freeway or to interrupt the navigation of the waters."]
  -- CA:6012.5@RTC6012.5.19623
  | .carrierSavedCA6012_5 =>
    ["Nothing in Sections 6011 and 6012 shall affect the exemption afforded under Section 6385 to sales of tangible personal property to a common carrier under the circumstances set forth in Section 6385."]
  -- CA:6022@RTC6022.19631858
  | .wheelsCA6022 =>
    ["“Vehicle” and “motor vehicle,” as used in this part, shall have the meanings ascribed to them in Sections 415 and 670 of the Vehicle Code."]
  -- CA:6388.3@RTC6388.3.198511521
  | .affidavitCA6388_3 =>
    ["The State Board of Equalization shall prepare and distribute a standard form or forms for the purchaser affidavit required by Sections 6388 and 6388.5."]
  -- CA:6205@RTC6205.194136
  | .advertiseCA6205 =>
    ["It is unlawful for any retailer to advertise or hold out or state to the public or to any customer, directly or indirectly, that the tax or any part thereof will be assumed or absorbed by the retailer or that it will not be added to the selling price of the property sold or that if added it or any part thereof will be refunded."]
  -- CA:6207@RTC6207.194136
  | .criminalCA6207 =>
    ["Any person violating Sections 6203, 6205, or 6206 is guilty of a misdemeanor."]
  -- CA:6226@RTC6226.194136
  | .registerCA6226 =>
    ["Every retailer selling tangible personal property for storage, use, or other consumption in this State shall register with the board and give the name and address of all agents operating in this State, the location of all distribution or sales houses or offices or other places of business in this State, and such other information as the board may require."]
  -- CA:6246@RTC6246.1943699
  | .import1941CA6246 =>
    ["It shall be further presumed that tangible personal property shipped or brought to this State by the purchaser was purchased from a retailer on or after July 1, 1935, for storage, use, or other consumption in this State."]
  -- CA:6066.4@RTC6066.4.200347121.1
  | .localNumberCA6066_4 =>
    ["A city, county, or city and county may require each person desiring to engage in business in that jurisdiction for the purposes of selling tangible personal property to provide his or her seller’s permit account number, if any."]
  -- CA:6066.5@RTC6066.5.1980912
  | .warnedCA6066_5 =>
    ["At the time the board provides the applicant with an application form, the applicant shall be provided with a written notice in a form prescribed by the board outlining the provisions of Sections 6072 and 6094.5 and the penalties that will accrue to the applicant should the permit be used in a manner which is prohibited by those sections."]
  -- CA:6068@RTC6068.19665
  | .movedCA6068 =>
    ["Upon such notification of a change of address as may be required by the board, a permit may be reissued for the new address of a business place of a permitholder without the filing of a new application."]
  -- CA:6069@RTC6069.20095451
  | .againCA6069 =>
    ["A seller whose permit has been previously suspended or revoked shall pay the board a fee of one hundred dollars ($100) for the renewal or issuance of a permit."]
  -- CA:6071@RTC6071.198613618
  | .illicitCA6071 =>
    ["A person who engages in business as a seller in this state without a permit or permits or after a permit has been suspended or revoked, and each officer of any corporation which so engages in business, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6160@RTC6160.20107257
  | .inactiveSupportCA6160 =>
    ["A permit issued pursuant to this article shall be held only by a seller that is actively engaged in arranging for the retail sale of support services. Any seller not so engaged shall forthwith surrender its permit to the board for cancellation. The board may revoke the permit of a seller found to be not actively engaged in arranging for the retail sale of support services."]
  -- CA:6164@RTC6164.20107257
  | .retentionCA6164 =>
    ["Every provider and seller shall keep any records, receipts, invoices, and other pertinent papers in such form as the board may require."]
  -- CA:6166@RTC6166.20107257
  | .inspectionCA6166 =>
    ["The board, or any person authorized in writing by the board, may examine the books, papers, records, and equipment of any seller or provider, and may investigate the character of the business of the seller, pursuant to Section 7054."]
  -- US:7124
  | .falseRecordsUS7124 =>
    ["For criminal penalties for concealment of property, false statement, or falsifying and destroying records, in connection with any closing agreement, compromise, or offer of compromise, see section 7206."]
  -- CA:7077@RTC7077.20042266
  | .promotionCA7077 =>
    ["The board shall adequately publicize the tax penalty amnesty program so as to maximize public awareness of the participation in the program. The board shall coordinate to the highest degree possible its publicity efforts and other actions taken in implementing this article with similar programs administered by the Franchise Tax Board."]
  -- CA:7078@RTC7078.20042266
  | .salesLettersCA7078 =>
    ["Subdivision (b) of Section 19736, to the extent feasible and practical, shall also apply to the board."]
  -- CA:7086@RTC7086.198815741
  | .simpleCA7086 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language which explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include the statement in the annual tax information bulletins which are mailed to taxpayers."]
  -- CA:7107@RTC7107.2005766
  | .appropriationCA7107 =>
    ["Pursuant to the requirements of paragraph (1) of subdivision (b) of Section 1 of Article XIX B of the California Constitution, moneys in the Transportation Investment Fund derived from the 2005-06, 2006-07, and 2007-08 fiscal year transfers from the General Fund made pursuant to subdivision (a) and paragraph (1) of subdivision (b) of Section 1 of Article XIX B of the California Constitution are hereby continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in Section 7104 as that section read on March 6, 2002."]
  -- US:6202
  | .authorityUS6202 =>
    ["If the mode or time for the assessment of any internal revenue tax (including interest, additional amounts, additions to the tax, and assessable penalties) is not otherwise provided for, the Secretary may establish the same by regulations."]
  -- US:6804
  | .handlingUS6804 =>
    ["Except as otherwise expressly provided in this title, the stamps referred to in section 6801 shall be attached, protected, removed, canceled, obliterated, and destroyed, in such manner and by such instruments or other means as the Secretary may prescribe by rules or regulations."]
  -- US:6864
  | .timeWithdrawnUS6864 =>
    ["For termination of extensions of time for payment of income tax granted to corporations expecting carrybacks in case of jeopardy, see section 6164(h)."]
  -- US:6904
  | .restrainingUS6904 =>
    ["For prohibition of suits to restrain enforcement of liability of transferee, or fiduciary, see section 7421(b)."]
  -- CA:19105@RTC19105.200086328
  | .auditorDelayCA19105 =>
    ["In the case of an individual or fiduciary, the Franchise Tax Board shall not assess interest charges pursuant to Section 19101 for the period between 45 days after the date of final review of an audit determining an additional amount is owed and the date a notice of proposed deficiency assessment is sent to the taxpayer."]
  -- CA:19112@RTC19112.19933126
  | .hardshipCA19112 =>
    ["Interest may be waived for any period for which the Franchise Tax Board determines that an individual or fiduciary demonstrates inability to pay that interest solely because of extreme financial hardship caused by significant disability or other catastrophic circumstance. Any waiver under this section shall be withdrawn retroactively if made because of fraud, malfeasance, misrepresentation, or omission of any material fact."]
  -- CA:19193@RTC19193.200086232
  | .auditedCA19193 =>
    ["Nothing in this article shall be construed to mean that by accepting and signing a voluntary disclosure agreement the Franchise Tax Board abdicates the right and authority to examine returns and determine the correct amount of tax for any of the taxable years covered by the voluntary disclosure period agreed upon and to assess any additional tax, penalty, or interest owed as a result of that examination."]
  -- US:6301
  | .federalTaxUS6301 =>
    ["The Secretary shall collect the taxes imposed by the internal revenue laws."]
  -- US:6316
  | .foreignCurrencyUS6316 =>
    ["The Secretary is authorized in his discretion to allow payment of taxes in the currency of a foreign country under such circumstances and subject to such conditions as the Secretary may by regulations prescribe."]
  -- CA:19256@RTC19256.19933126
  | .roundCreditOrDemandCA19256 =>
    ["The Franchise Tax Board may, in the allowance of any amount as a credit or refund, or in the collection of any amount as a deficiency or underpayment, of any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), disregard a fractional part of a dollar unless it amounts to fifty cents ($0.50) or more, in which case it shall be increased to one dollar ($1)."]
  -- CA:19283@RTC19283.20043804
  | .report2002CA19283 =>
    ["The Department of Justice, in consultation with the Franchise Tax Board, shall examine ways to enhance the use and effectiveness of this article through integration with the Department of Justice’s Wanted Persons System and shall report the findings and recommendations to the Legislature on or before January 1, 2002."]
  -- CA:19289@RTC19289.20202115
  | .trustPaymentCA19289 =>
    ["Amounts collected under this article shall be transmitted to the CalSavers Retirement Savings Board for deposit in the CalSavers Retirement Savings Trust pursuant to Title 21 (commencing with Section 100000) of the Government Code, or remitted by means of the Fi$Cal accounting system."]
  -- CA:19290.1@RTC19290.1.20202115
  | .calRegCA19290_1 =>
    ["The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this article. The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation adopted by the Franchise Tax Board, pursuant to this article."]
  -- CA:19290@RTC19290.20202115
  | .additionalResourcesCA19290 =>
    ["The Franchise Tax Board shall seek additional resources needed to accept referrals from CalSavers Retirement Savings Board pursuant to Section 19286."]
  -- US:6403
  | .installmentsUS6403 =>
    ["In the case of a tax payable in installments, if the taxpayer has paid as an installment of the tax more than the amount determined to be the correct amount of such installment, the overpayment shall be credited against the unpaid installments, if any. If the amount already paid, whether or not on the basis of installments, exceeds the amount determined to be the correct amount of the tax, the overpayment shall be credited or refunded as provided in section 6402."]
  -- US:6406
  | .officerReviewUS6406 =>
    ["In the absence of fraud or mistake in mathematical calculation, the findings of fact in and the decision of the Secretary upon the merits of any claim presented under or authorized by the internal revenue laws and the allowance or non-allowance by the Secretary of interest on any credit or refund under the internal revenue laws shall not, except as provided in subchapters C and D of chapter 76 (relating to the Tax Court), be subject to review by any other administrative or accounting officer, employee, or agent of the United States."]
  -- US:6408
  | .escheatUS6408 =>
    ["No overpayment of any tax imposed by this title shall be refunded (and no interest with respect to any such overpayment shall be paid) if the amount of such refund (or interest) would escheat to a State or would otherwise become the property of a State under any law relating to the disposition of unclaimed or abandoned property. No refund (or payment of interest) shall be made to the estate of any decedent unless it is affirmatively shown that such amount will not escheat to a State or otherwise become the property of a State under such a law."]
  -- US:6631
  | .informationUS6631 =>
    ["The Secretary shall include with each notice to an individual taxpayer which includes an amount of interest required to be paid by such taxpayer under this title information with respect to the section of this title under which the interest is imposed and a computation of the interest."]
  -- US:7504
  | .roundingUS7504 =>
    ["The Secretary may by regulations provide that in the allowance of any amount as a credit or refund, or in the collection of any amount as a deficiency or underpayment, of any tax imposed by this title, a fractional part of a dollar shall be disregarded, unless it amounts to 50 cents or more, in which case it shall be increased to 1 dollar."]
  -- US:7509
  | .postalExpenseUS7509 =>
    ["The Postmaster General or his delegate shall at least once a month transfer to the Treasury of the United States a statement of the additional expenditures in the District of Columbia and elsewhere incurred by the United States Postal Service in performing the duties, if any, imposed upon such Service with respect to chapter 21, relating to the tax under the Federal Insurance Contributions Act, and the Secretary shall be authorized and directed to advance from time to time to the credit of the United States Postal Service, from appropriations made for the collection of the taxes imposed by chapter 21, such sums as may be required for such additional expenditures incurred by the United States Postal Service."]
  -- US:7514
  | .treasurySealUS7514 =>
    ["The Secretary is authorized to prescribe or modify seals of office for the district directors of internal revenue and other officers or employees of the Treasury Department to whom any of the functions of the Secretary of the Treasury shall have been or may be delegated. Each seal so prescribed shall contain such device as the Secretary may select. Each seal shall remain in the custody of any officer or employee whom the Secretary may designate, and, in accordance with the regulations approved by the Secretary, may be affixed in lieu of the seal of the Treasury Department to any certificate or attestation (except for material to be published in the Federal Register) that may be required of such officer or employee. Judicial notice shall be taken of any seal prescribed in accordance with this authority, a facsimile of which has been published in the Federal Register together with the regulations prescribing such seal and the affixation thereof."]
  -- US:7516
  | .courseUS7516 =>
    ["The Secretary is authorized within his discretion, upon written request, to admit employees and officials of any State, the Commonwealth of Puerto Rico, any possession of the United States, any political subdivision or instrumentality of any of the foregoing, the District of Columbia, or any foreign government to training courses conducted by the Internal Revenue Service, and to supply them with texts and other training aids. The Secretary may require payment from the party or parties making the request of a reasonable fee not to exceed the cost of the training and training aids supplied pursuant to such request."]
  -- US:7261
  | .priceLevyUS7261 =>
    ["Whoever, in connection with the sale or lease, or offer for sale or lease, of any article taxable under chapter 31, makes any statement, written or oral, in advertisement or otherwise, intended or calculated to lead any person to believe that the price of the article does not include the tax imposed by chapter 31, shall on conviction thereof be fined not more than $1,000."]
  -- US:7262
  | .taxStillDueUS7262 =>
    ["Any person who does any act which makes him liable for special tax under subchapter B of chapter 35 without having paid such tax, shall, besides being liable to the payment of the tax, be fined not less than $1,000 and not more than $5,000."]
  -- US:7268
  | .taxableGoodsUS7268 =>
    ["Every person who shall have in his custody or possession any goods, wares, merchandise, articles, or objects on which taxes are imposed by law, for the purpose of selling the same in fraud of the internal revenue laws, or with design to avoid payment of the taxes imposed thereon, shall be liable to a penalty of $500 or not less than double the amount of taxes fraudulently attempted to be evaded."]
  -- US:7269
  | .estateMaterialsUS7269 =>
    ["Whoever fails to comply with any duty imposed upon him by section 6018, 6036 (in the case of an executor), or 6075(a), or, having in his possession or control any record, file, or paper, containing or supposed to contain any information concerning the estate of the decedent, or, having in his possession or control any property comprised in the gross estate of the decedent, fails to exhibit the same upon request to the Secretary who desires to examine the same in the performance of his duties under chapter 11 (relating to estate taxes), shall be liable to a penalty of not exceeding $500, to be recovered, with costs of suit, in a civil action in the name of the United States."]
  -- US:7304
  | .fraudulentDrawbackUS7304 =>
    ["Whenever any person fraudulently claims or seeks to obtain an allowance of drawback on goods, wares, or merchandise on which no internal tax shall have been paid, or fraudulently claims any greater allowance of drawback than the tax actually paid, he shall forfeit triple the amount wrongfully or fraudulently claimed or sought to be obtained, or the sum of $500, at the election of the Secretary."]
  -- US:7321
  | .seizureUS7321 =>
    ["Any property subject to forfeiture to the United States under any provision of this title may be seized by the Secretary."]
  -- US:7322
  | .custodyUS7322 =>
    ["Any forfeitable property which may be seized under the provisions of this title may, at the option of the Secretary, be delivered to the United States marshal of the district, and remain in the care and custody and under the control of such marshal, pending disposal thereof as provided by law."]
  -- US:7327
  | .customsReliefUS7327 =>
    ["The provisions of law applicable to the remission or mitigation by the Secretary of forfeitures under the customs laws shall apply to forfeitures incurred or alleged to have been incurred under the internal revenue laws."]
  -- US:7342
  | .entryRefusalsUS7342 =>
    ["Any owner of any building or place, or person having the agency or superintendence of the same, who refuses to admit any officer or employee of the Treasury Department acting under the authority of section 7606 (relating to entry of premises for examination of taxable articles) or refuses to permit him to examine such article or articles, shall, for every such refusal, forfeit $500."]
  -- US:7343
  | .corporatePersonUS7343 =>
    ["The term “person” as used in this chapter includes an officer or employee of a corporation, or a member or employee of a partnership, who as such officer, employee, or member is under a duty to perform the act in respect of which the violation occurs."]
  -- US:7344
  | .revenueOfficerUS7344 =>
    ["All provisions of law imposing fines, penalties, or other punishment for offenses committed by an internal revenue officer or other officer of the Department of the Treasury, or under any agency or office thereof, shall apply to all persons whomsoever, employed, appointed, or acting under the authority of any internal revenue law, or any revenue provision of any law of the United States, when such persons are designated or acting as officers or employees in connection with such law, or are persons having the custody or disposition of any public money."]
  -- US:7404
  | .unpaidEstateUS7404 =>
    ["If the estate tax imposed by chapter 11 is not paid on or before the due date thereof, the Secretary shall proceed to collect the tax under the provisions of general law; or appropriate proceedings in the name of the United States may be commenced in any court of the United States having jurisdiction to subject the property of the decedent to be sold under the judgment or decree of the court. From the proceeds of such sale the amount of the tax, together with the costs and expenses of every description to be allowed by the court, shall be first paid, and the balance shall be deposited according to the order of the court, to be paid under its direction to the person entitled thereto. This section insofar as it applies to the collection of a deficiency shall be subject to the provisions of sections 6213 and 6601."]
  -- US:7406
  | .suitProceedsUS7406 =>
    ["All judgments and moneys recovered or received for taxes, costs, forfeitures, and penalties shall be paid to the Secretary as collections of internal revenue taxes."]
  -- US:7427
  | .preparerProofUS7427 =>
    ["In any proceeding involving the issue of whether or not a tax return preparer has willfully attempted in any manner to understate the liability for tax (within the meaning of section 6694(b)), the burden of proof in respect to such issue shall be upon the Secretary."]
end TaxLaw.SingleDecisionsRecordedCollectionLaw
