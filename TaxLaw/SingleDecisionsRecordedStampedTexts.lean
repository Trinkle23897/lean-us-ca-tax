import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedStampedLaw
open Lean

inductive Code where
  | unpaidCA30005
  | saleCA30006
  | useCA30009
  | personCA30010
  | dealerCA30012
  | unitCA30015
  | basisCA30017
  | importerCA30019
  | presumedCA30109
  | exemptionClaimCA30110
  | supplementCA30125
  | annualCA30126
  | inventoryCA30129
  | amendCA30130
  | trustCA30131_3
  | annualCA30131_5
  | inventoryCA30131_6
  | paymentCA30161
  | machineCA30164
  | alternativeCA30165
  | paidCA30166
  | marginCA30167
  | signatoryCA30169
  | maySuspendCA30170
  | additionCA30171
  | determineCA30173
  | unusedCA30176
  | damagedCA30177
  | exportPeriodCA30178_1
  | exceptionCA30180
  | documentationCA30431
  | documentationCA30432
  | recoverCA30438
  | findingCA30439
  | suitCA30440
  | depositCA30441
  | actionCA30442
  | serveCA30443
  | answerCA30444
  | defaultCA30445
  | hearingCA30446
  | standingCA30447
  | recordsCA30453
  | reportCA30471
  | fraudulentCA30472
  | machineCA30476
  | generalCA30477
  | purchasesCA30478
  | revokeSalesPermitsCA30479
  | limitationCA30481
  | holdUS5311
  | brewerUseUS5411
  | markRequirementUS5412
  | bulkBeerUS5418
  | dealerLabelUS5675
  | individualDutyUS5690
  | drawbackUS5706
  | localRightsUS5734
  | markFraudUS5752
  | domesticSaleBarUS5753
  | hopeTitleCA31000
  | wineRegulationUS5045
  | registerDealerUS5124
  | registrationInfoUS5172
  | dealerReferralUS5182
  | termsCA32002
  | definedTaxCA32004
  | passingThroughCA32051
  | externalCA43002
  | agencyCA43010_1
  | agencyCA43010
  | directorCA43011_1
  | directorCA43011
  | registerCA43101
  | omissionsCA43602
  | ordinaryCA43605
  | felonyCA43606
  | definitionCA43801
  | meaningCA44002
  | registerCA44004
  | insteadCA44006
  | externalCA45002
  | solidCA45051
  | registerCA45101
  | omissionsCA45951
  | ordinaryCA45954
  | felonyCA45955
  | prosecuteCA45956
  | proprietaryCA45982
  | includedCA55002
  | refusalCA55361
  | residualCA55364
  | periodCA55365
  | previousCA46005
  | bargeCA46007
  | barrelsCA46008
  | crudeCA46010
  | subjectCA46013
  | terminalCA46017
  | personsCA46020
  | productCA46021
  | pipelineCA46022
  | refineryCA46023
  | shipmentCA46025
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .unpaidCA30005 => "30005"
  | .saleCA30006 => "30006"
  | .useCA30009 => "30009"
  | .personCA30010 => "30010"
  | .dealerCA30012 => "30012"
  | .unitCA30015 => "30015"
  | .basisCA30017 => "30017"
  | .importerCA30019 => "30019"
  | .presumedCA30109 => "30109"
  | .exemptionClaimCA30110 => "30110"
  | .supplementCA30125 => "30125"
  | .annualCA30126 => "30126"
  | .inventoryCA30129 => "30129"
  | .amendCA30130 => "30130"
  | .trustCA30131_3 => "30131.3"
  | .annualCA30131_5 => "30131.5"
  | .inventoryCA30131_6 => "30131.6"
  | .paymentCA30161 => "30161"
  | .machineCA30164 => "30164"
  | .alternativeCA30165 => "30165"
  | .paidCA30166 => "30166"
  | .marginCA30167 => "30167"
  | .signatoryCA30169 => "30169"
  | .maySuspendCA30170 => "30170"
  | .additionCA30171 => "30171"
  | .determineCA30173 => "30173"
  | .unusedCA30176 => "30176"
  | .damagedCA30177 => "30177"
  | .exportPeriodCA30178_1 => "30178.1"
  | .exceptionCA30180 => "30180"
  | .documentationCA30431 => "30431"
  | .documentationCA30432 => "30432"
  | .recoverCA30438 => "30438"
  | .findingCA30439 => "30439"
  | .suitCA30440 => "30440"
  | .depositCA30441 => "30441"
  | .actionCA30442 => "30442"
  | .serveCA30443 => "30443"
  | .answerCA30444 => "30444"
  | .defaultCA30445 => "30445"
  | .hearingCA30446 => "30446"
  | .standingCA30447 => "30447"
  | .recordsCA30453 => "30453"
  | .reportCA30471 => "30471"
  | .fraudulentCA30472 => "30472"
  | .machineCA30476 => "30476"
  | .generalCA30477 => "30477"
  | .purchasesCA30478 => "30478"
  | .revokeSalesPermitsCA30479 => "30479"
  | .limitationCA30481 => "30481"
  | .holdUS5311 => "US:5311"
  | .brewerUseUS5411 => "US:5411"
  | .markRequirementUS5412 => "US:5412"
  | .bulkBeerUS5418 => "US:5418"
  | .dealerLabelUS5675 => "US:5675"
  | .individualDutyUS5690 => "US:5690"
  | .drawbackUS5706 => "US:5706"
  | .localRightsUS5734 => "US:5734"
  | .markFraudUS5752 => "US:5752"
  | .domesticSaleBarUS5753 => "US:5753"
  | .hopeTitleCA31000 => "31000"
  | .wineRegulationUS5045 => "US:5045"
  | .registerDealerUS5124 => "US:5124"
  | .registrationInfoUS5172 => "US:5172"
  | .dealerReferralUS5182 => "US:5182"
  | .termsCA32002 => "32002"
  | .definedTaxCA32004 => "32004"
  | .passingThroughCA32051 => "32051"
  | .externalCA43002 => "43002"
  | .agencyCA43010_1 => "43010.1"
  | .agencyCA43010 => "43010"
  | .directorCA43011_1 => "43011.1"
  | .directorCA43011 => "43011"
  | .registerCA43101 => "43101"
  | .omissionsCA43602 => "43602"
  | .ordinaryCA43605 => "43605"
  | .felonyCA43606 => "43606"
  | .definitionCA43801 => "43801"
  | .meaningCA44002 => "44002"
  | .registerCA44004 => "44004"
  | .insteadCA44006 => "44006"
  | .externalCA45002 => "45002"
  | .solidCA45051 => "45051"
  | .registerCA45101 => "45101"
  | .omissionsCA45951 => "45951"
  | .ordinaryCA45954 => "45954"
  | .felonyCA45955 => "45955"
  | .prosecuteCA45956 => "45956"
  | .proprietaryCA45982 => "45982"
  | .includedCA55002 => "55002"
  | .refusalCA55361 => "55361"
  | .residualCA55364 => "55364"
  | .periodCA55365 => "55365"
  | .previousCA46005 => "46005"
  | .bargeCA46007 => "46007"
  | .barrelsCA46008 => "46008"
  | .crudeCA46010 => "46010"
  | .subjectCA46013 => "46013"
  | .terminalCA46017 => "46017"
  | .personsCA46020 => "46020"
  | .productCA46021 => "46021"
  | .pipelineCA46022 => "46022"
  | .refineryCA46023 => "46023"
  | .shipmentCA46025 => "46025"

def Code.words : Code → List String
  -- CA:30005@RTC30005.19591040
  | .unpaidCA30005 =>
    ["“Untaxed cigarette” means any cigarette which has not yet been distributed in such manner as to result in a tax liability under this part."]
  -- CA:30006@RTC30006.19591040
  | .saleCA30006 =>
    ["“Sale” includes any transfer of title or possession for a consideration, exchange or barter, in any manner or by any means whatever."]
  -- CA:30009@RTC30009.19984204
  | .useCA30009 =>
    ["“Use or consumption” includes the exercise of any right or power over cigarettes or tobacco products incident to the ownership thereof, other than the sale of the cigarettes or tobacco products or the keeping or retention thereof by a licensed distributor for the purpose of sale."]
  -- CA:30010@RTC30010.1994120070
  | .personCA30010 =>
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, trustee, syndicate, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit."]
  -- CA:30012@RTC30012.19896346
  | .dealerCA30012 =>
    ["“Dealer” includes every person, other than one holding a distributor’s or wholesaler’s license, who engages in this state in the sale of cigarettes or tobacco products."]
  -- CA:30015@RTC30015.1967963
  | .unitCA30015 =>
    ["“Package” means the indivdual packet, box or other container in which retail sales of cigarettes are normally made or intended to be made. “Package” does not include such containers as cartons, cases, bales or boxes which contain smaller packaging units of cigarettes."]
  -- CA:30017@RTC30017.19896347
  | .basisCA30017 =>
    ["“Wholesale cost” means the cost of tobacco products to the distributor prior to any discounts or trade allowances."]
  -- CA:30019@RTC30019.200650114
  | .importerCA30019 =>
    ["“Importer” means any purchaser for resale in the United States of cigarettes or tobacco products manufactured outside of the United States for the purpose of making a first sale or distribution within the United States."]
  -- CA:30109@RTC30109.198963416
  | .presumedCA30109 =>
    ["Unless the contrary is established, it shall be presumed that all cigarettes or tobacco products acquired by a distributor are untaxed cigarettes or tobacco products, and that all cigarettes or tobacco products manufactured in this state or transported to this state, and no longer in the possession of the distributor, have been distributed."]
  -- CA:30110@RTC30110.19591040
  | .exemptionClaimCA30110 =>
    ["Any claim for exemption from tax under this part shall be made to the board in such manner as the board shall prescribe."]
  -- CA:30125@RTC30125.19941364
  | .supplementCA30125 =>
    ["Funds expended pursuant to this article shall be used only for the purposes expressed in this article and shall be used to supplement existing levels of service and not to fund existing levels of service. The fund and accounts in the fund may be used for loans to the General Fund as provided in Sections 16310 and 16381 of the Government Code. The loans shall be repaid with interest from the General Fund at the Pooled Money Investment Account rate."]
  -- CA:30126@RTC30126.1988
  | .annualCA30126 =>
    ["The annual determination required of the State Board of Equalization pursuant to subdivision (b) of Section 30123 shall be made based on the wholesale cost of tobacco products as of March 1, and shall be effective during the state’s next fiscal year."]
  -- CA:30129@RTC30129.1988
  | .inventoryCA30129 =>
    ["The tax imposed by Section 30123 shall be imposed on every cigarette and tobacco product in the possession or under the control of every dealer and distributor on and after 12:01 a.m. on January 1, 1989, pursuant to rules and regulations promulgated by the State Board of Equalization."]
  -- CA:30130@RTC30130.1988
  | .amendCA30130 =>
    ["This article may be amended only by vote of four-fifths of the membership of both houses of the Legislature. All amendments to this article must be consistent with its purposes."]
  -- CA:30131.3@RTC30131.3.19991269
  | .trustCA30131_3 =>
    ["Except for payments of refunds made pursuant to Article 1 (commencing with Section 30361) of Chapter 6, reimbursement of the State Board of Equalization for expenses incurred in the administration and collection of the taxes imposed by Section 30131.2, and transfers of funds in accordance with subdivision (c) of Section 130105 of the Health and Safety Code, all moneys raised pursuant to the taxes imposed by Section 30131.2 shall be deposited in the California Children and Families Trust Fund and are continuously appropriated for the exclusive purpose of the California Children and Families Program established by Division 108 (commencing with Section 130100) of the Health and Safety Code."]
  -- CA:30131.5@RTC30131.5.1998
  | .annualCA30131_5 =>
    ["The annual determination required of the State Board of Equalization pursuant to subdivision (b) of Section 30131.2 shall be made based on the wholesale cost of tobacco products as of March 1, and shall be effective during the state’s next fiscal year."]
  -- CA:30131.6@RTC30131.6.1998
  | .inventoryCA30131_6 =>
    ["The taxes imposed by Section 30131.2 shall be imposed on every cigarette and on tobacco products in the possession or under the control of every dealer and distributor on and after 12:01 a.m. on January 1, 1999, pursuant to rules and regulations promulgated by the State Board of Equalization."]
  -- CA:30161@RTC30161.1961884
  | .paymentCA30161 =>
    ["Except for the use or consumption of cigarettes by other than a licensed distributor, and as may be authorized under the provisions of Section 30165, the tax imposed by this part with respect to distributions of cigarettes shall be paid by distributors through the use of stamps or meter impressions. The board shall furnish stamps for sale and provide for the sale of meter register settings for metering machines approved by the board."]
  -- CA:30164@RTC30164.1961884
  | .machineCA30164 =>
    ["A metering machine may be used and a meter may be stored, transferred, transported, repaired, opened, set or used only in accordance with rules and regulations prescribed by the board. Meters, meter register settings, or unaffixed stamps shall not be sold, exchanged or in any manner transferred by a distributor to another person without prior written approval of the board."]
  -- CA:30165@RTC30165.1961884
  | .alternativeCA30165 =>
    ["The board by regulation may provide that the tax imposed by this part with respect to cigarettes shall be paid without the use of stamps or meter impressions in connection with a particular type of transaction."]
  -- CA:30166@RTC30166.20165.4
  | .paidCA30166 =>
    ["Stamps and meter register settings shall be sold to licensed distributors at their denominated values less a discount of 0.85 percent, which shall be capped at the first one dollar ($1.00) in denominated value. Payment for stamps or meter register settings shall be made at the time of purchase, provided that a licensed distributor, subject to the conditions and provisions of this article, may be permitted to defer payments therefor."]
  -- CA:30167@RTC30167.1967963
  | .marginCA30167 =>
    ["A licensed distributor may apply to the board to fix the maximum amount of deferred-payment purchases of stamps and meter register settings which the distributor may have unpaid at any time. Upon receipt of the application and the bond or bonds required pursuant to Section 30142, the board shall fix such amount. The board at any time may designate the sales locations where the distributor may make deferred-payment purchases of stamps and meter register settings and fix the amount of such purchases which the distributor may have unpaid at any one time with respect to purchases made at each of the designated sales locations."]
  -- CA:30169@RTC30169.1961884
  | .signatoryCA30169 =>
    ["A distributor shall authorize in writing those persons who may order purchases of stamps or meter register settings for the account of the distributor at a location where stamps or meter register settings are sold. The authorization shall continue in effect until written notice of revocation of the authority is delivered at the sales location in such manner as may be prescribed by the board."]
  -- CA:30170@RTC30170.1967963
  | .maySuspendCA30170 =>
    ["The board may suspend without prior notice a distributor’s privilege to purchase stamps or meter register settings on the deferred-payment basis or may reduce the amount of permissible deferred-payment purchases fixed for the distributor, if the distributor fails to promptly pay for stamps or meter register settings when payment is due, if the bond or bonds of the distrbutor are canceled, become void, impaired, or unenforceable for any reason, or if in the opinion of the board, collection of any amounts unpaid or due from the distributor under this part are jeopardized."]
  -- CA:30171@RTC30171.1984102030
  | .additionCA30171 =>
    ["Any distributor who fails to pay any amount owing for the purchase of stamps or meter register settings within the time required, shall pay a penalty of 10 percent of the amount due in addition to the amount plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the amount became due and payable until the date of payment."]
  -- CA:30173@RTC30173.1961884
  | .determineCA30173 =>
    ["If a distributor fails to make payment for stamps or meter register settings when payment is due, the board may compute and determine from any available records and information the amount required to be paid, including interest and penalties. One or more determinations may be made of the amount due for one or for more than one purchase. In making a determination the board may offset overpayments with respect to purchases of stamps or meter register settings against underpayments for purchases and interest and penalties on the underpayments. The board shall give the distributor written notice of its determination in the manner provided by Section 30206. Except in the case of fraud, every notice of a determination made under this article shall be given within three years of the due date for payment of the purchase of stamps or a meter register setting."]
  -- CA:30176@RTC30176.1961884
  | .unusedCA30176 =>
    ["The board shall, pursuant to regulations prescribed by it, refund or credit to a distributor the denominated values, less the discount given on their purchase of any unused stamps or meter register settings."]
  -- CA:30177@RTC30177.20014265
  | .damagedCA30177 =>
    ["The board shall, pursuant to regulations prescribed by it, refund or credit to a distributor the denominated values, less the discount given on their purchase, of stamps or meter impressions affixed to packages of cigarettes which have prior to distribution become unfit for use, unsalable or have been destroyed, or which after distribution have become unfit for use or unsalable and have been returned for credit or have been replaced, and the board has proof of that return or destruction."]
  -- CA:30178.1@RTC30178.1.198963421
  | .exportPeriodCA30178_1 =>
    ["Any applications for a refund under Section 30176.1 based upon the exportation of tax-paid tobacco products from this state shall be filed with the board within three months after the close of the calendar month in which the tobacco products are exported."]
  -- CA:30180@RTC30180.20055199
  | .exceptionCA30180 =>
    ["Articles 2 (commencing with Section 30201), 3 (commencing with Section 30221), and 4 (commencing with Section 30241) of Chapter 4 and Sections 30185, 30362, and 30366 do not apply to amounts due or paid with respect to purchases made of stamps or meter register settings. The remedies of the state provided in Chapter 5 (commencing with Section 30301) and the provisions of Chapter 6 (commencing with Section 30361), except for Sections 30362 and 30366, apply to amounts due or paid with respect to purchases made of stamps or meter register settings."]
  -- CA:30431@RTC30431.198963435
  | .documentationCA30431 =>
    ["Any transporter desiring to possess or acquire for transportation or transport upon the highways, roads or streets of this state more than 400 cigarettes which are not contained in packages to which are affixed California cigarette stamps or meter impressions or tobacco products with a value of twenty-five dollars ($25) or more shall obtain a permit from the board authorizing such transporter to possess or acquire for transportation or transport the cigarettes or tobacco products, and he shall have the permit in the transporting vehicle during the period of transportation of the cigarettes or tobacco products. The application for the permit shall be in such form and shall contain such information as may be prescribed by the board. The board may issue a permit for a single load or shipment or for a number of loads or shipments to be transported under specified conditions."]
  -- CA:30432@RTC30432.198963436
  | .documentationCA30432 =>
    ["Each transporter who shall transport or possess or acquire for the purpose of transporting upon the highways, roads or streets of this state more than 400 cigarettes which are not contained in packages to which are affixed California cigarette tax stamps or meter impressions or tobacco products with a value of twenty-five dollars ($25) or more is required to have in the transporting vehicle during the period of transportation invoices, bills of lading or delivery tickets covering the cigarettes or tobacco products being transported which shall show the name and address of the consignor or seller, the name and address of the consignee or purchaser and the quantity and brands of the cigarettes or tobacco products transported."]
  -- CA:30438@RTC30438.1967963
  | .recoverCA30438 =>
    ["Any person owning or claiming any interest in the property may file a verified petition with the board stating his interest in the property and requesting the release or recovery of the property on the ground that the property was erroneously or illegally seized. Any person served personally or by mail under Section 30437 shall file the petition within 20 days from the date of the personal service upon him or the date of the mailing of the notice to him. Any person not served personally or by mail under that section shall file the petition within 20 days from the date of publication of the notice. The failure of any such person to file a timely verified petition shall constitute a bar to his right to any interest in the property, except insofar as the rights of any such person may be established in an action filed by the board under this chapter."]
  -- CA:30439@RTC30439.1967963
  | .findingCA30439 =>
    ["If the board determines that the property was seized erroneously or illegally, it shall order the release of the property. If the board denies the petition for the release or recovery of the property, notice of the denial shall be mailed within five days to the petitioner."]
  -- CA:30440@RTC30440.1967963
  | .suitCA30440 =>
    ["Within 20 days from the date of the mailing of the board’s notice of denial of the petition, the petitioner may file an action against the board in the Superior Court of the County of Sacramento for the release or recovery of the property on the ground that the property was erroneously or illegally seized. The failure of the petitioner to file a timely action shall constitute a bar to his right to any interest in the property, except insofar as the rights of the petitioner may be established in an action filed by the board under this chapter. The court shall determine whether the seizure of the property was in accordance with law and shall enter an appropriate order for the disposition of the property."]
  -- CA:30441@RTC30441.1967963
  | .depositCA30441 =>
    ["Within 20 days after the seizure of property under this chapter, any person owning or claiming an interest in the property may offer to deposit with the board an amount of money equal to the fair market value of the property as determined by the board. If the board is satisfied that the property will not be used, transported or sold in violation of any provision of this part, the board shall accept the deposit and release the property. The money so deposited shall be held by the board in lieu of the seized property and shall be treated in all respects in the same manner as that property."]
  -- CA:30442@RTC30442.1967963
  | .actionCA30442 =>
    ["Notwithstanding any other provisions of this chapter, upon making a seizure of property under Section 30436, the board may at any time prior to the sale or other disposition of the property commence an action to determine the rights of the state to the property. The action shall be commenced in the superior court of the county in which the seizure was made by petitioning the court for a judgment confirming the seizure and forfeiture of the property. The petition shall describe the property, the grounds for seizure and the time and place of the seizure."]
  -- CA:30443@RTC30443.1967963
  | .serveCA30443 =>
    ["Copies of the petition shall be served personally or by registered or certified mail on all persons known by the board to have any right, title or interest in the property seized. Unknown persons, or any known person who cannot be found, having any right, title or interest in the property shall be served by one publication of the petition in the manner prescribed for publication of the notice of seizure and forfeiture under Section 30437."]
  -- CA:30444@RTC30444.1967963
  | .answerCA30444 =>
    ["Any person claiming any right, title or interest in the property may within 20 days after service of the petition upon him file an answer to the petition. The answer shall allege facts to show the interest of the claimant in the property and to establish that the seizure and forfeiture was erroneous or illegal. A copy of the answer shall be served on the board at its office in Sacramento."]
  -- CA:30445@RTC30445.1967963
  | .defaultCA30445 =>
    ["If at the expiration of 20 days after the petition has been personally served, mailed or published there is no answer on file, the court shall within 30 days thereafter receive evidence in support of the seizure and forfeiture and shall, upon being satisfied of the validity thereof, enter judgment confirming the seizure and forfeiture."]
  -- CA:30446@RTC30446.1967963
  | .hearingCA30446 =>
    ["If a timely answer has been filed, the proceeding shall be set for hearing on a day within 30 days after the expiration of the period for filing of an answer. Notice of the hearing shall be given by the clerk of the court to each person filing an answer."]
  -- CA:30447@RTC30447.1967963
  | .standingCA30447 =>
    ["At the time set for the hearing any person having a timely answer on file may offer evidence to establish that the seizure and forfeiture of the property was erroneous or illegal."]
  -- CA:30453@RTC30453.198963438
  | .recordsCA30453 =>
    ["Every distributor and every person dealing in, transporting, or storing cigarettes or tobacco products in this state shall keep such records, receipts, invoices, and other pertinent papers with respect thereto in such form as the board may require."]
  -- CA:30471@RTC30471.200389015
  | .reportCA30471 =>
    ["Any person who fails or refuses to file any report required to be made, or who fails or refuses to furnish a supplemental report or other data required by the board, or who fails or refuses to allow an inspection by the board, pursuant to Section 30435, or who renders a false or fraudulent report is guilty of a misdemeanor and subject to a fine not to exceed one thousand dollars ($1,000) for each offense."]
  -- CA:30472@RTC30472.19591040
  | .fraudulentCA30472 =>
    ["Any person required to make, render, sign, or verify any report who makes any false or fraudulent report with intent to defeat or evade the determination required by law to be made is guilty of a misdemeanor. He shall for each offense be fined not less than three hundred dollars ($300) and not more than five thousand dollars ($5,000), or be imprisoned for not exceeding one year in the county jail, or be subject to both fine and imprisonment, in the discretion of the court."]
  -- CA:30476@RTC30476.1967963
  | .machineCA30476 =>
    ["Any person in possession or control of, or having access to, a cigarette vending machine who knowingly or willfully places for sale in the vending machine, any cigarettes not contained in packages to which are affixed California tax stamps or meter impressions, is guilty of a misdemeanor and upon conviction thereof shall be fined not more than one thousand dollars ($1,000) or be imprisoned for not more than one year in the county jail, or be subject to both fine and imprisonment at the discretion of the court."]
  -- CA:30477@RTC30477.1967963
  | .generalCA30477 =>
    ["Any violation of the provisions of this part, except as otherwise provided, is a misdemeanor and is punishable as such."]
  -- CA:30478@RTC30478.198963442
  | .purchasesCA30478 =>
    ["It shall be a misdemeanor for any retailer, as defined in Section 6015, to knowingly purchase cigarettes or tobacco products for resale from any person except a distributor or wholesaler licensed pursuant to this part."]
  -- CA:30479@RTC30479.19681187
  | .revokeSalesPermitsCA30479 =>
    ["If any retailer, as defined in Part 1 (commencing with Section 6001) of this division, is convicted under any provision of this part and has any previous conviction within a 10-year period under this part, the State Board of Equalization shall revoke all permits issued to such person under the Sales and Use Tax Law for a period of one year."]
  -- CA:30481@RTC30481.200389019
  | .limitationCA30481 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within six years after commission of the offense."]
  -- US:5311
  | .holdUS5311 =>
    ["It shall be lawful for any internal revenue officer to detain any container, containing or supposed to contain, distilled spirits, wines, or beer, when he has reason to believe that the tax imposed by law on such distilled spirits, wines, or beer has not been paid or determined as required by law, or that such container is being removed in violation of law; and every such container may be held by him at a safe place until it shall be determined whether the property so detained is liable by law to be proceeded against for forfeiture; but such summary detention shall not continue in any case longer than 72 hours without process of law or intervention of the officer to whom such detention is to be reported."]
  -- US:5411
  | .brewerUseUS5411 =>
    ["The brewery shall be used under regulations prescribed by the Secretary only for the purpose of producing, packaging, and storing beer, cereal beverages containing less than one-half of 1 percent of alcohol by volume, vitamins, ice, malt, malt sirup, and other byproducts and of soft drinks; for the purpose of processing spent grain, carbon dioxide, and yeast; and for such other purposes as the Secretary by regulation may find will not jeopardize the revenue."]
  -- US:5412
  | .markRequirementUS5412 =>
    ["Beer may be removed from the brewery for consumption or sale only in hogsheads, packages, and similar containers, marked, branded, or labeled in such manner as the Secretary may by regulation require, except that beer may be removed from the brewery pursuant to section 5414 or by pipeline to contiguous distilled spirits plants under section 5222."]
  -- US:5418
  | .bulkBeerUS5418 =>
    ["Beer imported or brought into the United States in bulk containers may, under such regulations as the Secretary may prescribe, be withdrawn from customs custody and transferred in such bulk containers to the premises of a brewery without payment of the internal revenue tax imposed on such beer. The proprietor of a brewery to which such beer is transferred shall become liable for the tax on the beer withdrawn from customs custody under this section upon release of the beer from customs custody, and the importer, or the person bringing such beer into the United States, shall thereupon be relieved of the liability for such tax."]
  -- US:5675
  | .dealerLabelUS5675 =>
    ["Every person other than the owner, or his agent authorized so to do, who intentionally removes or defaces any mark, brand, or label required by section 5412 and regulations issued pursuant thereto shall be liable to a penalty of $50 for each barrel or other container from which such mark, brand, or label is so removed or defaced."]
  -- US:5690
  | .individualDutyUS5690 =>
    ["The term “person”, as used in this subchapter, includes an officer or employee of a corporation or a member or employee of a partnership, who as such officer, employee, or member is under a duty to perform the act in respect of which the violation occurs."]
  -- US:5706
  | .drawbackUS5706 =>
    ["There shall be an allowance of drawback of tax paid on tobacco products and cigarette papers and tubes, when shipped from the United States, in accordance with such regulations and upon the filing of such bond as the Secretary shall prescribe."]
  -- US:5734
  | .localRightsUS5734 =>
    ["The payment of any tax imposed by this subchapter for carrying on any trade or business shall not be held to exempt any person from any penalty or punishment provided by the laws of any State for carrying on such trade or business within such State, or in any manner to authorize the commencement or continuance of such trade or business contrary to the laws of such State or in places prohibited by municipal law; nor shall the payment of any such tax be held to prohibit any State from placing a duty or tax on the same trade or business, for State or other purposes."]
  -- US:5752
  | .markFraudUS5752 =>
    ["No person shall, with intent to defraud the United States, destroy, obliterate, or detach any mark, label, or notice prescribed or authorized, by this chapter or regulations thereunder, to appear on, or be affixed to, any package of tobacco products or cigarette papers or tubes, before such package is emptied."]
  -- US:5753
  | .domesticSaleBarUS5753 =>
    ["If it appears that any forfeited, condemned, or abandoned tobacco products, or cigarette papers and tubes, when offered for sale, will not bring a price equal to the tax due and payable thereon, and the expenses incident to the sale thereof, such articles shall not be sold for consumption in the United States but shall be disposed of in accordance with such regulations as the Secretary shall prescribe."]
  -- CA:31000@RTC31000.20214893
  | .hopeTitleCA31000 =>
    ["This article shall be known, and may be cited, as the “Healthy Outcomes and Prevention Education (HOPE) Act.”"]
  -- US:5045
  | .wineRegulationUS5045 =>
    ["For provisions relating to the establishment and operation of wineries, see subchapter F, and for penalties pertaining to wine, see subchapter J."]
  -- US:5124
  | .registerDealerUS5124 =>
    ["Every dealer who is subject to the recordkeeping requirements under section 5121 or 5122 shall register with the Secretary such dealer’s name or style, place of residence, trade or business, and the place where such trade or business is to be carried on. In the case of a firm or company, the names of the several persons constituting the same, and the places of residence, shall be so registered."]
  -- US:5172
  | .registrationInfoUS5172 =>
    ["The application for registration required by section 5171(c) shall, in such manner and form as the Secretary may by regulations prescribe, identify the applicant and persons interested in the business (or businesses) covered by the application, show the nature, location and extent of the premises, show the specific type or types of operations to be conducted on such premises, and show any other information which the Secretary may by regulations require for the purpose of carrying out the provisions of this chapter."]
  -- US:5182
  | .dealerReferralUS5182 =>
    ["For provisions requiring recordkeeping by wholesale liquor dealers, see section 5121, and by retail liquor dealers, see section 5122."]
  -- CA:32002@RTC32002.1982454170
  | .termsCA32002 =>
    ["Unless the context otherwise requires, the definitions set forth in this chapter and those in Chapter 1 (commencing with Section 23000) of Division 9 of the Business and Professions Code govern the construction of this part."]
  -- CA:32004@RTC32004.1982454171
  | .definedTaxCA32004 =>
    ["“Tax,” as used in this part, except in Chapters 4 (commencing with Section 32151) and 5 (commencing with Section 32201), means the excise tax imposed by this part on beer or wine or on distilled spirits."]
  -- CA:32051@RTC32051.19551842
  | .passingThroughCA32051 =>
    ["Alcoholic beverages in continuous transit through this State are exempt from the provisions of this part only while in continuous transit through this State in the possession or custody of common carriers. The board may require affidavits of any person on forms prescribed by the board and may require any such shipments to be checked in and checked out at the boundaries of the State. Any person refusing to make the affidavits required or refusing to check in or check out the alcoholic beverages is guilty of a misdemeanor."]
  -- CA:43002@RTC43002.2022258123
  | .externalCA43002 =>
    ["The collection and administration of the fees and taxes imposed by Chapter 6.5 (commencing with Section 25100) of Division 20 of, and Part 2 (commencing with Section 78000) of Division 45 of, the Health and Safety Code, respectively, shall be governed by the definitions in those provisions, unless expressly superseded by the definitions contained in this part."]
  -- CA:43010.1@RTC43010.1.199994138
  | .agencyCA43010_1 =>
    ["Notwithstanding Section 43010, for purposes of the fees administered under Sections 43056 and 43057, “department” means the State Department of Health Services."]
  -- CA:43010@RTC43010.199285218
  | .agencyCA43010 =>
    ["“Department” means the Department of Toxic Substances Control."]
  -- CA:43011.1@RTC43011.1.199994139
  | .directorCA43011_1 =>
    ["Notwithstanding Section 43011, for purposes of the fees administered under Sections 43056 and 43057, “director” means the State Director of Health Services."]
  -- CA:43011@RTC43011.199285220
  | .directorCA43011 =>
    ["“Director” means the Director of Toxic Substances Control."]
  -- CA:43101@RTC43101.20247248
  | .registerCA43101 =>
    ["Every person, as defined in Section 25118 of the Health and Safety Code, who is subject to the fees specified in Section 105190 of the Health and Safety Code or imposed pursuant to Section 25205.2, 25205.5, or 25205.6 of, or described in Section 25205.25 of, the Health and Safety Code shall register with the California Department of Tax and Fee Administration on forms provided by the California Department of Tax and Fee Administration."]
  -- CA:43602@RTC43602.198249643
  | .omissionsCA43602 =>
    ["Any person who refuses to furnish any return or report required to be made, or who refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor and subject to a fine in an amount not to exceed five hundred dollars ($500) for each offense."]
  -- CA:43605@RTC43605.19817563
  | .ordinaryCA43605 =>
    ["Every person convicted for a violation of any of the provisions of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of not more than five hundred dollars ($500) or by imprisonment in the county jail for not more than six months, or by both such fine and imprisonment."]
  -- CA:43606@RTC43606.201115584
  | .felonyCA43606 =>
    ["Every person convicted of a felony for a violation of any of the provisions of this part for which another punishment is not specifically provided for in this part shall be punished by a fine of not more than five thousand dollars ($5,000), by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment."]
  -- CA:43801@RTC43801.199412239
  | .definitionCA43801 =>
    ["The collection and administration of the fee imposed by Article 10 (commencing with Section 7710) of Chapter 1 of Division 4 of the Public Utilities Code shall be governed by the definitions specified in Section 7710 of the Public Utilities Code, unless expressly superseded by the definitions contained in this part or Part 30 (commencing with Section 55001) of Division 2 of this code."]
  -- CA:44002@RTC44002.20001101
  | .meaningCA44002 =>
    ["The collection and administration of the fee imposed by Chapter 4 (commencing with Section 71215) of Division 36 of the Public Resources Code shall be governed by the definitions specified in Section 71200 of the Public Resources Code, unless expressly superseded by the definitions contained in this part or Part 30 (commencing with Section 55001) of Division 2."]
  -- CA:44004@RTC44004.2021432158
  | .registerCA44004 =>
    ["Every person, as defined in Section 55002, who is subject to the fees imposed by Chapter 4 (commencing with Section 71215) of Division 36 of the Public Resources Code shall register with the department on forms or in a manner provided by the department."]
  -- CA:44006@RTC44006.2021432160
  | .insteadCA44006 =>
    ["In order to facilitate the administration of this part and in lieu of issuing an assessment for the fee, the department may authorize the feepayer to file a return for a monthly, quarterly, or other period set by the department. The return shall identify each vessel voyage and each port of call in California for which a ballast water report is required to be filed with the State Lands Commission, pursuant to Section 71205 of the Public Resources Code, during the period covered by the return. If the department authorizes the filing of a return, the fees must be paid to the department by the end of the calendar month following the end of the return reporting period."]
  -- CA:45002@RTC45002.199365643
  | .externalCA45002 =>
    ["The collection and administration of the fee imposed pursuant to Section 48000 of the Public Resources Code shall be governed by the definitions contained in Chapter 2 (commencing with Section 40100) of Part 1 of Division 30 of the Public Resources Code, unless expressly superseded by the definitions contained in this part."]
  -- CA:45051@RTC45051.199365646
  | .solidCA45051 =>
    ["The fee imposed pursuant to Section 48000 of the Public Resources Code shall be administered and collected by the board in accordance with this part."]
  -- CA:45101@RTC45101.199365648
  | .registerCA45101 =>
    ["Every person who operates a solid waste landfill required to have a solid waste facilities permit pursuant to Chapter 3 (commencing with Section 44001) of Part 4 of the Public Resources Code shall register with the board."]
  -- CA:45951@RTC45951.198713196
  | .omissionsCA45951 =>
    ["Any person who refuses to furnish any return or report required to be made, or who refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor and subject to a fine not to exceed five hundred dollars ($500) for each offense."]
  -- CA:45954@RTC45954.198713196
  | .ordinaryCA45954 =>
    ["Every person convicted for a violation of any provision of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of not more than five hundred dollars ($500), by imprisonment in the county jail for not more than six months, or by both."]
  -- CA:45955@RTC45955.201115586
  | .felonyCA45955 =>
    ["Every person convicted of a felony for a violation of any provision of this part for which another punishment is not specifically provided for in this part shall be punished by a fine of not more than five thousand dollars ($5,000), by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment."]
  -- CA:45956@RTC45956.198713196
  | .prosecuteCA45956 =>
    ["Any prosecution for violation of any provision of this part shall be instituted within three years after the commission of the offense."]
  -- CA:45982@RTC45982.201065427
  | .proprietaryCA45982 =>
    ["Neither the Department of Resources Recycling and Recovery, nor any person having an administrative duty under Part 9 (commencing with Section 15600) of Division 3 of Title 2 of the Government Code shall disclose the business affairs, operations, or any other proprietary information pertaining to a fee payer, except a fee payer which is a public agency, which was submitted to the board in a report or return required by this part, or permit any report or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person not expressly authorized by Section 45981 or this section. However, the Governor may, by general or special order, authorize examination of the records maintained by the board under this part by other state officers, by officers of another state, by the federal government if a reciprocal arrangement exists, or by any other person. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public."]
  -- CA:55002@RTC55002.1994120077
  | .includedCA55002 =>
    ["“Person” means an individual, trust firm, joint stock company, business concern, corporation, including, but not limited to, a government corporation, partnership, limited liability company, and association. “Person” also includes any city, county, city and county, district, commission, the state or any department, agency, or political subdivision thereof, any interstate body, and the United States and its agencies and instrumentalities to the extent permitted by law."]
  -- CA:55361@RTC55361.19924071
  | .refusalCA55361 =>
    ["Any person who refuses to furnish any return or report required to be made, or who refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor and subject to a fine not to exceed five hundred dollars ($500) for each offense."]
  -- CA:55364@RTC55364.19924071
  | .residualCA55364 =>
    ["Every person convicted for a violation of any provision of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of not more than five hundred dollars ($500), by imprisonment in the county jail for not more than six months, or by both."]
  -- CA:55365@RTC55365.19924071
  | .periodCA55365 =>
    ["Any prosecution for violation of any provision of this part shall be instituted within three years after the commission of the offense."]
  -- CA:46005@RTC46005.19913006
  | .previousCA46005 =>
    ["Any action or proceeding commenced before this part takes effect, or any right accrued, is not affected by this part, but all procedures taken shall conform to the provisions on this part as far as possible."]
  -- CA:46007@RTC46007.202111584
  | .bargeCA46007 =>
    ["“Barge” means a vessel carrying oil, petroleum products, or renewable fuel in commercial quantities as cargo but are not equipped with a means of self-propulsion."]
  -- CA:46008@RTC46008.202111585
  | .barrelsCA46008 =>
    ["“Barrel” means 42 gallons of crude oil, petroleum products, or renewable fuel."]
  -- CA:46010@RTC46010.201435162
  | .crudeCA46010 =>
    ["“Crude oil” means petroleum in an unrefined or natural state, including condensate and natural gasoline, and including substances that enhance, cut, thin, or reduce viscosity."]
  -- CA:46013@RTC46013.201435165
  | .subjectCA46013 =>
    ["“Feepayer” means any person liable for the payment of a fee imposed by either Section 8670.40 or 8670.48 of the Government Code."]
  -- CA:46017@RTC46017.202111587
  | .terminalCA46017 =>
    ["“Marine terminal” means any facility used for transferring crude oil, petroleum products, or renewable fuel to or from tankers or barges. For purposes of this part, a marine terminal includes all piping not integrally connected to a tank facility as defined in subdivision (n) of Section 25270.2 of the Health and Safety Code."]
  -- CA:46020@RTC46020.1994120076
  | .personsCA46020 =>
    ["“Person” means any individual, trust, firm, joint stock company, or corporation, including, but not limited to, a government corporation, partnership, limited liability company, and association. “Person” also includes any city, county, city and county, district, and the state or any department or agency thereof, and the federal government, or any department or agency thereof, to the extent permitted by law."]
  -- CA:46021@RTC46021.202111588
  | .productCA46021 =>
    ["“Petroleum products” means any liquid hydrocarbon at atmospheric temperature and pressure that is the product of the fractionation, distillation, or other refining or processing of crude oil and that is used as, useable as, or may be refined as, a fuel or fuel blendstock, including, but not limited to, gasoline, diesel fuel, aviation fuel, bunker fuel, and renewable fuels containing more than 5 percent of petroleum products."]
  -- CA:46022@RTC46022.19913006
  | .pipelineCA46022 =>
    ["“Pipeline” means any pipeline used at any time to transport crude oil or petroleum products."]
  -- CA:46023@RTC46023.202111589
  | .refineryCA46023 =>
    ["“Refinery” means a facility that refines crude oil, including condensate and natural gasoline, into petroleum products, lubricating oils, coke, or asphalt, and that may blend nonpetroleum products with the refined products either in the refinery or as the petroleum products are shipped from the refinery or from adjacent storage facilities."]
  -- CA:46025@RTC46025.202111591
  | .shipmentCA46025 =>
    ["“Ship,” “shipment,” or “shipped” means any physical transfer of renewable fuel from a renewable fuel production facility. However, renewable fuel is not shipped when it evaporates or is otherwise lost or destroyed."]
end TaxLaw.SingleDecisionsRecordedStampedLaw
