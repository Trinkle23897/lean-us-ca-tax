import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedTransportFrom11315Law
open Lean

inductive Code where
  | escapeCA11315
  | effectiveCA11318
  | interestPeriodCA11319
  | informCA11336
  | closedPortionCA11342
  | immediateCA11351
  | emergencyNoticeCA11352
  | securityCA11353
  | lateCA11354
  | booksCA11652
  | railRecordsCA11653
  | requestCA11654
  | refundCA11702
  | meaningCA38102
  | areaCA38103_1
  | treesCA38103
  | personsCA38106
  | certifyCA38203
  | registerCA38351
  | booksCA38703
  | examineCA38704
  | protectedCA38705
  | assessorCA38706
  | omittedCA38801
  | fraudCA38802
  | preclusionCA38805
  | remitCA38901
  | spendingCA38908
  | personsCA40004
  | saleCA40007
  | consumptionCA40008
  | consumerCA40009
  | noticeCA40020
  | debtCA40021
  | registersCA40172
  | readingsCA40173
  | examCA40174
  | supplementCA40175
  | reportsCA40186
  | evidenceCA40191
  | productionCA60003_1
  | terminalClassCA60003
  | refineryClassCA60004
  | approvedCA60005
  | mechanismCA60006
  | removedCA60007
  | fuelPersonCA60008
  | operatorCA60009
  | positionCA60010
  | operatorCA60011
  | blenderCA60012
  | roadCA60016
  | tankCA60018
  | vehicleCA60019
  | entryQtyCA60021
  | gallonCA60025
  | poweredHighwayCA60026
  | highwayCA60027
  | dyedCA60031
  | undyedCA60032
  | ultimateSellerCA60036
  | ultimateBuyerCA60037
  | railOperatorCA60041
  | poweredTrainCA60042
  | retailerCA60044
  | operatorCA60047_1
  | taxPaidCA60048_1
  | vesselOperatorCA60049_1
  | vesselClassCA60049
  | atRackCA60051
  | permitCA60106_1
  | trainVendorCA60106
  | governmentCA60108
  | contextCA60110
  | vendorCA60114
  | priorLicenseCA60120
  | nontransferableCA60121
  | useIftaCA60130
  | nontransferableCA60133
  | carrierCA60135
  | nontransferableCA60143
  | governmentPermitCA60146
  | historyCA60153
  | nontransferableCA60163
  | serviceCA60173
  | permitCauseCA60180
  | showCauseCA60182
  | opportunityCA60183
  | remainingStockCA60184
  | restorePermitCA60185
  | revokedCA60186
  | listAgentsCA60190
  | personnelCA60602
  | receiptsCA60604
  | booksCA60606
  | transferWithScheduleCA60651
  | costsCA60654
  | crossingCA60703
  | refundClaimCA60704
  | generalCA60706
  | aircraftCA7303
  | alcoholCA7304
  | approvedCA7305
  | aviationCA7306
  | blendedCA7307
  | blenderCA7308
  | entryQtyCA7312
  | finishedCA7313
  | tankCA7314
  | gallonCA7315
  | gasolineClassCA7316
  | componentCA7317
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .escapeCA11315 => "11315"
  | .effectiveCA11318 => "11318"
  | .interestPeriodCA11319 => "11319"
  | .informCA11336 => "11336"
  | .closedPortionCA11342 => "11342"
  | .immediateCA11351 => "11351"
  | .emergencyNoticeCA11352 => "11352"
  | .securityCA11353 => "11353"
  | .lateCA11354 => "11354"
  | .booksCA11652 => "11652"
  | .railRecordsCA11653 => "11653"
  | .requestCA11654 => "11654"
  | .refundCA11702 => "11702"
  | .meaningCA38102 => "38102"
  | .areaCA38103_1 => "38103.1"
  | .treesCA38103 => "38103"
  | .personsCA38106 => "38106"
  | .certifyCA38203 => "38203"
  | .registerCA38351 => "38351"
  | .booksCA38703 => "38703"
  | .examineCA38704 => "38704"
  | .protectedCA38705 => "38705"
  | .assessorCA38706 => "38706"
  | .omittedCA38801 => "38801"
  | .fraudCA38802 => "38802"
  | .preclusionCA38805 => "38805"
  | .remitCA38901 => "38901"
  | .spendingCA38908 => "38908"
  | .personsCA40004 => "40004"
  | .saleCA40007 => "40007"
  | .consumptionCA40008 => "40008"
  | .consumerCA40009 => "40009"
  | .noticeCA40020 => "40020"
  | .debtCA40021 => "40021"
  | .registersCA40172 => "40172"
  | .readingsCA40173 => "40173"
  | .examCA40174 => "40174"
  | .supplementCA40175 => "40175"
  | .reportsCA40186 => "40186"
  | .evidenceCA40191 => "40191"
  | .productionCA60003_1 => "60003.1"
  | .terminalClassCA60003 => "60003"
  | .refineryClassCA60004 => "60004"
  | .approvedCA60005 => "60005"
  | .mechanismCA60006 => "60006"
  | .removedCA60007 => "60007"
  | .fuelPersonCA60008 => "60008"
  | .operatorCA60009 => "60009"
  | .positionCA60010 => "60010"
  | .operatorCA60011 => "60011"
  | .blenderCA60012 => "60012"
  | .roadCA60016 => "60016"
  | .tankCA60018 => "60018"
  | .vehicleCA60019 => "60019"
  | .entryQtyCA60021 => "60021"
  | .gallonCA60025 => "60025"
  | .poweredHighwayCA60026 => "60026"
  | .highwayCA60027 => "60027"
  | .dyedCA60031 => "60031"
  | .undyedCA60032 => "60032"
  | .ultimateSellerCA60036 => "60036"
  | .ultimateBuyerCA60037 => "60037"
  | .railOperatorCA60041 => "60041"
  | .poweredTrainCA60042 => "60042"
  | .retailerCA60044 => "60044"
  | .operatorCA60047_1 => "60047.1"
  | .taxPaidCA60048_1 => "60048.1"
  | .vesselOperatorCA60049_1 => "60049.1"
  | .vesselClassCA60049 => "60049"
  | .atRackCA60051 => "60051"
  | .permitCA60106_1 => "60106.1"
  | .trainVendorCA60106 => "60106"
  | .governmentCA60108 => "60108"
  | .contextCA60110 => "60110"
  | .vendorCA60114 => "60114"
  | .priorLicenseCA60120 => "60120"
  | .nontransferableCA60121 => "60121"
  | .useIftaCA60130 => "60130"
  | .nontransferableCA60133 => "60133"
  | .carrierCA60135 => "60135"
  | .nontransferableCA60143 => "60143"
  | .governmentPermitCA60146 => "60146"
  | .historyCA60153 => "60153"
  | .nontransferableCA60163 => "60163"
  | .serviceCA60173 => "60173"
  | .permitCauseCA60180 => "60180"
  | .showCauseCA60182 => "60182"
  | .opportunityCA60183 => "60183"
  | .remainingStockCA60184 => "60184"
  | .restorePermitCA60185 => "60185"
  | .revokedCA60186 => "60186"
  | .listAgentsCA60190 => "60190"
  | .personnelCA60602 => "60602"
  | .receiptsCA60604 => "60604"
  | .booksCA60606 => "60606"
  | .transferWithScheduleCA60651 => "60651"
  | .costsCA60654 => "60654"
  | .crossingCA60703 => "60703"
  | .refundClaimCA60704 => "60704"
  | .generalCA60706 => "60706"
  | .aircraftCA7303 => "7303"
  | .alcoholCA7304 => "7304"
  | .approvedCA7305 => "7305"
  | .aviationCA7306 => "7306"
  | .blendedCA7307 => "7307"
  | .blenderCA7308 => "7308"
  | .entryQtyCA7312 => "7312"
  | .finishedCA7313 => "7313"
  | .tankCA7314 => "7314"
  | .gallonCA7315 => "7315"
  | .gasolineClassCA7316 => "7316"
  | .componentCA7317 => "7317"

def Code.words : Code → List String
  -- CA:11315@RTC11315.197454
  | .escapeCA11315 =>
    ["If any property required to be assessed for any year wholly escapes assessment or escapes assessment in part due to the board’s underassessing the property because of failure of the taxpayer to report the property accurately, the board shall immediately assess or reassess the property upon the discovery of the escape."]
  -- CA:11318@RTC11318.197454
  | .effectiveCA11318 =>
    ["Except in the case of a taxpayer fraudulently or willfully attempting to evade the tax, any escape assessment shall be made and the taxpayer notified thereof within four years after August 1 of the year in which the property escaped assessment. No escape assessment shall be effective until the assessee has been notified personally or by United States mail at his address as contained in the official records of the board. Receipt by the assessee of a tax bill based on such assessment shall suffice as such notice."]
  -- CA:11319@RTC11319.1996108737
  | .interestPeriodCA11319 =>
    ["If any assessment made pursuant to this article results in a tax that is paid after December 10 of the year to which the assessment relates, the tax shall bear interest at the adjusted annual rate established pursuant to Section 19521 from December 10 of the year in which the assessment should have been made to the date the assessment is added to the board roll; provided, however, that no addition shall be made whenever the escape was due to an error, other than an erroneous opinion of value, on the part of the board."]
  -- CA:11336@RTC11336.200526414
  | .informCA11336 =>
    ["On or before August 1 the board shall complete the assessment of all property required to be assessed and shall notify the assessees thereof. This notice shall include an announcement of the statutory period during which, and the place at which, a petition for reassessment may be filed."]
  -- CA:11342@RTC11342.198467840
  | .closedPortionCA11342 =>
    ["A petitioner may request the board to close to the public a portion of the hearing by filing a declaration under penalty of perjury that evidence is to be presented which relates to trade secrets, the disclosure of which will be detrimental to the business interests of the owner of the trade secrets. If the board grants the request, only evidence relating to the trade secrets may be presented during the time the hearing is closed."]
  -- CA:11351@RTC11351.197454
  | .immediateCA11351 =>
    ["If at any time after the lien date the board believes that the collection of all or part of the tax imposed by this part will be jeopardized by delay, it shall immediately determine the assessed value of the property and the tax rate to be applied. From these it shall compute the amount of tax together with any interest and penalties. The amount so determined shall be due and payable upon service of a notice of assessment upon the person assessed and shall be final 10 days after service unless the person assessed within such 10-day period petitions for reassessment."]
  -- CA:11352@RTC11352.197454
  | .emergencyNoticeCA11352 =>
    ["The notice of assessment shall be inscribed “jeopardy assessment” and shall be served upon the assessee in the manner prescribed in Section 11312. It shall contain in addition to the information prescribed in Section 11404 notice that the tax, interest, and penalties are due and payable at the time of service and will be delinquent 10 days thereafter unless they are paid or a petition for reassessment is filed."]
  -- CA:11353@RTC11353.197454
  | .securityCA11353 =>
    ["The person against whom a jeopardy assessment is made may file a petition for reassessment with the board within 10 days of service upon him of the notice of assessment. At the time of filing the petition the person shall deposit with the board such security as the board may deem necessary to insure payment of the amount due."]
  -- CA:11354@RTC11354.1996108738
  | .lateCA11354 =>
    ["A jeopardy assessment is delinquent at the time it becomes final, and if unpaid at this time, a penalty of 10 percent of the tax shall be added thereto, plus interest on the amount of tax at the adjusted annual rate established pursuant to Section 19521 from the date on which the tax becomes due and payable until the date of payment."]
  -- CA:11652@RTC11652.19781209
  | .booksCA11652 =>
    ["Every person whose property is subject to tax under this part shall keep such records and other pertinent data with respect to the operation of his private railroad cars as the board requires. The board or its authorized representative may examine the records and data."]
  -- CA:11653@RTC11653.19781209
  | .railRecordsCA11653 =>
    ["Every railroad company with lines in this state shall keep such records and other data with respect to the operation of private railroad cars over those lines and make such reports as the board requires. The company shall on demand make the records and data available to the board or its authorized representative."]
  -- CA:11654@RTC11654.19781209
  | .requestCA11654 =>
    ["Any person having private railroad cars in his possession or control in this state shall furnish such data concerning the cars as the board may request."]
  -- CA:11702@RTC11702.194141
  | .refundCA11702 =>
    ["The money so deposited, or so much thereof as may be necessary, is hereby appropriated for the purpose of making refunds under this part and shall, upon warrant of the Controller, be withdrawn from the State Treasury for such purpose."]
  -- CA:38102@RTC38102.1976176
  | .meaningCA38102 =>
    ["Except where the context otherwise requires, the definitions in this chapter govern the construction of this part."]
  -- CA:38103.1@RTC38103.1.1976176
  | .areaCA38103_1 =>
    ["“Timberland” means privately or publicly owned land which is devoted to and used for growing and harvesting timber, or for growing and harvesting timber and compatible uses, and which is capable of growing an average annual volume of wood fiber of at least 15 cubic feet per acre."]
  -- CA:38103@RTC38103.1976176
  | .treesCA38103 =>
    ["“Timber” means trees of any species maintained for eventual harvest for forest products purposes, whether planted or of natural growth, standing or down, including Christmas trees, on privately or publicly owned land, but does not mean nursery stock."]
  -- CA:38106@RTC38106.1994120071
  | .personsCA38106 =>
    ["“Person” includes any individual, firm, partnership, joint venture, association, social club, fraternal organization, corporation, limited liability company, estate, trust, business trust, receiver, trustee, syndicate, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit."]
  -- CA:38203@RTC38203.1976176
  | .certifyCA38203 =>
    ["On or before December 31, 1978, and on or before December 31 of each year thereafter, the board shall certify to the Director of Finance and to the Legislature the rate determined pursuant to Section 38202, and such rate shall be the yield tax rate applied under Section 38115 for the 12-month period beginning on the next succeeding January 1."]
  -- CA:38351@RTC38351.19916469
  | .registerCA38351 =>
    ["Every person who owns timber subject to a timber harvest plan, every person who is required to file a notice of timber operations with the State Forester, every person who owns timber maintained for eventual harvest as Christmas trees, and every person who is the first person who acquires either legal title or beneficial title to downed timber or timber after it has been felled from land owned by a federal agency or any other person or agency or entity exempt from state taxation under the Constitution or laws of the United States or under the Constitution or laws of the State of California, shall register with the board giving such information as the board may require."]
  -- CA:38703@RTC38703.1976176
  | .booksCA38703 =>
    ["Every timber owner shall keep such records, receipts, invoices, and other pertinent papers in such form as the board may require by rules or regulations."]
  -- CA:38704@RTC38704.1976176
  | .examineCA38704 =>
    ["The board or any person authorized in writing by it may examine the books, papers, records, and timber of any timber owner or timber operator as defined in Section 4526.5 of the Public Resources Code and may investigate the character of the business of the person in order to verify the accuracy of any return made, or, if no return is made by the person, to ascertain and determine the amount required to be paid."]
  -- CA:38705@RTC38705.1979387
  | .protectedCA38705 =>
    ["Except as provided in Sections 38402 and 38706, it is unlawful for the board or any person having an administrative duty under this part to make known in any manner whatever the business affairs, operations, or any other information pertaining to any timber owner or any other person required to report to the board or pay a tax pursuant to this part, or the amount or source of income, profits, losses, expenditures, or any particular thereof, set forth or disclosed in any return, or to permit any return or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person. However, the Governor may, by general or special order, authorize examination by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person of the records maintained by the board under this part. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public."]
  -- CA:38706@RTC38706.1979387
  | .assessorCA38706 =>
    ["Upon written request of the assessor of any county containing timber, the board shall permit the assessor, or any duly authorized deputy or employee of such assessor, to examine any records pertaining to the county of such assessor which are maintained by the board under this part. It is unlawful for the assessor or any other person examining records pursuant to this section to make known in any manner whatever the business affairs, operations or any other information pertaining to any timber owner or any other person required to report to the board or pay a tax pursuant to this part, or the amount or source of income, profits, loans, expenditures, or any particular thereof, set forth or disclosed in any return, except that any appraisal data, including “market data” as defined in Section 408, may be disclosed to any other assessor. Any assessor who unlawfully discloses information of any timber owner or any other person required to report to the board or pay a tax pursuant to this part shall forfeit one thousand dollars ($1,000) to the county, to be recovered on his official bond in an action brought in the name of the people by the Attorney General, when directed to do so by the board."]
  -- CA:38801@RTC38801.198749837
  | .omittedCA38801 =>
    ["Any timber owner or other person who fails or refuses to furnish any return required to be made, or who fails or refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor punishable as provided in Section 38803."]
  -- CA:38802@RTC38802.198749839
  | .fraudCA38802 =>
    ["Any person required to make, render, sign, or verify any report who makes any false or fraudulent return, with intent to defeat or evade the determination required by law to be made of an amount due is guilty of a misdemeanor punishable as provided in Section 38803."]
  -- CA:38805@RTC38805.1976176
  | .preclusionCA38805 =>
    ["In the determination of any case arising under this part the rule of res judicata is applicable only if the liability involved is for the same quarterly period as was involved in another case previously determined."]
  -- CA:38901@RTC38901.1976176
  | .remitCA38901 =>
    ["All taxes, interest and penalties imposed and all amounts of tax required to be paid under this part shall be made in remittances to the State Board of Equalization and shall be deposited in the State Treasury as provided in this chapter."]
  -- CA:38908@RTC38908.198210589
  | .spendingCA38908 =>
    ["Local governmental entities which are allocated funds pursuant to Section 38905 or 38905.1 may expend such funds without restriction."]
  -- CA:40004@RTC40004.1994120072
  | .personsCA40004 =>
    ["“Person” includes any individual, firm, cooperative organization, fraternal organization, corporation, limited liability company, estate, trust, business trust, receiver, trustee, syndicate, this state, any county, city and county, municipality, district, public agency or subdivision of this state or any other group or combination acting as a unit."]
  -- CA:40007@RTC40007.1974991
  | .saleCA40007 =>
    ["“Sale” or “purchase” mean the furnishing or receiving of electrical energy for a consideration. “Sale” does not include the charging of batteries when the consideration therefor is not computed upon the kilowatt-hours of electrical energy furnished."]
  -- CA:40008@RTC40008.1974991
  | .consumptionCA40008 =>
    ["“Consumption” means the utilization or employment of electrical energy. The term does not include the receiving of electrical energy by an electric utility for resale."]
  -- CA:40009@RTC40009.1974991
  | .consumerCA40009 =>
    ["“Consumer” means any person receiving for consumption electrical energy furnished by an electric utility and includes a person receiving electrical energy for redistribution for the use of his tenants."]
  -- CA:40020@RTC40020.1974991
  | .noticeCA40020 =>
    ["The surcharge required to be collected by the elecric utility from the consumer shall be added to the charges to the consumer for the electrical energy sold. The amount of the surcharge may be stated separately. If the electric utility does not separately state the amount of the surcharge, the electric utility shall print on the billing a notice to the effect that the charges include energy resources surcharge computed at (applicable rate) mill per kilowatt hour. Until January 1, 1976, such notice need not appear on the billing itself provided that the electric utility notifies each of its customers, no later than at the time it renders a bill for the first regular billing period applicable to that person which starts on or after the operative date of this part, that electical energy charges shall include energy resources surcharge computed at (applicable rate) mill per kilowatt-hour. If the Board of Equalization fixes a new rate in l975, the electric utility shall notify its customers of the new rate at or prior to the time a billing is rendered to the customer subject to the new rate if the electric utility does not separately state the amount of the surcharge or print on the billing notice that the surcharge is included in the charges."]
  -- CA:40021@RTC40021.1974991
  | .debtCA40021 =>
    ["The surcharge required to be collected by the electric utility, and any amount unreturned to the consumer which is not a surcharge but was collected from the consumer as representing a surcharge, constitutes debts owed by the electric utility to this state."]
  -- CA:40172@RTC40172.1974991
  | .registersCA40172 =>
    ["Every electric utility engaged in generating, purchasing, transmitting, distributing, consuming or selling electrical energy in this state shall keep such records pertaining thereto in such form as the board may prescribe by rule or regulation."]
  -- CA:40173@RTC40173.1974991
  | .readingsCA40173 =>
    ["Every electric utility shall keep and maintain such records of meter readings and other records as may be necessary for the accurate determination of the kilowatt-hours of electrical energy generated, purchased, consumed or sold by it in this state."]
  -- CA:40174@RTC40174.1974991
  | .examCA40174 =>
    ["The board or its authorized representative may make such examination of the records, meters and equipment of any person generating, transmitting, distributing, consuming, purchasing or selling electrical energy and such other investigations as it may deem necessary in carrying out the provisions of this part."]
  -- CA:40175@RTC40175.1974991
  | .supplementCA40175 =>
    ["In addition to any other reports or returns required under this part, the board may by rule or otherwise require additional, supplemental or other reports from electric utilities, consumers, and any other person generating, purchasing, transmitting, distributing or consuming electrical energy, including verification of the information to be given on and the times for filing of such reports. For the purpose of carrying out its duties under Article 2 (commencing with Section 40031) of Chapter 2 of this part, the board may require such reports of estimates of future availability, generation, sales and consumption of electrical energy from such electric utilities and other persons as it may deem necessary. The board shall have full access to records of the Public Utilities Commission, and any political subdivision or public agency of this state that regulates, operates or owns an electric utility, which pertain to the generation, transmission, distribution, sale, purchase or consumption of electrical energy in this state."]
  -- CA:40186@RTC40186.1974991
  | .reportsCA40186 =>
    ["Any person who fails or refuses to file a return or report required to be made or who fails or refuses to furnish a supplemental report or other data required by the board, or who renders a false or fraudulent report is guilty of a misdemeanor and may be fined not exceeding five hundred dollars ($500) for each offense."]
  -- CA:40191@RTC40191.1974991
  | .evidenceCA40191 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing of personal service in accordance with any requirement of this part for the giving of notice. Unless otherwise specifically required, any notice required by this part to be mailed or served may be given by mailing or personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:60003.1@RTC60003.1.20095457
  | .productionCA60003_1 =>
    ["“Fuel production facility” means a facility, other than a refinery, in which diesel fuel is produced."]
  -- CA:60003@RTC60003.20095456
  | .terminalClassCA60003 =>
    ["“Terminal” means a diesel fuel storage and distribution facility that is supplied by pipeline or vessel, and from which diesel fuel may be removed at a rack. “Terminal” includes a fuel production facility where diesel fuel is produced and stored and from which diesel fuel may be removed at a rack."]
  -- CA:60004@RTC60004.199491217
  | .refineryClassCA60004 =>
    ["“Refinery” means a facility used to produce diesel fuel from crude oil, unfinished oils, natural gas liquids, or other hydrocarbons and from which diesel fuel may be removed by pipeline, by vessel, or at a rack."]
  -- CA:60005@RTC60005.199491217
  | .approvedCA60005 =>
    ["“Approved terminal or refinery” means a terminal or refinery that is operated, respectively, by a diesel fuel registrant that is a terminal operator, or by a diesel fuel registrant that is a refiner."]
  -- CA:60006@RTC60006.199491217
  | .mechanismCA60006 =>
    ["“Rack” means a mechanism for delivering diesel fuel from a refinery or terminal into a truck, trailer, railroad car, or other means of nonbulk transfer."]
  -- CA:60007@RTC60007.199491217
  | .removedCA60007 =>
    ["“Removal” means any physical transfer of diesel fuel, and any use of diesel fuel other than as a material in the production of diesel fuel. However, diesel fuel is not removed when it evaporates or is otherwise lost or destroyed."]
  -- CA:60008@RTC60008.199549738
  | .fuelPersonCA60008 =>
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, corporation, estate, trust, business trust, receiver, syndicate, this state, any county, city and county, municipality, district, or other political subdivision thereof, or any other group or combination acting as a unit."]
  -- CA:60009@RTC60009.199491217
  | .operatorCA60009 =>
    ["“Terminal operator” includes any person that owns, operates, or otherwise controls a terminal."]
  -- CA:60010@RTC60010.199491217
  | .positionCA60010 =>
    ["“Position holder” includes any person that holds the inventory position in the diesel fuel, as reflected on the records of the terminal operator. A person holds the inventory position in diesel fuel when that person has a contractual agreement with the terminal operator for the use of storage facilities and terminaling services at a terminal with respect to the diesel fuel. “Position holder” includes a terminal operator that owns diesel fuel in its terminal."]
  -- CA:60011@RTC60011.199491217
  | .operatorCA60011 =>
    ["“Refiner” includes any person that owns, operates, or otherwise controls a refinery."]
  -- CA:60012@RTC60012.2000105350
  | .blenderCA60012 =>
    ["“Blender” includes any person that produces or converts blended diesel fuel outside the bulk transfer/terminal system."]
  -- CA:60016@RTC60016.199491217
  | .roadCA60016 =>
    ["“Highway” includes any way or place, of whatever nature, that is publicly maintained and open to the use of the public for purposes of vehicular travel."]
  -- CA:60018@RTC60018.199491217
  | .tankCA60018 =>
    ["“Fuel tank” means any receptacle on a motor vehicle from which fuel is supplied for the operation of the motor vehicle."]
  -- CA:60019@RTC60019.199491217
  | .vehicleCA60019 =>
    ["“Motor vehicle” includes every self-propelled vehicle operated or suitable for operation on the highway, except a vehicle used exclusively upon stationary rails or tracks."]
  -- CA:60021@RTC60021.199491217
  | .entryQtyCA60021 =>
    ["“Entry” means the importing of diesel fuel into this state. However, diesel fuel brought into this state in the fuel tank of a motor vehicle shall not be deemed to be an “entry” if not removed from the fuel tank except as used for the operation of that motor vehicle, except to the extent that diesel fuel was acquired tax free for export or a refund of tax was claimed as a result of exportation from the state from which that diesel fuel was transported into this state."]
  -- CA:60025@RTC60025.200142940
  | .gallonCA60025 =>
    ["“Gallon” means the United States gallon of 231 cubic inches or the volumetric gallon adjusted to 60 degrees Fahrenheit when the invoice and settlement are made on the temperature corrected gallonage."]
  -- CA:60026@RTC60026.199491217
  | .poweredHighwayCA60026 =>
    ["“Diesel-powered highway vehicle” means a motor vehicle that is operated by a diesel-powered engine on a highway."]
  -- CA:60027@RTC60027.200142941
  | .highwayCA60027 =>
    ["“Qualified highway vehicle operator” means any person licensed as a qualified highway vehicle operator that owns, operates, or otherwise controls a diesel-powered highway vehicle and delivers, or causes to be delivered, diesel fuel or any liquid into the fuel tank of a diesel-powered highway vehicle and is qualified to use dyed diesel fuel on the highway by the Internal Revenue Service under Section 48.4082-4 of Title 26 of the Code of Federal Regulations."]
  -- CA:60031@RTC60031.199491217
  | .dyedCA60031 =>
    ["“Dyed diesel fuel” means diesel fuel that is dyed under United States Environmental Protection Agency or the Internal Revenue Service rules for high sulphur diesel fuel or low sulphur diesel fuel or any other requirements subsequently set by the United States Environmental Protection Agency or the Internal Revenue Service and considered destined for nontaxable, off-highway uses."]
  -- CA:60032@RTC60032.199491217
  | .undyedCA60032 =>
    ["“Undyed diesel fuel” means diesel fuel that is not subject to the United States Environmental Protection Agency or Internal Revenue Service diesel fuel dyeing requirements."]
  -- CA:60036@RTC60036.199491217
  | .ultimateSellerCA60036 =>
    ["“Ultimate vendor” means a person that sells undyed diesel fuel to the user of the diesel fuel (the ultimate purchaser) for use on a farm for farming purposes or for use in an exempt bus operation."]
  -- CA:60037@RTC60037.199491217
  | .ultimateBuyerCA60037 =>
    ["“Ultimate purchaser” means a person that uses diesel fuel for use on a farm for farming purposes or an exempt bus operator that uses diesel fuel in an exempt bus operation."]
  -- CA:60041@RTC60041.19977610
  | .railOperatorCA60041 =>
    ["“Train operator” includes any person that owns, operates, or controls a diesel-powered train and is licensed as a railroad by a state or federal agency."]
  -- CA:60042@RTC60042.199491217
  | .poweredTrainCA60042 =>
    ["“Diesel-powered train” means any diesel-powered equipment or machinery that rides on rails, including equipment or machinery that transports passengers, freight, or a combination of both passengers and freight, and equipment or machinery that only carries freight or passengers of the operator thereof. Thus, the term includes a locomotive, work train, switching engine, and track maintenance machine."]
  -- CA:60044@RTC60044.1995344
  | .retailerCA60044 =>
    ["“Retail vendor” means any person who sells to a highway vehicle operator diesel fuel delivered in this state into a storage tank or into a fuel tank of a diesel-powered highway vehicle and at the time of sale collects diesel fuel tax from the highway vehicle operator."]
  -- CA:60047.1@RTC60047.1.200142944
  | .operatorCA60047_1 =>
    ["“Pipeline operator” includes any person that owns, operates, or otherwise controls a pipeline."]
  -- CA:60048.1@RTC60048.1.200142946
  | .taxPaidCA60048_1 =>
    ["“Tax-paid fuel” or “tax paid” means the gallons of diesel fuel acquired on either a temperature corrected or volumetric basis on which the tax in Section 60050 has been imposed at the time of or prior to the acquisition by the supplier or person."]
  -- CA:60049.1@RTC60049.1.200142948
  | .vesselOperatorCA60049_1 =>
    ["“Vessel operator” means any person that operates or otherwise controls a vessel."]
  -- CA:60049@RTC60049.200142947
  | .vesselClassCA60049 =>
    ["“Vessel” means a waterborne vessel used for transporting diesel fuel."]
  -- CA:60051@RTC60051.199491217
  | .atRackCA60051 =>
    ["The tax specified in Section 60050 is imposed on the removal of diesel fuel in this state from a terminal if the diesel fuel is removed at the rack."]
  -- CA:60106.1@RTC60106.1.199491217
  | .permitCA60106_1 =>
    ["In order to issue an exemption certificate as provided in Section 60106, the train operator shall obtain a permit from the board. Every application for a permit shall be made upon a form prescribed by the board and shall set forth the name under which the applicant transacts or intends to transact business, the location of his or her place or places of business, and such other information as the board may require. The application shall be signed by the owner if a natural person; in the case of an association or partnership, by a member or partner; in the case of a corporation, by an executive officer or some person specifically authorized by the corporation to sign the application."]
  -- CA:60106@RTC60106.199491217
  | .trainVendorCA60106 =>
    ["Any sale of diesel fuel to a train operator claimed as exempt from taxes under paragraph (7) of subdivision (a) of Section 60100 shall be supported by an exemption certificate executed by the purchaser in a form as prescribed by the board. The supplier shall retain the certificate in his or her records in support of the exemption."]
  -- CA:60108@RTC60108.1995347
  | .governmentCA60108 =>
    ["Notwithstanding the exemption provided for in subparagraph (D) of paragraph (5) of subdivision (a) of Section 60100, any government entity using diesel fuel exempt from tax under subparagraph (D) of paragraph (5) of subdivision (a) of Section 60100 shall, for the privilege of operating diesel-powered highway vehicles on highways in this state, make a payment equal to the tax specified in Section 60050 for each gallon of exempt diesel fuel used. The payments required by this subdivision shall be paid to the State Board of Equalization in the manner prescribed by the board, and the payments shall be treated as a tax for all purposes of this part."]
  -- CA:60110@RTC60110.199491217
  | .contextCA60110 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this chapter and this part."]
  -- CA:60114@RTC60114.199555579
  | .vendorCA60114 =>
    ["“Diesel vendor” means every person who sells diesel fuel in this state and places, or causes to be placed, the diesel fuel into a fuel tank of a qualified motor vehicle and at the time of sale, collects the diesel fuel tax from an interstate user."]
  -- CA:60120@RTC60120.199762023
  | .priorLicenseCA60120 =>
    ["Every person operating a qualified motor vehicle within and without this state or the United States shall apply to the board for a license on forms prescribed by the board. It is unlawful for any person to be an interstate user without first securing a license."]
  -- CA:60121@RTC60121.199762024
  | .nontransferableCA60121 =>
    ["Before granting a license to an interstate user, the board may require the person to file with the board security pursuant to Section 60401. The license issued to any interstate user is not transferable and is valid until canceled or revoked."]
  -- CA:60130@RTC60130.199555584
  | .useIftaCA60130 =>
    ["Effective on and after January 1, 1996, the provisions of Chapter 2 (commencing with Section 9405) of Part 3.5 shall apply to all interstate users."]
  -- CA:60133@RTC60133.199491217
  | .nontransferableCA60133 =>
    ["Before granting a license authorizing a person to engage in business as a supplier, the board may require the person to file with the board security pursuant to Section 60401. The license issued to any supplier is not transferable and is valid until canceled or revoked."]
  -- CA:60135@RTC60135.20083068
  | .carrierCA60135 =>
    ["Every person before becoming a pipeline operator or a vessel operator shall apply to the board for a license on forms prescribed by the board. In addition, every train operator that transports diesel fuel into, out of, or within this state shall obtain a license from the board on forms prescribed by the board. A train operator license, pipeline operator license, or a vessel operator license shall be issued only to a person who is a train operator, pipeline operator, or a vessel operator as defined in Sections 60041, 60047.1, and 60049.1. It is unlawful for a person to act as a pipeline operator or a vessel operator without first securing a license. It is unlawful for a train operator to transport diesel fuel into, out of, or within this state on or after January 1, 2009, without first securing a license under this section or a permit under Section 60106.1."]
  -- CA:60143@RTC60143.199491217
  | .nontransferableCA60143 =>
    ["Before granting a license authorizing a person to engage in business as an exempt bus operator, the board may require the person to file with the board security pursuant to Section 60401. The license issued to any exempt bus operator is not transferable and is valid until canceled or revoked."]
  -- CA:60146@RTC60146.1995348
  | .governmentPermitCA60146 =>
    ["Each government entity operating a diesel-powered highway vehicle upon this state’s highways shall apply for a diesel fuel tax license on forms prescribed by the board. It is unlawful for any government entity to operate a diesel-powered highway vehicle upon the state’s highways without first securing a diesel fuel tax license."]
  -- CA:60153@RTC60153.199491217
  | .historyCA60153 =>
    ["The board shall license an applicant as an ultimate vendor of diesel fuel only if the board determines that the applicant meets the necessary requirements and is satisfied with the filing, deposit, payment, and claim history for all state taxes of the applicant."]
  -- CA:60163@RTC60163.200142962
  | .nontransferableCA60163 =>
    ["Before granting a license authorizing a person to report the backup tax as a qualified highway vehicle operator, the board may require the person to file with the board security pursuant to Section 60401. The license issued to any qualified highway vehicle operator is not transferable and is valid until canceled or revoked."]
  -- CA:60173@RTC60173.199491217
  | .serviceCA60173 =>
    ["The notice specified in Section 60172 shall be addressed to the applicant at his or her address as it appears in the records of the board, and shall be given in the manner prescribed in Section 60311 for giving notice of a deficiency determination."]
  -- CA:60180@RTC60180.199491217
  | .permitCauseCA60180 =>
    ["The board may revoke the license of any person who refuses or neglects to comply with any provision of this part or any rule or regulation of the board prescribed and adopted under this part."]
  -- CA:60182@RTC60182.199491217
  | .showCauseCA60182 =>
    ["Prior to revoking any license, the board shall notify the licensee to show cause, within 10 days after the notice is given, why his or her license should not be revoked. The notice shall be given in the manner prescribed in Section 60311 for giving notice of a deficiency determination."]
  -- CA:60183@RTC60183.199491217
  | .opportunityCA60183 =>
    ["The board may cancel any license issued under this part immediately upon surrender thereof, but before revoking a license, the board shall allow the person an opportunity to show cause as provided in Section 60182."]
  -- CA:60184@RTC60184.199491217
  | .remainingStockCA60184 =>
    ["Upon revocation or cancellation of the license of the person or his or her cessation of business, all diesel fuel remaining in his or her possession or ownership shall be deemed removed, entered, sold, delivered, or used and subject to jeopardy determination as provided in Section 60330 if, in the judgment of the board, it is necessary to ensure payment of the tax with respect to the removal, entry, sale, delivery, or use of the diesel fuel."]
  -- CA:60185@RTC60185.199491217
  | .restorePermitCA60185 =>
    ["Subsequent to the revocation of the license of a person, the board shall reinstate the permit when the person pays the amount of tax determined, together with interest and penalties, fully complies with this part, and pays a fee of fifty dollars ($50) to the board for reinstatement. The fee shall not be subject to refund except as provided in Section 60521."]
  -- CA:60186@RTC60186.199491217
  | .revokedCA60186 =>
    ["It is unlawful for any person to operate in this state after a license has been revoked."]
  -- CA:60190@RTC60190.199491217
  | .listAgentsCA60190 =>
    ["Every person required to be licensed by the board shall provide the board with the names and addresses of all agents operating in this state, the location of all offices or other places of business in this state, and any other information as the board may require."]
  -- CA:60602@RTC60602.199491217
  | .personnelCA60602 =>
    ["The board may employ attorneys, accountants, auditors, investigators, and other expert and clerical assistance necessary for the efficient administration of this part."]
  -- CA:60604@RTC60604.200636442
  | .receiptsCA60604 =>
    ["Every interstate user, supplier, exempt bus operator, government entity, ultimate vendor, qualified highway vehicle operator, highway vehicle operator/fueler, train operator, pipeline operator, vessel operator, and every person dealing in, removing, transporting, or storing diesel fuel in this state shall keep those records, receipts, invoices, and other pertinent papers with respect thereto in that form as the board may require. Failure to maintain records will constitute a misdemeanor punishable as provided in Section 60706."]
  -- CA:60606@RTC60606.200636443
  | .booksCA60606 =>
    ["The board or its authorized representative may examine the books, records, and equipment of any interstate user, supplier, exempt bus operator, government entity, ultimate vendor, qualified highway vehicle operator, highway vehicle operator/fueler, train operator, pipeline operator, vessel operator, or person dealing in, removing, transporting, or storing diesel fuel and may investigate the character of the disposition that the interstate user, supplier, exempt bus operator, government entity, ultimate vendor, qualified highway vehicle operator, highway vehicle operator/fueler, train operator, pipeline operator, vessel operator, or person makes of the diesel fuel in order to ascertain whether all taxes due under this part are being properly reported and paid."]
  -- CA:60651@RTC60651.199491217
  | .transferWithScheduleCA60651 =>
    ["The board shall transmit all money received by it under this part, except the amounts of overpayment of the fees required by Section 60185, to the Treasurer to be deposited in the State Treasury to the credit of the Motor Vehicle Fuel Account in the Transportation Tax Fund. The board shall at the same time furnish copies of the schedules covering the transmittals to the Controller."]
  -- CA:60654@RTC60654.199491217
  | .costsCA60654 =>
    ["Any costs to the board to carry out any duties imposed upon it by this part shall be paid, upon appropriation by the Legislature, from the moneys deposited in the account under this part."]
  -- CA:60703@RTC60703.199555596
  | .crossingCA60703 =>
    ["Any person who acquires diesel fuel outside this state and uses the diesel fuel for the operation of a qualified motor vehicle within and without this state or the United States, is guilty of a misdemeanor punishable as provided in Section 60706 unless that person is an interstate user who holds a valid diesel fuel tax license or diesel fuel trip permit as defined in Sections 60120 and 60122."]
  -- CA:60704@RTC60704.199491217
  | .refundClaimCA60704 =>
    ["Any person who makes, issues or signs a false or fraudulent claim for refund under this part is guilty of a misdemeanor punishable as provided in Section 60706."]
  -- CA:60706@RTC60706.199491217
  | .generalCA60706 =>
    ["Any violation of this part, except as otherwise provided, is a misdemeanor. Each offense shall be punished by a fine of not less than one thousand dollars ($1,000) nor more than five thousand dollars ($5,000), or by imprisonment in a county jail not exceeding six months, or by both fine and imprisonment in the discretion of the court."]
  -- CA:7303@RTC7303.200010532
  | .aircraftCA7303 =>
    ["“Aircraft” means any powered contrivance designed for navigation in the air except a rocket or missile."]
  -- CA:7304@RTC7304.200010532
  | .alcoholCA7304 =>
    ["“Alcohol” includes ethanol and methanol."]
  -- CA:7305@RTC7305.200010532
  | .approvedCA7305 =>
    ["“Approved terminal or refinery” means a terminal or refinery that is operated by a licensed supplier."]
  -- CA:7306@RTC7306.200010532
  | .aviationCA7306 =>
    ["“Aviation gasoline” means all special grades of gasoline that are suitable for use in aviation reciprocating engines."]
  -- CA:7307@RTC7307.200010532
  | .blendedCA7307 =>
    ["“Blended motor vehicle fuel” means any mixture of motor vehicle fuel with respect to which tax has been imposed and any other liquid on which tax has not been imposed. Blended motor vehicle fuel also means any conversion of a liquid into motor vehicle fuel. “Conversion of a liquid into motor vehicle fuel” occurs when any liquid that is not included in the definition of motor vehicle fuel and that is outside the bulk transfer/terminal system is sold as motor vehicle fuel, delivered as motor vehicle fuel, or represented to be motor vehicle fuel."]
  -- CA:7308@RTC7308.200010532
  | .blenderCA7308 =>
    ["“Blender” includes any person that produces or converts blended motor vehicle fuel outside the bulk transfer/terminal system."]
  -- CA:7312@RTC7312.200010532
  | .entryQtyCA7312 =>
    ["“Entry” means the importing of motor vehicle fuel into this state. However, motor vehicle fuel brought into this state in the fuel tank of a motor vehicle or aircraft shall not be deemed to be an “entry” if not removed from the fuel tank except as used for the operation of that motor vehicle or aircraft, except to the extent that the motor vehicle fuel was acquired tax free for export or a refund of tax was claimed as a result of exportation from the state from which that motor vehicle fuel was transported into this state."]
  -- CA:7313@RTC7313.200010532
  | .finishedCA7313 =>
    ["“Finished gasoline” means all products (including gasohol) that are commonly known or sold as gasoline."]
  -- CA:7314@RTC7314.200010532
  | .tankCA7314 =>
    ["“Fuel tank” means any receptacle on a motor vehicle from which fuel is supplied for the operation of a motor vehicle."]
  -- CA:7315@RTC7315.200010532
  | .gallonCA7315 =>
    ["“Gallon” means the United States gallon of 231 cubic inches or the volumetric gallon adjusted to 60 degrees Fahrenheit when the invoice and settlement is made on the temperature corrected gallonage."]
  -- CA:7316@RTC7316.200010532
  | .gasolineClassCA7316 =>
    ["“Gasoline” means finished gasoline and gasoline blendstocks."]
  -- CA:7317@RTC7317.200010532
  | .componentCA7317 =>
    ["“Gasoline blendstocks” means any petroleum product component of gasoline."]
end TaxLaw.SingleDecisionsRecordedTransportFrom11315Law
