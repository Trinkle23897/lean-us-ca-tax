import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsRecordedFuelFrom7318Law
open Lean

inductive Code where
  | alcoholBlendCA7318
  | roadCA7319
  | industrialCA7322
  | licensedIndustrialCA7323
  | vehicleCA7325
  | coveredCA7326
  | poweredHighwayCA7327
  | poweredTrainCA7328
  | fuelPersonCA7329
  | operatorCA7331
  | positionCA7332
  | mechanismCA7333
  | operatorCA7334
  | refineryClassCA7335
  | removedCA7336
  | productionCA7339_1
  | terminalClassCA7339
  | operatorCA7340
  | railOperatorCA7342
  | vesselClassCA7343
  | vesselOperatorCA7344
  | taxPaidCA7345
  | atRackCA7362
  | contextCA7385
  | aircraftCA7386
  | jetFuelCA7387
  | jetDealerCA7388
  | jetTankCA7390
  | jetUseCA7391
  | permitFirstCA7395
  | issueCA7396
  | toAeronauticsCA7398
  | permitCA7403_1
  | nontransferableCA7453
  | industryCA7460
  | carrierCA7470
  | serviceCA7493
  | permitCauseCA7505
  | showCauseCA7507
  | opportunityCA7508
  | remainingStockCA7509
  | restorePermitCA7510
  | revokedCA7511
  | listAgentsCA7520
  | personnelCA8252
  | booksCA8253
  | receiptsCA8301
  | inspectionCA8303
  | underOathCA8304
  | transportCA8352_2
  | appropriationCA8352
  | reportCostCA8352_9
  | monthlyCA8353
  | advanceCA8359
  | expensesCA8360
  | licenseOffenseCA8403
  | definitionsCA8500
  | regionalRateCA8502
  | countyCA8505
  | contractCA8506
  | twoTransfersCA8508
  | expenseCA8509
  | sponsorCA8510
  | oversightCA8511
  | amendPlanCA8512
  | issuanceCA8515
  | interestCA8517
  | earlyRedemptionCA8518
  | paymentCA8519
  | deliveryCA8522
  | bondFundCA8523
  | investmentCA8526
  | vehiclesCA8603
  | personCA8606
  | usesCA8607
  | saleCA8611
  | tankCA8612
  | naturalCA8613
  | standardCA8615
  | interstateCA8619
  | forestCA8653_1
  | offRoadCA8653
  | interstateRuleCA8691
  | permitCA8701
  | userIssuanceCA8703
  | revokeUserCA8704
  | unlawfulUserCA8705
  | impoundCA8706
  | restorePermitCA8707
  | permitCA8711
  | vendorIssuanceCA8713
  | vendorRevocationCA8714
  | vendorActsCA8715
  | receiptDutyCA8734
  | vendorProcedureCA8735
  | receiptsCA9253
  | booksCA9254
  | dmvInquiryCA9256
  | transferWithScheduleCA9301
  | refundFirstCA9303
  | useOffenseCA9351
  | reportsCA9352
  | falseReturnCA9353
  | residualCA9354
  | supersedeCA9405
  | contractorCA9410
  | agreementCA9411
  | refundLaterCA9425
  | reserveCA9432
  | administrationCA9433
  | valleyCA9502_5
  | countyTransfersCA9505
  | ordinanceCA9506
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .alcoholBlendCA7318 => "7318"
  | .roadCA7319 => "7319"
  | .industrialCA7322 => "7322"
  | .licensedIndustrialCA7323 => "7323"
  | .vehicleCA7325 => "7325"
  | .coveredCA7326 => "7326"
  | .poweredHighwayCA7327 => "7327"
  | .poweredTrainCA7328 => "7328"
  | .fuelPersonCA7329 => "7329"
  | .operatorCA7331 => "7331"
  | .positionCA7332 => "7332"
  | .mechanismCA7333 => "7333"
  | .operatorCA7334 => "7334"
  | .refineryClassCA7335 => "7335"
  | .removedCA7336 => "7336"
  | .productionCA7339_1 => "7339.1"
  | .terminalClassCA7339 => "7339"
  | .operatorCA7340 => "7340"
  | .railOperatorCA7342 => "7342"
  | .vesselClassCA7343 => "7343"
  | .vesselOperatorCA7344 => "7344"
  | .taxPaidCA7345 => "7345"
  | .atRackCA7362 => "7362"
  | .contextCA7385 => "7385"
  | .aircraftCA7386 => "7386"
  | .jetFuelCA7387 => "7387"
  | .jetDealerCA7388 => "7388"
  | .jetTankCA7390 => "7390"
  | .jetUseCA7391 => "7391"
  | .permitFirstCA7395 => "7395"
  | .issueCA7396 => "7396"
  | .toAeronauticsCA7398 => "7398"
  | .permitCA7403_1 => "7403.1"
  | .nontransferableCA7453 => "7453"
  | .industryCA7460 => "7460"
  | .carrierCA7470 => "7470"
  | .serviceCA7493 => "7493"
  | .permitCauseCA7505 => "7505"
  | .showCauseCA7507 => "7507"
  | .opportunityCA7508 => "7508"
  | .remainingStockCA7509 => "7509"
  | .restorePermitCA7510 => "7510"
  | .revokedCA7511 => "7511"
  | .listAgentsCA7520 => "7520"
  | .personnelCA8252 => "8252"
  | .booksCA8253 => "8253"
  | .receiptsCA8301 => "8301"
  | .inspectionCA8303 => "8303"
  | .underOathCA8304 => "8304"
  | .transportCA8352_2 => "8352.2"
  | .appropriationCA8352 => "8352"
  | .reportCostCA8352_9 => "8352.9"
  | .monthlyCA8353 => "8353"
  | .advanceCA8359 => "8359"
  | .expensesCA8360 => "8360"
  | .licenseOffenseCA8403 => "8403"
  | .definitionsCA8500 => "8500"
  | .regionalRateCA8502 => "8502"
  | .countyCA8505 => "8505"
  | .contractCA8506 => "8506"
  | .twoTransfersCA8508 => "8508"
  | .expenseCA8509 => "8509"
  | .sponsorCA8510 => "8510"
  | .oversightCA8511 => "8511"
  | .amendPlanCA8512 => "8512"
  | .issuanceCA8515 => "8515"
  | .interestCA8517 => "8517"
  | .earlyRedemptionCA8518 => "8518"
  | .paymentCA8519 => "8519"
  | .deliveryCA8522 => "8522"
  | .bondFundCA8523 => "8523"
  | .investmentCA8526 => "8526"
  | .vehiclesCA8603 => "8603"
  | .personCA8606 => "8606"
  | .usesCA8607 => "8607"
  | .saleCA8611 => "8611"
  | .tankCA8612 => "8612"
  | .naturalCA8613 => "8613"
  | .standardCA8615 => "8615"
  | .interstateCA8619 => "8619"
  | .forestCA8653_1 => "8653.1"
  | .offRoadCA8653 => "8653"
  | .interstateRuleCA8691 => "8691"
  | .permitCA8701 => "8701"
  | .userIssuanceCA8703 => "8703"
  | .revokeUserCA8704 => "8704"
  | .unlawfulUserCA8705 => "8705"
  | .impoundCA8706 => "8706"
  | .restorePermitCA8707 => "8707"
  | .permitCA8711 => "8711"
  | .vendorIssuanceCA8713 => "8713"
  | .vendorRevocationCA8714 => "8714"
  | .vendorActsCA8715 => "8715"
  | .receiptDutyCA8734 => "8734"
  | .vendorProcedureCA8735 => "8735"
  | .receiptsCA9253 => "9253"
  | .booksCA9254 => "9254"
  | .dmvInquiryCA9256 => "9256"
  | .transferWithScheduleCA9301 => "9301"
  | .refundFirstCA9303 => "9303"
  | .useOffenseCA9351 => "9351"
  | .reportsCA9352 => "9352"
  | .falseReturnCA9353 => "9353"
  | .residualCA9354 => "9354"
  | .supersedeCA9405 => "9405"
  | .contractorCA9410 => "9410"
  | .agreementCA9411 => "9411"
  | .refundLaterCA9425 => "9425"
  | .reserveCA9432 => "9432"
  | .administrationCA9433 => "9433"
  | .valleyCA9502_5 => "9502.5"
  | .countyTransfersCA9505 => "9505"
  | .ordinanceCA9506 => "9506"

def Code.words : Code → List String
  -- CA:7318@RTC7318.200010532
  | .alcoholBlendCA7318 =>
    ["“Gasohol” means all blends of gasoline, and alcohol containing more than 15 percent gasoline."]
  -- CA:7319@RTC7319.200010532
  | .roadCA7319 =>
    ["“Highway” includes a way or place, of whatever nature, publicly maintained and open to the use of the public for purposes of vehicular travel."]
  -- CA:7322@RTC7322.200010532
  | .industrialCA7322 =>
    ["“Industrial user” means any person that receives gasoline blendstocks by bulk transfer for its own use in the manufacture of any product other than finished gasoline."]
  -- CA:7323@RTC7323.200010532
  | .licensedIndustrialCA7323 =>
    ["“Licensed industrial user” means any industrial user that is licensed pursuant to Section 7460."]
  -- CA:7325@RTC7325.200010532
  | .vehicleCA7325 =>
    ["“Motor vehicle” includes every self-propelled vehicle operated or suitable for operation on the highway, except a vehicle used exclusively upon stationary rails or tracks."]
  -- CA:7326@RTC7326.20036055
  | .coveredCA7326 =>
    ["“Motor vehicle fuel” means gasoline and aviation gasoline. It does not include jet fuel, diesel fuel, kerosene, liquefied petroleum gas, natural gas in liquid or gaseous form, alcohol, or racing fuel."]
  -- CA:7327@RTC7327.200010532
  | .poweredHighwayCA7327 =>
    ["“Motor vehicle fuel-powered highway vehicle” means a motor vehicle that is operated by a motor vehicle fuel-powered engine on a highway."]
  -- CA:7328@RTC7328.200010532
  | .poweredTrainCA7328 =>
    ["“Motor vehicle fuel-powered train” means any motor vehicle fuel-powered equipment or machinery that rides on rails, including equipment or machinery that transports passengers, freight, or a combination of both passengers and freight, and equipment or machinery that only carries freight or passengers of the operator thereof. Thus, the term includes a locomotive, work train, switching engine, and track maintenance machine."]
  -- CA:7329@RTC7329.200010532
  | .fuelPersonCA7329 =>
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, trustee, syndicate, the United States, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit."]
  -- CA:7331@RTC7331.200010532
  | .operatorCA7331 =>
    ["“Pipeline operator” includes any person that owns, operates, or otherwise controls a pipeline."]
  -- CA:7332@RTC7332.200010532
  | .positionCA7332 =>
    ["“Position holder” includes any person that holds the inventory position in the motor vehicle fuel, as reflected on the records of the terminal operator. A person holds the inventory position in motor vehicle fuel when that person has a contractual agreement with the terminal operator for the use of storage facilities and terminaling services at a terminal with respect to the motor vehicle fuel. “Position holder” includes a terminal operator that owns motor vehicle fuel in its terminal."]
  -- CA:7333@RTC7333.200010532
  | .mechanismCA7333 =>
    ["“Rack” means a mechanism for delivering motor vehicle fuel from a refinery or terminal into a truck, trailer, railroad car, or other means of nonbulk transfer."]
  -- CA:7334@RTC7334.200010532
  | .operatorCA7334 =>
    ["“Refiner” includes any person that owns, operates, or otherwise controls a refinery."]
  -- CA:7335@RTC7335.200010532
  | .refineryClassCA7335 =>
    ["“Refinery” means a facility used to produce motor vehicle fuel from crude oil, unfinished oils, natural gas liquids, or other hydrocarbons, and from which motor vehicle fuel may be removed by pipeline, by vessel, or at a rack."]
  -- CA:7336@RTC7336.200010532
  | .removedCA7336 =>
    ["“Removal” means any physical transfer of motor vehicle fuel, and any use of motor vehicle fuel other than as a material in the production of motor vehicle fuel. However, motor vehicle fuel is not removed when it evaporates or is otherwise lost or destroyed."]
  -- CA:7339.1@RTC7339.1.20095454
  | .productionCA7339_1 =>
    ["“Fuel production facility” means a facility, other than a refinery, in which motor vehicle fuel is produced."]
  -- CA:7339@RTC7339.20095453
  | .terminalClassCA7339 =>
    ["“Terminal” means a motor vehicle fuel storage and distribution facility that is supplied by pipeline or vessel, and from which motor vehicle fuel may be removed at a rack. “Terminal” includes a fuel production facility where motor vehicle fuel is produced and stored and from which motor vehicle fuel may be removed at a rack."]
  -- CA:7340@RTC7340.200010532
  | .operatorCA7340 =>
    ["“Terminal operator” includes any person that owns, operates, or otherwise controls a terminal."]
  -- CA:7342@RTC7342.20083064
  | .railOperatorCA7342 =>
    ["“Train operator” includes any person that owns, operates, or controls a train and is licensed as a railroad by a state or federal agency."]
  -- CA:7343@RTC7343.200142916
  | .vesselClassCA7343 =>
    ["“Vessel” means a waterborne vessel used for transporting motor vehicle fuel."]
  -- CA:7344@RTC7344.200142917
  | .vesselOperatorCA7344 =>
    ["“Vessel operator” means any person that operates or otherwise controls a vessel."]
  -- CA:7345@RTC7345.200142918
  | .taxPaidCA7345 =>
    ["“Tax-paid fuel” or “tax paid” means the gallons of motor vehicle fuel acquired on either a temperature corrected or volumetric basis on which the tax in Section 7360 has been imposed at the time of or prior to the acquisition by the supplier or person."]
  -- CA:7362@RTC7362.200010534
  | .atRackCA7362 =>
    ["The tax specified in Section 7360 is imposed on the removal of motor vehicle fuel in this state from a terminal if the motor vehicle fuel is removed at the rack."]
  -- CA:7385@RTC7385.200010536
  | .contextCA7385 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this chapter."]
  -- CA:7386@RTC7386.200010536
  | .aircraftCA7386 =>
    ["“Aircraft” means any powered contrivance designed for navigation in the air except a rocket or missile."]
  -- CA:7387@RTC7387.200010536
  | .jetFuelCA7387 =>
    ["“Aircraft jet fuel” means any inflammable liquid which is used or sold for use in propelling aircraft operated by the jet or turbine type of engine."]
  -- CA:7388@RTC7388.200010536
  | .jetDealerCA7388 =>
    ["“Aircraft jet fuel dealer” means any person who sells to an aircraft jet fuel user, aircraft jet fuel delivered in this state into the fuel tanks of aircraft or into a storage facility from which the fuel is withdrawn for use in aircraft."]
  -- CA:7390@RTC7390.200010536
  | .jetTankCA7390 =>
    ["“Fuel tank” means any receptacle on an aircraft from which fuel is supplied for the propulsion of the aircraft."]
  -- CA:7391@RTC7391.200010536
  | .jetUseCA7391 =>
    ["“Use” means the placing of aircraft jet fuel into the fuel tank of an aircraft in this state."]
  -- CA:7395@RTC7395.200010536
  | .permitFirstCA7395 =>
    ["Every person desiring to become an aircraft jet fuel dealer shall first secure from the board an aircraft jet fuel dealer permit. Applications for permits shall be made to the board on forms prescribed by the board. Before issuing the permit the board may require the applicant to furnish the bond required under Chapter 4 (commencing with Section 7451)."]
  -- CA:7396@RTC7396.200010536
  | .issueCA7396 =>
    ["Upon receipt of the application and after the deposit of such bond as the board may require, the board shall issue to the applicant an aircraft jet fuel dealer permit authorizing the applicant to become a dealer in aircraft jet fuel. The permit is valid until canceled, suspended, or revoked."]
  -- CA:7398@RTC7398.200010536
  | .toAeronauticsCA7398 =>
    ["All money received in payment of the tax imposed by this chapter shall be deposited in the State Treasury to the credit of the Motor Vehicle Fuel Account in the Transportation Tax Fund, and after the payment of any refunds authorized by this part, the balance remaining shall be transferred to the Aeronautics Account in the State Transportation Fund for allocation pursuant to Section 8352.3."]
  -- CA:7403.1@RTC7403.1.200010538
  | .permitCA7403_1 =>
    ["Prior to issuing an exemption certificate as provided in Section 7403, the train operator shall obtain a license from the board. Every application for a license shall be made upon a form prescribed by the board and shall set forth the name under which the applicant transacts or intends to transact business, the location of his or her place or places of business, and such other information as the board may require. The application shall be signed by the owner if a natural person; in the case of an association or partnership, by a member or partner; in the case of a corporation, by an executive officer or some person specifically authorized by the corporation to sign the application."]
  -- CA:7453@RTC7453.200142924
  | .nontransferableCA7453 =>
    ["Before granting a license authorizing a person to engage in business as a supplier, the board may require the person to file with the board security pursuant to Section 7486. The license issued to any supplier is not transferable and is valid until canceled or revoked."]
  -- CA:7460@RTC7460.2000105310
  | .industryCA7460 =>
    ["Every person before becoming an industrial user shall apply to the board for a license authorizing the person to operate as an industrial user on forms prescribed by the board. An industrial user license shall be issued only to a person who is an industrial user of motor vehicle fuel as defined in Section 7322. It is unlawful for a person to act as an industrial user without first securing a license."]
  -- CA:7470@RTC7470.20083066
  | .carrierCA7470 =>
    ["Every person before becoming a pipeline operator or a vessel operator shall apply to the board for a license on forms prescribed by the board. In addition, every train operator that transports motor vehicle fuel, alcohol, or aircraft jet fuel into, out of, or within this state shall obtain a license from the board on forms prescribed by the board. A pipeline operator license, a train operator license, or a vessel operator license shall be issued only to a person who is a pipeline operator, a train operator, or a vessel operator as defined in Sections 7331, 7342, and 7344. It is unlawful for a person to act as a pipeline operator or a vessel operator without first securing a license. It is unlawful for a train operator to transport motor vehicle fuel, alcohol, or aircraft jet fuel into, out of, or within this state on or after January 1, 2009, without first securing a license under this section or Section 7403.1."]
  -- CA:7493@RTC7493.2000105310
  | .serviceCA7493 =>
    ["The notice shall be addressed to the applicant at his or her address as it appears in the records of the board, and shall be given in the manner prescribed in Section 7671 for giving notice of a deficiency determination."]
  -- CA:7505@RTC7505.2000105310
  | .permitCauseCA7505 =>
    ["The board may revoke the license of any person who refuses or neglects to comply with any provisions of this part or any rule or regulation of the board prescribed and adopted under this part."]
  -- CA:7507@RTC7507.2000105310
  | .showCauseCA7507 =>
    ["Before revoking any license the board shall notify the licensee to show cause within 10 days after the notice is given, why his or her license should not be revoked. The notice shall be given in the manner prescribed in Section 7671 for giving notice of a deficiency determination."]
  -- CA:7508@RTC7508.2000105310
  | .opportunityCA7508 =>
    ["The board may cancel any license issued under this part immediately upon surrender thereof but before revoking a license the board shall allow the person an opportunity to show cause as provided in Section 7507."]
  -- CA:7509@RTC7509.2000105310
  | .remainingStockCA7509 =>
    ["Upon revocation or cancellation of the license of the person or upon his or her cessation of business, all motor vehicle fuel remaining in his or her possession or ownership shall be deemed removed, entered, sold, delivered, or used and subject to jeopardy determination as provided in Section 7698 if, in the judgment of the board, it is necessary to ensure payment of the tax with respect to the removal, entry, sale, delivery, or use of the motor vehicle fuel."]
  -- CA:7510@RTC7510.2000105310
  | .restorePermitCA7510 =>
    ["Subsequent to the revocation of the license of a person, the board shall reinstate the permit when the person pays the amount of tax determined, together with interest and penalties, fully complies with this part, and pays a fee of fifty dollars ($50) to the board for reinstatement. The fee shall not be subject to refund except as provided in Section 8126."]
  -- CA:7511@RTC7511.2000105310
  | .revokedCA7511 =>
    ["It is unlawful for any person to operate in this state after a license has been revoked."]
  -- CA:7520@RTC7520.2000105310
  | .listAgentsCA7520 =>
    ["Every person required to be licensed by the board shall provide the board with the names and addresses of all agents operating in this state, the location of all offices or other places of business in this state, and any other information as the board may require."]
  -- CA:8252@RTC8252.19681222
  | .personnelCA8252 =>
    ["The board may employ attorneys, accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:8253@RTC8253.2000105339
  | .booksCA8253 =>
    ["The board may make any examinations of the books and records of highway vehicle operators/fuelers, industrial users, pipeline operators, suppliers, train operators, or vessel operators, and any other investigations as it may deem necessary in carrying out the provisions of this part."]
  -- CA:8301@RTC8301.2000105343
  | .receiptsCA8301 =>
    ["Every highway vehicle operator/fueler, industrial user, pipeline operator, supplier, train operator, vessel operator and every person dealing in, removing, transporting, or storing motor vehicle fuel in this state shall keep those records, receipts, invoices, and other pertinent papers with respect thereto in that form as the board may require. Failure to maintain records will constitute a misdemeanor punishable as provided in Section 8402."]
  -- CA:8303@RTC8303.2000105343
  | .inspectionCA8303 =>
    ["All records required by this chapter shall be available at all times for the inspection of the board or its representatives."]
  -- CA:8304@RTC8304.2000105343
  | .underOathCA8304 =>
    ["Upon demand of the board or its representatives a highway vehicle operator/fueler, industrial user, pipeline operator, supplier, train operator, and vessel operator shall furnish a statement under oath reflecting the contents of any records kept by the highway vehicle operator/fueler, industrial user, pipeline operator, supplier, train operator, and vessel operator with respect to the matters specified in this chapter."]
  -- CA:8352.2@RTC8352.2.19731153
  | .transportCA8352_2 =>
    ["Subject to the provisions of this chapter, the money deposited to the credit of the Motor Vehicle Fuel Account shall be transferred to the State Transportation Fund, which is hereby created, as provided in this chapter."]
  -- CA:8352@RTC8352.200422798
  | .appropriationCA8352 =>
    ["Subject to the provisions of any budget bill heretofore or hereafter enacted, the money deposited to the credit of the Motor Vehicle Fuel Account is hereby appropriated for expenditure, allocation, or transfer as provided in this chapter."]
  -- CA:8352.9@RTC8352.9.19741134
  | .reportCostCA8352_9 =>
    ["The Controller shall withhold from any funds transferred pursuant to any section of this chapter an amount equal to the cost, as determined by the Department of Transportation, to the State Highway Account for preparing any report needed in order to establish the appropriate amount of any such transfer. He shall transfer such amounts withheld to the State Highway Account in the State Transportation Fund."]
  -- CA:8353@RTC8353.198332378
  | .monthlyCA8353 =>
    ["By the 28th day of each calendar month, the balance remaining to the credit of the Motor Vehicle Fuel Account at the close of business on the 23rd day of the same month, after payments of refunds and administration and enforcement, as provided for in Section 8352.1, shall, on order of the Controller, be transferred to the Highway Users Tax Account in the Transportation Tax Fund."]
  -- CA:8359@RTC8359.198756162
  | .advanceCA8359 =>
    ["The board may, without at the time furnishing vouchers and itemized statements, draw from the Motor Vehicle Fuel Account a sum not to exceed five thousand dollars ($5,000). The sum so drawn shall be used as a revolving fund where cash advances are necessary."]
  -- CA:8360@RTC8360.198756163
  | .expensesCA8360 =>
    ["The board may pay out of the appropriations made to it from the Motor Vehicle Fuel Account all expenses incurred in the prosecution before any court of this state of any person charged with the violation of this part."]
  -- CA:8403@RTC8403.2000105348
  | .licenseOffenseCA8403 =>
    ["It is unlawful for any person, firm, association, or corporation, or any officer or agent thereof, to conduct any activities requiring a license under this part without a license or after a license has been surrendered, canceled, or revoked. Any violation of this section is subject to the same punishment as is prescribed in Section 8402."]
  -- CA:8500@RTC8500.19978781
  | .definitionsCA8500 =>
    ["Except when the context otherwise requires, the definitions given in this chapter govern the construction of this chapter."]
  -- CA:8502@RTC8502.2000105349
  | .regionalRateCA8502 =>
    ["The commission may impose, in addition to any other tax authorized by this division, a tax on the privilege of selling within the region, motor vehicle fuel, as defined by Section 7326. The tax shall not apply to motor vehicle fuel used to power aircraft. The tax shall be levied at a rate established by the commission, but not exceeding ten cents ($0.10) per gallon. Commencing on January 1 of the year following the election approving the tax, the tax may be imposed for a period not to exceed 20 years."]
  -- CA:8505@RTC8505.19978781
  | .countyCA8505 =>
    ["Upon approval of the measure by the margin of voters within the region voting at a local election as determined necessary by the California Constitution or other applicable statutory provisions, the commission may impose the tax in all counties in the region in which the measure appeared on the ballot."]
  -- CA:8506@RTC8506.19978781
  | .contractCA8506 =>
    ["The commission shall contract with the State Board of Equalization for the administration of any tax imposed under this chapter, and the board shall be reimbursed for its actual cost in the administration of the tax and for its actual cost of preparation to administer the tax based upon an independent audit."]
  -- CA:8508@RTC8508.19978781
  | .twoTransfersCA8508 =>
    ["After deducting its cost of administering the tax, the State Board of Equalization shall periodically transmit the net revenues to the commission as promptly as possible. Transmittal of those revenues shall be made at least twice in each calendar quarter."]
  -- CA:8509@RTC8509.19978781
  | .expenseCA8509 =>
    ["The net revenues received by the commission shall be expended only in accordance with the regional transportation expenditure plan adopted pursuant to Section 8503, except that the commission may deduct from those revenues funds to reimburse it for expenses incurred in the initial implementation of this chapter, and thereafter, its cost of administration, not to exceed 1 percent of annual net revenues."]
  -- CA:8510@RTC8510.19978781
  | .sponsorCA8510 =>
    ["In order to be eligible for funds derived from the tax, project sponsors shall comply with all applicable commission rules and regulations including, but not limited to, those adopted pursuant to Section 66516 of the Government Code and Sections 99244 and 99246 of the Public Utilities Code. In consultation with cities, counties, transit operators, congestion management agencies, and other interested groups, the commission shall also develop and implement a program to ensure that project sponsors expend funds derived from the tax in an efficient and effective manner. No operating or maintenance funding provided from the tax shall be used to supplant any funds within the discretionary control of the recipient agency that are used for existing transportation operating or maintenance activities."]
  -- CA:8511@RTC8511.19978781
  | .oversightCA8511 =>
    ["The commission’s regional transportation expenditure plan shall include a process of ensuring periodic public review of the progress of the regional transportation expenditure plan and citizen oversight."]
  -- CA:8512@RTC8512.19978781
  | .amendPlanCA8512 =>
    ["The commission may, by a two-thirds vote, amend the regional transportation expenditure plan after a minimum of two public hearings in accordance with Section 8511. Any amendment shall comply with all of the requirements for the plan prescribed by this chapter."]
  -- CA:8515@RTC8515.19978781
  | .issuanceCA8515 =>
    ["Limited tax bonds shall be issued pursuant to a resolution adopted at any time by a two-thirds vote of the commission. Each resolution shall provide for the issuance of bonds in the amounts as may be necessary, until the full amount of bonds authorized have been issued. The full amount of bonds may be divided into two or more series and different dates of payment fixed for the bonds of each series. A bond need not mature on its anniversary date."]
  -- CA:8517@RTC8517.19978781
  | .interestCA8517 =>
    ["The bonds shall bear interest at a rate or rates not exceeding the maximum allowable by law, payable at intervals determined by the commission, except that the first interest payable on the bonds, or any series thereof, may be for any period not exceeding one year, as determined by the commission."]
  -- CA:8518@RTC8518.19978781
  | .earlyRedemptionCA8518 =>
    ["In the resolution authorizing the issuance of the bonds, the commission may also provide for the call and redemption of the bonds prior to maturity at the times and prices and upon other terms as specified. However, no bond is subject to call or redemption prior to maturity, unless it contains a recital to that effect or unless a statement to that effect is printed."]
  -- CA:8519@RTC8519.19978781
  | .paymentCA8519 =>
    ["The principal of, and interest on, the bonds shall be payable in lawful money of the United States at the office of the treasurer of the commission, or at other places as may be designated, or at both the office and other places at the option of the holders of the bonds."]
  -- CA:8522@RTC8522.19978781
  | .deliveryCA8522 =>
    ["Delivery of any bonds may be made at any place either inside or outside the state, and the purchase price may be received in cash or bank credits."]
  -- CA:8523@RTC8523.19978781
  | .bondFundCA8523 =>
    ["All accrued interest and premiums received on the sale of the bonds shall be placed in the fund to be used for the payment of the principal of, and interest on, the bonds, and the remainder of the proceeds of the bonds shall be placed in the treasury of the commission and applied to secure the bonds or for the purposes for which the debt was incurred. However, when the purposes have been accomplished, any money remaining shall be either (a) transferred to the fund to be used for the payment of principal of, and interest on, the bonds or (b) placed in a fund to be used for the purchase of the outstanding bonds in the open market at prices and in the manner, either at public or private sale or otherwise, as determined by the commission. Bonds so purchased shall be canceled immediately."]
  -- CA:8526@RTC8526.19978781
  | .investmentCA8526 =>
    ["Any bonds issued under this chapter are legal investment for all trust funds; for the funds of insurance companies, commercial and savings banks, and trust companies; and for state school funds; and whenever any money or funds may, by any law now or hereafter enacted, be invested in bonds of cities, counties, school districts, or other districts within the state, that money or those funds may be invested in the bonds issued under this chapter, and whenever bonds of cities, counties, school districts, or other districts within the state may, by any law now or hereafter enacted, be used as security for the performance of any act or the deposit of any public money, the bonds issued under this chapter may be so used. The provisions of this chapter are in addition to all other laws relating to legal investments and shall be controlling as the latest expression of the Legislature with respect thereto."]
  -- CA:8603@RTC8603.19681217
  | .vehiclesCA8603 =>
    ["As used in this part “motor vehicle” includes every self-propelled vehicle operated or suitable for operation on the highway, except a vehicle used exclusively upon stationary rails or tracks."]
  -- CA:8606@RTC8606.1994120049
  | .personCA8606 =>
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, corporation, estate, trust, business trust, receiver, syndicate, this state, any county, city and county, municipality, district, or other political subdivision thereof, or any other group or combination acting as a unit."]
  -- CA:8607@RTC8607.19531814
  | .usesCA8607 =>
    ["“Use” includes the placing of fuel into any receptacle on a motor vehicle from which fuel is supplied for the propulsion of the vehicle unless the operator of the vehicle establishes to the satisfaction of the board that the fuel was consumed for a purpose other than the operation of a motor vehicle within this State and, with respect to fuel brought into this State in any such receptacle, the consumption of the fuel in this State. A person placing fuel in a receptacle on a motor vehicle of another who holds a valid use fuel tax permit is not deemed to have used the fuel."]
  -- CA:8611@RTC8611.19531814
  | .saleCA8611 =>
    ["“Sell” includes any transfer of title or possession, exchange, or barter, in any manner or by any means whatsoever, for a consideration."]
  -- CA:8612@RTC8612.19571830
  | .tankCA8612 =>
    ["“Fuel tank” means any receptacle on a motor vehicle from which fuel is supplied for the propulsion of the vehicle, exclusive of a cargo tank even though fuel is withdrawn directly therefrom for the propulsion of the vehicle."]
  -- CA:8613@RTC8613.19701509
  | .naturalCA8613 =>
    ["“Natural gas” means naturally occurring mixtures of hydrocarbon gases and vapors consisting principally of methane, whether in gaseous or liquid form."]
  -- CA:8615@RTC8615.19701509
  | .standardCA8615 =>
    ["“Standard pressure and temperature” means 14.73 pounds of pressure per square inch at 60° Fahrenheit."]
  -- CA:8619@RTC8619.199555516
  | .interstateCA8619 =>
    ["“Interstate user” includes any person who uses fuel in the propulsion of a motor vehicle in this state and who operates the motor vehicle within and without the state or the United States."]
  -- CA:8653.1@RTC8653.1.19671682
  | .forestCA8653_1 =>
    ["No tax shall be imposed on any user with respect to fuel used in the operation of a motor vehicle on any highway which is under the jurisdiction of the United States Department of Agriculture and with respect to the use of such highway the user pays, or contributes to, the cost of construction or maintenance thereof pursuant to an agreement with, or permission of, the United States Department of Agriculture."]
  -- CA:8653@RTC8653.19681217
  | .offRoadCA8653 =>
    ["No tax shall be imposed upon any user with respect to that fuel which the user establishes to the satisfaction of the board is used in the operation of a motor vehicle off the highway."]
  -- CA:8691@RTC8691.199555520
  | .interstateRuleCA8691 =>
    ["Effective on and after January 1, 1996, Chapter 2 (commencing with Section 9405) of Part 3.5 shall apply to all interstate users."]
  -- CA:8701@RTC8701.199555521
  | .permitCA8701 =>
    ["Every person desiring to become a user of fuel within this state shall secure a use fuel tax permit."]
  -- CA:8703@RTC8703.1984193114
  | .userIssuanceCA8703 =>
    ["On receipt of an application and after the deposit of such security as the board may require pursuant to Section 8951, the board shall issue to the applicant a use fuel tax permit authorizing the applicant to become a user of fuel taxable under this part. The permit is valid until canceled or revoked."]
  -- CA:8704@RTC8704.19551782
  | .revokeUserCA8704 =>
    ["Whenever any user fails to comply with any provision of this part or any rule or regulation of the board prescribed and adopted under this part, the board upon hearing, after giving the user at least 10 days’ notice in writing specifying the time and place of hearing and requiring him to show cause why his permit should not be revoked, may revoke the permit held by him. The notice may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:8705@RTC8705.19551782
  | .unlawfulUserCA8705 =>
    ["It is unlawful for any person whose permit has been canceled or revoked to operate as a user of fuel in this State until he has fully complied with the provisions of this part and has been issued a new permit or his permit has been reinstated."]
  -- CA:8706@RTC8706.19551782
  | .impoundCA8706 =>
    ["The board or its authorized representatives may impound the vehicles of a user whose permit has been revoked and who continues to use fuel after having been duly notified by the board of the revocation. The board or its representatives may retain possession of the vehicles until the user fully complies with the provisions of this part and all costs incurred in connection with the impounding or storage of the vehicles have been paid."]
  -- CA:8707@RTC8707.1988102910
  | .restorePermitCA8707 =>
    ["Subsequent to the revocation of the permit of a user the board shall reinstate the permit when the user pays the amount of excise tax determined, together with interest and penalties, fully complies with the provisions of this part, and pays a fee of fifty dollars ($50) to the board for reinstatement. The fee shall not be subject to refund except as provided in Section 9151."]
  -- CA:8711@RTC8711.19531814
  | .permitCA8711 =>
    ["Every person desiring to become a vendor shall first secure a vendor use fuel tax permit."]
  -- CA:8713@RTC8713.19531814
  | .vendorIssuanceCA8713 =>
    ["On receipt of an application the board shall issue to the applicant a vendor use fuel tax permit authorizing him to become a vendor of fuel taxable under this part. The permit is valid until canceled, suspended, or revoked."]
  -- CA:8714@RTC8714.199015288
  | .vendorRevocationCA8714 =>
    ["Whenever any vendor fails to comply with any provision of this part or any rule or regulation of the board prescribed and adopted under this part, relating to fuel vendors, the board upon hearing, after giving the vendor at least 10 days’ notice in writing specifying the time and place of hearing and requiring the vendor to show cause why his or her permit should not be revoked, may revoke or suspend the permit held by the vendor. The board shall give to the person written notice of the suspension or revocation of his or her permit. The notices may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination. The board shall not issue a new permit to a vendor whose permit has been revoked or reinstate the permit of a vendor whose permit has been suspended or revoked unless it is satisfied that he or she will comply with the provisions of this part and the rules and regulations of the board, and the vendor pays to the board a fee of fifty dollars ($50) for the reinstatement or issuance of a permit. The fee shall not be subject to refund except as provided in Section 9151."]
  -- CA:8715@RTC8715.19571830
  | .vendorActsCA8715 =>
    ["It is unlawful for any person to operate as a vendor of fuel in this State without a permit or after a permit has been suspended or revoked."]
  -- CA:8734@RTC8734.19531814
  | .receiptDutyCA8734 =>
    ["The board may require vendors to submit at such times as it shall designate copies of the receipts given pursuant to Section 8732."]
  -- CA:8735@RTC8735.19531814
  | .vendorProcedureCA8735 =>
    ["The provisions of Chapters 4 to 9, inclusive, of this part shall apply to any vendor in the same manner as such provisions apply to any user."]
  -- CA:9253@RTC9253.194138
  | .receiptsCA9253 =>
    ["Every user and every person dealing in, transporting, or storing fuel in this State shall keep such records, receipts, invoices, and other pertinent papers with respect thereto in such form as the board may require."]
  -- CA:9254@RTC9254.194138
  | .booksCA9254 =>
    ["The board or its authorized representative may examine the books, papers, records, and equipment of any user or person dealing in, transporting, or storing fuel and may investigate the character of the disposition which the user or person makes of the fuel in order to ascertain whether all excise taxes due under this part are being properly reported and paid."]
  -- CA:9256@RTC9256.194138
  | .dmvInquiryCA9256 =>
    ["Before registering any motor vehicle, the Department of Motor Vehicles shall ascertain from the applicant for registration whether or not the motor vehicle sought to be registered is propelled by a fuel the use of which is subject to the excise tax imposed under this part. If the motor vehicle is propelled by the use of such a fuel, the department shall notify the board."]
  -- CA:9301@RTC9301.1974544
  | .transferWithScheduleCA9301 =>
    ["The board shall transmit all money received by it under this part, except the amounts of overpayments of the fees required by Section 8707 and 8714 of this part, to the State Treasurer to be deposited in the State Treasury to the credit of the Motor Vehicle Fuel Account in the Transportation Tax Fund. The board shall at the same time furnish copies of the schedules covering the transmittals to the Controller."]
  -- CA:9303@RTC9303.1974544
  | .refundFirstCA9303 =>
    ["The Controller shall transfer the balance of all money deposited in the Motor Vehicle Fuel Account in the Transportation Tax Fund under this part, after the payment of refunds, to the Highway Users Tax Account in the Transportation Tax Fund."]
  -- CA:9351@RTC9351.199491216
  | .useOffenseCA9351 =>
    ["Any person who places or causes to be placed fuel into a receptacle on a motor vehicle from which receptacle fuel is supplied for the propulsion of the vehicle, or who acquires fuel outside this state and uses the fuel for the propulsion of a motor vehicle within this state, is guilty of a misdemeanor unless that person is a vendor and collects the tax as provided under Section 8732 or 8736 or that person is a user who holds a valid use fuel tax permit, or is excluded from that requirement under Section 8608, and uses the fuel placed in the receptacle. He or she shall be fined for each offense not less than one hundred dollars ($100) and not more than one thousand dollars ($1,000), or be imprisoned for not exceeding six months in the county jail, or be subject to both fine and imprisonment in the discretion of the court."]
  -- CA:9352@RTC9352.19831092370
  | .reportsCA9352 =>
    ["Any person who fails or refuses to file any return required to be made, or who fails or refuses to furnish a supplemental return or other data required by the board is guilty of a misdemeanor and subject to a fine of not exceeding one thousand dollars ($1,000) for each offense."]
  -- CA:9353@RTC9353.1963556
  | .falseReturnCA9353 =>
    ["Any person required to make, render, sign, or verify any return who makes any false or fraudulent return with intent to defeat or evade the determination required by law to be made is guilty of a misdemeanor. He shall for each offense be fined not less than three hundred dollars ($300) and not more than five thousand dollars ($5,000), or be imprisoned for not exceeding one year in the county jail, or be subject to both fine and imprisonment in the discretion of the court."]
  -- CA:9354@RTC9354.194138
  | .residualCA9354 =>
    ["Any violation of the provisions of this part, except as otherwise provided, is a misdemeanor and is punishable as such."]
  -- CA:9405@RTC9405.20055194
  | .supersedeCA9405 =>
    ["This chapter shall be administered in conjunction with the IFTA, the Use Fuel Tax Law (Part 3 (commencing with Section 8601)), and the Diesel Fuel Tax Law (Part 31 (commencing with Section 60001)). Whenever the Use Fuel Tax Law or the Diesel Fuel Tax Law is inconsistent with the IFTA or this chapter, the IFTA or this chapter shall prevail except where prohibited by the California Constitution or United States Constitution."]
  -- CA:9410@RTC9410.199555538
  | .contractorCA9410 =>
    ["“Contractor” includes a subcontractor."]
  -- CA:9411@RTC9411.20055196
  | .agreementCA9411 =>
    ["“IFTA” means the International Fuel Tax Agreement. The International Fuel Tax Agreement consists of the Articles of Agreement, the Procedures Manual, the Audit Manual, as amended from time to time."]
  -- CA:9425@RTC9425.199555538
  | .refundLaterCA9425 =>
    ["The exemptions in Chapter 2 (commencing with Section 8651) of Part 3 do not apply to IFTA-required returns. However, the exempt use shall be refunded under the refund provisions in Chapter 6 (commencing with Section 9151) of Part 3."]
  -- CA:9432@RTC9432.20055198
  | .reserveCA9432 =>
    ["The board shall transmit all moneys received by it under this chapter to the Treasurer to be deposited in the State Treasury. The board in accordance with the Treasurer shall set up a reserve account in the State Treasury to disburse those moneys as needed. After distribution payments to other jurisdictions and refunds authorized by the IFTA, the balance remaining in the reserve account shall be transferred, except as provided in Section 9433, to the Motor Vehicle Fuel Account in the Transportation Tax Fund."]
  -- CA:9433@RTC9433.199555538
  | .administrationCA9433 =>
    ["The fees paid for licenses and decals issued under Section 9420 shall be deposited in a reserve account in the State Treasury and shall, upon appropriation by the Legislature, be used for administration of the IFTA program."]
  -- CA:9502.5@RTC9502.5.19817903
  | .valleyCA9502_5 =>
    ["If the countywide tax is imposed within the County of Los Angeles, the portion of the proceeds of the tax allocated and spent within the boundaries of the San Fernando Valley Statistical Area, as defined in Section 11093 of the Government Code, shall be not less, on a percentage basis, than the percent that the population of the San Fernando Valley Statistical Area is of the total population of Los Angeles County."]
  -- CA:9505@RTC9505.1982158924
  | .countyTransfersCA9505 =>
    ["After deducting its cost in administering the tax, the State Board of Equalization shall transmit the net revenues to the county periodically as promptly as possible for distribution in accordance with the allocation agreement between the county and cities. The transmittals from the Board of Equalization to counties and the transmittal from counties to cities shall be made at least twice in each calendar quarter."]
  -- CA:9506@RTC9506.199555540
  | .ordinanceCA9506 =>
    ["The ordinance shall include provisions identical to those contained in Part 2 (commencing with Section 7301), Part 3 (commencing with Section 8601), and Part 31 (commencing with Section 60001), except that the name of the county as the taxing agency shall be substituted for that of the state."]
end TaxLaw.SingleDecisionsRecordedFuelFrom7318Law
