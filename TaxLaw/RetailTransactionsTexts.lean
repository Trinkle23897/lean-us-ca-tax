import TaxLaw.VehicleInBothTaxSystems
namespace TaxLaw.RetailTransactionsLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | project
  | marketAct
  | certifiedSystems
  | delegates
  | ownLaw
  | toJoin
  | accord
  | party
  | twoActivities
  | ads
  | fees
  | delivery
  | carBroker
  | marketTest
  | marketRetailer
  | marketDealer
  | sellerAndMarket
  | ownOutlet
  | transferred
  | oldAllowance
  | marketCommencement
  | receiptsPresumed
  | deliveryPresumed
  | saleCredential
  | useCredential
  | saleDocument
  | useDocument
  | leaseSale
  | leasePurchase
  | carAuction
  | misused
  | changed
  | stored
  | mixSale
  | mixPurchase
  | excise
  | carried
  | nonLocal
  | yearInState
  | serviceman
  | mustApply
  | misuseNotice
  | mustIssue
  | reissue
  | renewal
  | municipalList
  | localNumber
  | suspension
  | refuse
  | unlicensed
  | ultimate
  | inactiveSeller
  | marketPlace
  | tradeShow
  | verifiedVendor
  | foodTruck
  | feedSale
  | flowers
  | supportCategories
  | providerTax
  | collectAtSource
  | planSales
  | stateProvider
  | supportInactive
  | defaultAssessment
  | keepRecords
  | mayExamine
  | supportPrepayment
  | mustApprove
  | ceases
  | quality
  | dieselSold
  | dieselUsed
  | qualifiedAgriculture
  | certifiedDiesel
  | emissions
  | definitions
  | motorVehicle
  | watercraft
  | aircraft
  | notified
  | guide
  | endOfLease
  | autoSold
  | boatSold
  | commercialSeller
  | privateParty
  | useDue
  | vehicleFiled
  | trailerFiled
  | vesselFiled
  | dealerFiling
  | certificateToRegister
  | bodyExclusion
  | tireRate
  | highwayRubber
  | publicService
  | heavySale
  | heavyBase
  | roadUse
  | loadAndPeriod
  | roadRelief
  | fuelEconomy
  | earlierElectronics
  | olderDelivery
  | priorResident
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:6025@RTC6025.20037021
  | .project =>
    ["This chapter shall be known as and referred to as the “Streamlined Sales Tax Project.”"]
  -- CA:6040@RTC6040.201952
  | .marketAct =>
    ["This chapter shall be known as and referred to as the Marketplace Facilitator Act."]
  -- CA:6026@RTC6026.20037021
  | .certifiedSystems =>
    ["For purposes of this act:",
     "(a) “Agreement” means the Streamlined Sales and Use Tax Agreement.",
     "(b) “Board” means the board of governance, as defined in this act, or the board’s designee.",
     "(c) “Certified automated system” means software certified jointly by the states that are signatories to the agreement to calculate the tax imposed by each jurisdiction on a transaction, determine the amount of tax to remit to the appropriate state, and maintain a record of the transaction.",
     "(d) “Certified service provider” means an agent certified jointly by the states that are signatories to the agreement to perform all of the seller’s sales tax functions.",
     "(e) “Person” means an individual, trust, estate, fiduciary, partnership, limited liability company, limited liability partnership, corporation, or any other legal entity.",
     "(f) “Sales tax” means the tax levied by Chapter 2 (commencing with Section 6051) of Part 1 of Division 2 of the Revenue and Taxation Code.",
     "(g) “Purchaser” means a person to whom a sale of tangible personal property is made or to whom a service is provided.",
     "(h) “Seller” means any person making sales, leases, or rentals of personal property of services.",
     "(i) “Sourcing” means determining the tax situs of a transaction.",
     "(j) “State” means any state of the United States and the District of Columbia.",
     "(k) “Signatory state” means a state that has entered into the agreement.",
     "(l) “Use tax” means the tax levied by Chapter 3 (commencing with Section 6201) of Part 1 of Division 2 of the Revenue and Taxation Code."]
  -- CA:6027@RTC6027.20037021
  | .delegates =>
    ["(a) There is created in state government a Board of Governance consisting of two Members of the Senate chosen by the Senate Committee on Rules, one of whom shall belong to the majority party and one of whom shall belong to the minority party, two Members of the Assembly chosen by the Speaker of the Assembly, one of whom shall belong to the majority party and one of whom shall belong to the minority party, one member of the State Board of Equalization, one member of the Franchise Tax Board, and one member of the Governor’s Department of Finance.",
     "(b) The board may represent this state in all meetings, limited only to those states that are also authorized by statute to enter into the agreement. The board shall vote on behalf of this state and shall represent the position of this state in all matters relating to the adoption of or amendments to the agreement.",
     "(c) The board shall report quarterly to the Assembly and Senate Revenue and Taxation Committees on the board’s progress in negotiating the agreement and shall recommend to the committees the state statutes required to be added, amended, or otherwise modified for purposes of substantially complying with the agreement."]
  -- CA:6028@RTC6028.20037021
  | .ownLaw =>
    ["The state’s decision to join the Streamlined Sales Tax Project shall not invalidate, amend, or otherwise modify, in whole or in part, any provision of the law of this state. Implementation of any provision of the agreement in this state, whether adopted before, at, or after this state’s adoption of the agreement, shall be exclusively done by a separate act or acts of the Legislature."]
  -- CA:6029@RTC6029.20037021
  | .toJoin =>
    ["The board may not enter into the agreement unless the agreement requires each state to abide by the following requirements:",
     "(a) The agreement shall set restrictions to limit over time the number of state rates.",
     "(b) The agreement shall establish uniform standards for the following:",
     "(1) The sourcing of transactions to taxing jurisdictions.",
     "(2) The administration of exempt sales.",
     "(3) Sales and use tax returns and remittances.",
     "(c) The agreement shall provide a central electronic registration system that allows a seller to register to collect and remit sales and use taxes for all signatory states.",
     "(d) The agreement shall provide that registration with the central registration system and the collection of sales and use taxes in the signatory states does not by itself determine whether the seller has nexus with a state for any tax.",
     "(e) The agreement shall provide for reduction of the burdens of complying with local sales and use taxes through the following:",
     "(1) Restricting variances between the state and local taxes bases.",
     "(2) Requiring states to administer any sales and use taxes levied by local jurisdictions within the state so that sellers collecting and remitting these taxes will not have to register or file returns with, remit funds to, or be subject to independent audits from local taxing jurisdictions.",
     "(3) Restricting the frequency of changes in local sales and use tax rates and setting effective dates for the application of local jurisdictional boundary changes to local sales and use taxes.",
     "(4) Providing notice of changes in local sales and use tax rates and of changes in the boundaries of local taxing jurisdictions.",
     "(f) The agreement shall outline any monetary allowances that are to be provided by the states to sellers or certified service providers. The agreement shall allow for a joint public and private sector study of the compliance cost on sellers and certified service providers to collect sales and use taxes or state and local governments under various levels of complexity.",
     "(g) The agreement shall require each state to certify compliance with the terms of the agreement prior to joining and to maintain compliance, under the laws of the member state, with all provisions of the agreement while a member.",
     "(h) The agreement shall require each state to adopt a uniform policy for certified service providers that protects the privacy of consumers and maintains the confidentiality of tax information.",
     "(i) The agreement shall provide for the appointment of an advisory council of private sector representatives and an advisory council of nonmember state representatives to consult with in the administration of the agreement."]
  -- CA:6030@RTC6030.20037021
  | .accord =>
    ["The agreement is an accord among individual cooperating sovereigns in furtherance of their governmental functions. The agreement provides a mechanism among the member states to establish and maintain a cooperative, simplified system for the application and administration of sales and use taxes under the duly adopted law of each member state."]
  -- CA:6031@RTC6031.20037021
  | .party =>
    ["(a) The agreement shall bind and inure only to the benefit of this state and the other member states. No person, other than a member state, is an intended beneficiary of the agreement. Any benefit to a person other than a state is established by the law of this state and the other member states and not by the terms of the agreement.",
     "(b) Consistent with subdivision (a), no person shall have any cause of action or defense under the agreement or by virtue of this state’s decision to join the Streamlined Sales Tax Project. No person may challenge, in any action brought under any provision of law, any action or inaction by any department, agency, or other instrumentality of this state, or any political subdivision of this state on the ground that the action or inaction is inconsistent with the agreement.",
     "(c) No law of this state, or the application thereof, may be declared invalid as to any person or circumstance on the ground that the provision or application is inconsistent with the agreement."]
  -- CA:6041@RTC6041.20214211
  | .twoActivities =>
    ["For purposes of this chapter, the following definitions shall apply:",
     "(a) “Marketplace” means a physical or electronic place, including, but not limited to, a store, booth, internet website, catalog, television or radio broadcast, or a dedicated sales software application, where a marketplace seller sells or offers for sale tangible personal property for delivery in this state regardless of whether the tangible personal property, marketplace seller, or marketplace has a physical presence in this state.",
     "(b) “Marketplace facilitator” means a person who contracts with marketplace sellers to facilitate for consideration, regardless of whether deducted as fees from the transaction, the sale of the marketplace seller’s products through a marketplace operated by the person or a related person and who does both of the following:",
     "(1) Directly or indirectly, through one or more related persons, engages in any of the following:",
     "(A) Transmitting or otherwise communicating the offer or acceptance between the buyer and seller.",
     "(B) Owning or operating the infrastructure, electronic or physical, or technology that brings buyers and sellers together.",
     "(C) Providing a virtual currency that buyers are allowed or required to use to purchase products from the seller.",
     "(D) Software development or research and development activities related to any of the activities described in paragraph (2), if such activities are directly related to a marketplace operated by the person or a related person.",
     "(2) Directly or indirectly, through one or more related persons, engages in any of the following activities with respect to the marketplace seller’s products:",
     "(A) Payment processing services.",
     "(B) Fulfillment or storage services.",
     "(C) Listing products for sale.",
     "(D) Setting prices.",
     "(E) Branding sales as those of the marketplace facilitator.",
     "(F) Order taking.",
     "(G) Providing customer service or accepting or assisting with returns or exchanges.",
     "(c) “Marketplace seller” means a person who has an agreement with a marketplace facilitator and makes retail sales of tangible personal property through a marketplace owned, operated, or controlled by a marketplace facilitator, even if that person would not have been required to hold a seller’s permit or permits, or required to collect the taxes imposed pursuant to Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201), or a fee administered pursuant to Part 30 (commencing with Section 55001), had the sale not been made through that marketplace."]
  -- CA:6041.1@RTC6041.1.2019342
  | .ads =>
    ["Newspapers, internet websites, and other entities that advertise tangible personal property for sale, refer purchasers to the seller by telephone, internet link, or other similar means to complete the sale, and do not participate further in the sale are not facilitating a sale under this chapter."]
  -- CA:6041.2@RTC6041.2.2025171
  | .fees =>
    ["For purposes of this chapter, the following shall apply:",
     "(a) A person is related to another person if both persons are related to each other pursuant to Section 267(b) of the Internal Revenue Code and the regulations thereunder.",
     "(b) (1) A “fee administered pursuant to Part 30 (commencing with Section 55001)” shall include a charge pursuant to the Lead-Acid Battery Recycling Act of 2016 (Article 10.5 (commencing with Section 25215) of Chapter 6.5 of Division 20 of the Health and Safety Code), a lumber products assessment pursuant to Article 9.5 (commencing with Section 4629) of Chapter 8 of Part 2 of Division 4 of the Public Resources Code, a fee imposed pursuant to the Electronic Waste Recycling Act of 2003 (Chapter 8.5 (commencing with Section 42460) of Part 3 of Division 30 of the Public Resources Code), and a California tire fee pursuant to Article 5 (commencing with Section 42885) of Chapter 17 of Part 3 of Division 30 of the Public Resources Code.",
     "(2) A “fee administered pursuant to Part 30 (commencing with Section 55001)” shall not include the fee administered pursuant to Part 21.1 (commencing with Section 42100)."]
  -- CA:6041.5@RTC6041.5.2019344
  | .delivery =>
    ["(a) Notwithstanding Section 6041, a person that is a delivery network company is not a marketplace facilitator for purposes of this chapter.",
     "(b) For purposes of this section, all of the following definitions shall apply:",
     "(1) “Delivery network company” means a business entity that maintains an internet website or mobile application used to facilitate delivery services for the sale of local products.",
     "(2) “Delivery services” means the pickup of one or more local products from a local merchant and delivery of the local products to a customer. “Delivery services” do not include any delivery requiring over 75 miles of travel from the local merchant to the customer.",
     "(3) “Local merchant” means a third-party merchant, including, but not limited to, a kitchen, restaurant, grocery store, retail store, convenience store, or business of another type, that is not under common ownership or control with the delivery network company.",
     "(4) “Local product” means any item, including food, other than freight, mail, or a package to which postage has been affixed.",
     "(c) Notwithstanding subdivision (a), a delivery network company that meets the definition set forth in subdivision (b) of Section 6041 may elect, in a reasonable manner and duration prescribed by the department, to be deemed a marketplace facilitator pursuant to this chapter. Consistent with this section, the department shall adopt regulations that establish the criteria for obtaining and retaining an election to be a marketplace facilitator pursuant to this subdivision."]
  -- CA:6041.6@RTC6041.6.20222281
  | .carBroker =>
    ["(a) Notwithstanding Section 6041, a person that is a vehicle rental broker is not a marketplace facilitator with respect to the facilitation, for a commission, fee, or other consideration, of a passenger vehicle rental on behalf of a rental company that is not a related person for purposes of this chapter.",
     "(b) For purposes of this section, the following definitions apply:",
     "(1) “Optional accessory” includes, but is not limited to, a child seat, a GPS navigation system, snow chains or other traction device, and a ski rack.",
     "(2) “Passenger vehicle” has the same meaning as defined in Section 465 of the Vehicle Code.",
     "(3) “Passenger vehicle rental” means any lease of a passenger vehicle, including any optional accessory, which is classified as a “continuing sale” and a “continuing purchase” in accordance with Sections 6006.1 and 6010.1.",
     "(4) “Rental company” means a person or entity in the business of leasing passenger vehicles to the public and that is registered with the department under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201).",
     "(5) “Vehicle rental broker” means a person that facilitates, for a commission, fee, or other consideration, passenger vehicle rentals through an online marketplace owned, operated, or controlled by the person or a related person."]
  -- CA:6042@RTC6042.20214213
  | .marketTest =>
    ["A marketplace facilitator shall be considered the seller, retailer, and dealer for each sale facilitated through its marketplace for purposes of determining whether the marketplace facilitator is required to register with the department under Chapter 2 (commencing with Section 6051), Chapter 3 (commencing with Section 6201), or under any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001), in addition to each sale for which the marketplace facilitator is the seller, retailer, dealer, or any combination of the three, under Chapter 1 (commencing with Section 6001), or any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001)."]
  -- CA:6043@RTC6043.201952
  | .marketRetailer =>
    ["A marketplace facilitator that is registered with the department or required to register with the department under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201) and that facilitates a retail sale of tangible personal property by a marketplace seller is the retailer selling or making the sale of the tangible personal property sold through its marketplace for purposes of this part."]
  -- CA:6043.1@RTC6043.1.20214214
  | .marketDealer =>
    ["A marketplace facilitator that is registered with the department or required to register with the department under any law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001) and that facilitates a retail sale of tangible personal property by a marketplace seller is the retailer or dealer or both for purposes of collecting and remitting any fee imposed on the consumer in regards to that retail sale."]
  -- CA:6044@RTC6044.201952
  | .sellerAndMarket =>
    ["For purposes of determining the total combined sales of tangible personal property for delivery in this state pursuant to Section 6203:",
     "(a) A marketplace facilitator shall include all sales of tangible personal property for delivery in this state, including sales made on its own behalf and by all related persons and sales facilitated on behalf of marketplace sellers.",
     "(b) A marketplace seller shall include all sales of tangible personal property for delivery in this state, including sales made on its own behalf and sales facilitated through any marketplace facilitator’s marketplace."]
  -- CA:6045@RTC6045.20214215
  | .ownOutlet =>
    ["A marketplace seller shall register with the department under Chapter 2 (commencing with Section 6051), Chapter 3 (commencing with Section 6201), or any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001), as required, for retail sales made on its own behalf and not facilitated through a registered marketplace facilitator."]
  -- CA:6046@RTC6046.20214216
  | .transferred =>
    ["If the marketplace facilitator demonstrates to the satisfaction of the department that the marketplace facilitator has made a reasonable effort to obtain accurate and complete information from an unrelated marketplace seller about a retail sale and that the failure to remit the correct amount of taxes or fees imposed under this part, or under any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001), was due to incorrect or incomplete information provided to the marketplace facilitator by the unrelated marketplace seller, then the marketplace facilitator shall be relieved of liability for the taxes or fees for that retail sale. This section does not apply with regard to a retail sale for which the marketplace facilitator is the retailer selling or making the sale of the tangible personal property on its own behalf or if the marketplace facilitator and marketplace seller are related. Where a marketplace facilitator is relieved of liability for the taxes or fees on a retail sale under this section, the marketplace seller is the retailer for that retail sale."]
  -- CA:6047@RTC6047.20214217
  | .oldAllowance =>
    ["(a) A marketplace facilitator shall be relieved of the taxes or fees on retail sales facilitated through its marketplace as provided in subdivision (c) if the marketplace facilitator demonstrates to the satisfaction of the department all of the following:",
     "(1) The retail sales were facilitated for a marketplace seller prior to January 1, 2023, through a marketplace of the marketplace facilitator.",
     "(2) The marketplace facilitator is not the marketplace seller.",
     "(3) The marketplace facilitator and the marketplace seller are not related.",
     "(4) The failure to collect sales and use tax or any other fee administered pursuant to Part 30 (commencing with Section 55001) was due to a good faith error other than an error in sourcing the sale pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) or any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001).",
     "(b) To the extent that a marketplace facilitator is relieved of liability for collection of sales and use tax or any other fee administered pursuant to Part 30 (commencing with Section 55001) under this section, the marketplace seller for whom the marketplace facilitator has facilitated the retail sale is also relieved of liability, unless the marketplace seller is the retailer for those retail sales pursuant to Section 6046. The department may determine the manner in which a marketplace facilitator or marketplace seller shall claim the liability relief provided in this section.",
     "(c) The liability relief provided under this section shall not exceed the following percentage of the sum of all sales and use tax and any other fee administered pursuant to Part 30 (commencing with Section 55001) due on sales facilitated by a marketplace facilitator for marketplace sellers, which sales shall not include sales by the marketplace facilitator or persons related to the marketplace facilitators:",
     "(1) For sales facilitated during the fourth quarter of 2019 or during the 2020 calendar year, 7 percent.",
     "(2) For sales facilitated during the 2021 calendar year, 5 percent.",
     "(3) For sales facilitated during the 2022 calendar year, 3 percent.",
     "(d) Nothing in this section shall be construed to relieve any person of liability for collecting but failing to remit to the department sales and use tax or any other fee administered pursuant to Part 30 (commencing with Section 55001)."]
  -- CA:6049.5@RTC6049.5.201952
  | .marketCommencement =>
    ["(a) This chapter shall become operative on October 1, 2019.",
     "(b) The provisions of this chapter are severable. If any provision of this chapter or its application is held invalid, that invalidity shall not affect other provisions or applications that can be given effect without the invalid provision or application."]
  -- CA:6091@RTC6091.194136
  | .receiptsPresumed =>
    ["For the purpose of the proper administration of this part and to prevent evasion of the sales tax it shall be presumed that all gross receipts are subject to the tax until the contrary is established. The burden of proving that a sale of tangible personal property is not a sale at retail is upon the person who makes the sale unless he takes from the purchaser a certificate to the effect that the property is purchased for resale."]
  -- CA:6241@RTC6241.194136
  | .deliveryPresumed =>
    ["For the purpose of the proper administration of this part and to prevent evasion of the use tax and the duty to collect the use tax, it shall be presumed that tangible personal property sold by any person for delivery in this State is sold for storage, use, or other consumption in this State until the contrary is established. The burden of proving the contrary is upon the person who makes the sale unless he takes from the purchaser a certificate to the effect that the property is purchased for resale."]
  -- CA:6092@RTC6092.19662
  | .saleCredential =>
    ["The certificate relieves the seller from liability for sales tax only if taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for in Article 2 (commencing with Section 6066) of this chapter."]
  -- CA:6242@RTC6242.19662
  | .useCredential =>
    ["The certificate relieves the person selling the property from the duty of collecting the use tax only if taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for by Article 2 (commencing with Section 6066) of Chapter 2 of this part."]
  -- CA:6093@RTC6093.194136
  | .saleDocument =>
    ["The certificate shall be signed by and bear the name and address of the purchaser, shall indicate the number of the permit issued to the purchaser, and shall indicate the general character of the tangible personal property sold by the purchaser in the regular course of business. The certificate shall be substantially in such form as the board may prescribe."]
  -- CA:6243@RTC6243.194136
  | .useDocument =>
    ["The certificate shall be signed by and bear the name and address of the purchaser, shall indicate the number of the permit issued to the purchaser, and shall indicate the general character of the tangible personal property sold by the purchaser in the regular course of business. The certificate shall be substantially in such form as the board may prescribe."]
  -- CA:6092.1@RTC6092.1.19791161
  | .leaseSale =>
    ["Notwithstanding any other provision of law, any person, other than a person exempt from payment of use tax in accordance with Section 6352, who leases mobile transportation equipment and who cannot otherwise properly issue a resale certificate may issue such a certificate for the limited purpose of reporting his use tax liability based on fair rental value as provided in subdivision (d) of Section 6094 and subdivision (d) of Section 6244. With respect to matters arising out of mergers or acquisitions, the provisions of this section shall apply to any matters pending before the board on the effective date of this section."]
  -- CA:6243.1@RTC6243.1.19791161
  | .leasePurchase =>
    ["Notwithstanding any other provision of law, any person, other than a person exempt from payment of use tax in accordance with Section 6352, who leases mobile transportation equipment and who cannot otherwise properly issue a resale certificate may issue such a certificate for the limited purpose of reporting his use tax liability based on fair rental value as provided in subdivision (d) of Section 6094 and subdivision (d) of Section 6244.",
     "With respect to matters arising out of mergers or acquisitions, the provisions of this section shall apply to any matters pending before the board on the effective date of this section."]
  -- CA:6092.5@RTC6092.5.20127561
  | .carAuction =>
    ["(a) Every qualified person making any sale of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of any salvage certificate vehicle as defined in Section 11515 of the Vehicle Code, is presumed to be making a sale at retail and not a sale for resale. The presumption may be rebutted by taking a resale certificate from any of the following:",
     "(1) A person that certifies it is licensed, registered, regulated, or certificated under the Health and Safety Code or the Vehicle Code as a dealer or dismantler.",
     "(2) A person that certifies it is licensed, registered, regulated, or certificated under the Business and Professions Code as an automotive repair dealer, or is qualified as a scrap metal processor as described in the Vehicle Code.",
     "(3) A person that certifies it is licensed, registered, regulated, certificated, or otherwise authorized by another state, country, or jurisdiction to do business as a dealer, dismantler, automotive repairer, or scrap metal processor.",
     "(b) A qualified person shall not accept a resale certificate from any person except as provided in subdivision (a).",
     "(c) (1) In addition to the requirements of Sections 6093 and 6243, the certificate shall include the license or registration number of the dealer, dismantler, or automotive repair dealer, as applicable. If the purchaser is not required to hold a seller’s permit because the purchaser makes no sales in this state, the purchaser must include on the certificate a sufficient explanation as to the reason the purchaser is not required to hold a California seller’s permit in lieu of the seller’s permit number. The certificate issued by a purchaser pursuant to this section shall be substantially in such form as the board may prescribe.",
     "(2) A qualified person that does not timely obtain a resale certificate as provided in this section may use alternative methods as prescribed by the board to rebut the presumption provided in subdivision (a).",
     "(d) For the purposes of this section, a “qualified person” means a person making a sale at auction or a dismantler licensed under the Vehicle Code."]
  -- CA:6094.5@RTC6094.5.198414905
  | .misused =>
    ["Except as provided in Sections 6012.8 and 6012.9:",
     "(a) Any person, including any officer or employee of a corporation, who gives a resale certificate for property which he or she knows at the time of purchase is not to be resold by him or her or the corporation in the regular course of business for the purpose of evading payment to the seller of the amount of the tax applicable to the transaction is guilty of a misdemeanor punishable as provided in Section 7153.",
     "(b) Any person, including any officer or employee of a corporation, who gives a resale certificate for property which he or she knows at the time of purchase is not to be resold by him or her or the corporation in the regular course of business is liable to the state for the amount of tax that would be due if he or she had not given such resale certificate. In addition to the tax, the person shall be liable to the state for a penalty of 10 percent of the tax or five hundred dollars ($500) whichever is greater, for each purchase made for personal gain or to evade the payment of taxes."]
  -- CA:6094@RTC6094.198013521
  | .changed =>
    ["(a) If a purchaser who gives a resale certificate makes any use of the property other than retention, demonstration, or display while holding it for sale in the regular course of business, the use shall be taxable to the purchaser under Chapter 3 (commencing with Section 6201) of this part as of the time the property is first used by him, and, except as provided in subdivisions (b), (c), and (d) of this section, the sales price of the property to him shall be the measure of the tax.",
     "(b) If such use is limited to the loan of the property to customers as an accommodation while awaiting delivery of property purchased or leased from the lender or while property is being repaired for customers by the lender, the measure of the tax is the fair rental value of the property for the duration of each loan so made.",
     "(c) If the property is used frequently for purposes of demonstration or display while holding it for sale in the regular course of business and is used partly for other purposes, the measure of the tax is the fair rental value of the property for the period of such other use or uses.",
     "(d) If the property is mobile transportation equipment as defined in Section 6023, and the use is limited to leasing the equipment, the purchaser may elect to pay his use tax measured by the fair rental value, if the election is made on or before the due date of a return for the period in which the equipment is first leased. The election must be made by reporting tax measured by the fair rental value on the return for that period, or in such other manner as the board may prescribe. Tax must thereafter be paid with the return for each reporting period, measured by the fair rental value, whether the equipment is within or without the state. The election may not be revoked with respect to the equipment as to which it is made.",
     "(e) As used in subdivision (d), the term “fair rental value” means the rentals required by the purchaser under the lease except where the board determines that such rentals are nominal. The term shall not include any reimbursement payments made by the lessee to the purchaser for such use tax."]
  -- CA:6244@RTC6244.198013522
  | .stored =>
    ["(a) If a purchaser who gives a resale certificate or purchases property for the purpose of reselling it makes any storage or use of the property other than retention, demonstration, or display while holding it for sale in the regular course of business, the storage or use is taxable as of the time the property is first so stored or used.",
     "(b) If such use is limited to the loan of the property to customers as an accommodation while awaiting delivery of property purchased or leased from the lender or while property is being repaired for customers by the lender, the measure of the tax is the fair rental value of the property for the duration of each loan so made.",
     "(c) If the property is used frequently for purposes of demonstration or display while holding it for sale in the regular course of business and is used partly for other purposes, the measure of the tax is the fair rental value of the property for the period of such other use or uses.",
     "(d) If the property is mobile transportation equipment as defined in Section 6023, and the use is limited to leasing the equipment, the purchaser may elect to pay his use tax measured by the fair rental value, if the election is made on or before the due date of a return for the period in which the equipment is first leased. The election must be made by reporting tax measured by the fair rental value on the return for that period, or in such other manner as the board may prescribe. Tax must thereafter be paid with the return for each reporting period, measured by the fair rental value, whether the equipment is within or without the state. The election may not be revoked with respect to the equipment as to which it is made.",
     "(e) As used in subdivision (d), the term “fair rental value” means the rentals required by the purchaser under the lease except where the board determines that such rentals are nominal. The term shall not include any reimbursement payments made by the lessee to the purchaser for such use tax."]
  -- CA:6095@RTC6095.19833372
  | .mixSale =>
    ["If a purchaser gives a certificate with respect to the purchase of fungible goods, or purchases those goods for resale in the regular course of business, and thereafter commingles these goods with other fungible goods not so purchased but of such similarity that the identity of the constituent goods in the commingled mass cannot be determined, sales from the mass of commingled goods shall be deemed to be sales of the goods so purchased until a quantity of commingled goods equal to the quantity of purchased goods so commingled has been sold. Goods removed from the commingled mass for consumption shall be deemed to be a consumption of goods not so purchased until a quantity of commingled goods equal to the quantity of goods not so purchased has been consumed."]
  -- CA:6245@RTC6245.19833373
  | .mixPurchase =>
    ["If a purchaser gives a certificate with respect to the purchase of fungible goods, or purchases those goods for resale in the regular course of business, and thereafter commingles these goods with other fungible goods not so purchased but of such similarity that the identity of the constituent goods in the commingled mass can not be determined, sales from the mass of commingled goods shall be deemed to be sales of the goods so purchased until a quantity of commingled goods equal to the quantity of purchased goods so commingled has been sold. Goods removed from the commingled mass for consumption shall be deemed to be consumption of goods not so purchased until a quantity of commingled goods equal to the quantity of goods not so purchased has been consumed."]
  -- CA:6245.5@RTC6245.5.20009231.6
  | .excise =>
    ["(a) A person qualified under subdivision (b) may issue a certificate to a retailer with respect to the amount of manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for purposes of subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 when purchasing fuel from the retailer.",
     "(b) A person is qualified for purposes of this section if all of the following conditions are met:",
     "(1) The person was entitled to either a direct refund or credit against his or her income tax for the manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for more than 50 percent of the person’s purchases of fuel during the prior calendar year.",
     "(2) The person’s business remains substantially the same as during the prior calendar year whereby the person expects to be entitled to either a direct refund or credit against his or her income tax for the manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for more than 50 percent of the person’s purchases of fuel.",
     "(3) The person holds a valid California seller’s permit.",
     "(c) A person issuing a certificate for purposes of subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 is liable for use tax on the amount of the manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code if the person used fuel purchased under the certificate in a manner whereby the person is not entitled to a direct refund or credit against his or her income tax of the federal excise tax.",
     "(d) A person liable for the use tax under subdivision (c) of this section shall report and pay that use tax with the return for the reporting period in which the person uses the fuel in such a manner that the person is not entitled to a direct refund or credit against his or her income tax of the federal excise tax."]
  -- CA:6246@RTC6246.1943699
  | .carried =>
    ["It shall be further presumed that tangible personal property shipped or brought to this State by the purchaser was purchased from a retailer on or after July 1, 1935, for storage, use, or other consumption in this State."]
  -- CA:6247@RTC6247.202610361
  | .nonLocal =>
    ["(a) On and after the effective date of this section, it shall be presumed that tangible personal property delivered outside this state to a purchaser known by the retailer to be a resident of this state, as defined in Section 6248, was purchased from a retailer for storage, use, or other consumption in this state and stored, used, or otherwise consumed in this state.",
     "(b) This presumption may be controverted by a written statement, signed by the purchaser or their authorized representative, and retained by the vendor, that the property was purchased for use at a designated point or points outside this state. This presumption may also be controverted by other evidence satisfactory to the California Department of Tax and Fee Administration that the property was not purchased for storage, use, or other consumption in this state."]
  -- CA:6248@RTC6248.202610362
  | .yearInState =>
    ["(a) There shall be a rebuttable presumption that any vehicle, vessel, or aircraft bought outside of this state on or after the effective date of this section, and which is brought into California within 12 months from the date of its purchase, was acquired for storage, use, or other consumption in this state and is subject to use tax if any of the following occurs:",
     "(1) The vehicle, vessel, or aircraft was purchased by a resident of California, as defined in Section 516 of the Vehicle Code.",
     "(A) For purposes of this section, a closely held corporation, partnership, limited partnership, limited liability partnership, or limited liability company shall also be considered a California resident if 50 percent or more of the shares, partnership interests, limited partnership interests, limited liability partnership interests, or limited liability company membership interests are held by shareholders, partners, or members who are residents of California, as defined in Section 516 of the Vehicle Code.",
     "(B) Notwithstanding subparagraph (A), a shell company shall be deemed to be a California resident if any shareholder, partner, member, or beneficial owner is a resident of California, as defined in Section 516 of the Vehicle Code.",
     "(C) For purposes of this section, “shell company” means a closely held corporation, partnership, limited partnership, limited liability partnership, or limited liability company used for the purpose of evading the payment of taxes due under this part. Evidence that an entity is a shell company used for the purpose of evading the tax includes, but is not limited to, any of the following:",
     "(i) It lacks a specific business activity or purpose.",
     "(ii) It fails to maintain a physical location outside California.",
     "(iii) It fails to employ individual persons and provide those persons with Internal Revenue Service Form W-2 wage and tax statements.",
     "(iv) It fails to file federal tax returns or fails to file a required state tax return in a state other than California.",
     "(2) In the case of a vehicle, the vehicle was subject to registration under Chapter 1 (commencing with Section 4000) of Division 3 of the Vehicle Code during the first 12 months of ownership.",
     "(3) In the case of a vessel or aircraft, that vessel or aircraft was subject to property tax in this state during the first 12 months of ownership.",
     "(4) If purchased by a nonresident of California, the vehicle, vessel, or aircraft is used or stored in this state more than one-half of the time during the first 12 months of ownership.",
     "(b) This presumption may be controverted by documentary evidence that the vehicle, vessel, or aircraft was purchased for use outside of this state during the first 12 months of ownership. This evidence may include, but is not limited to, evidence of registration of that vehicle, vessel, or aircraft, with the proper authority, outside of this state.",
     "(c) This section shall not apply to any vehicle, vessel, or aircraft used in interstate or foreign commerce pursuant to regulations prescribed by the department.",
     "(d) The amendments made to this section by the act adding this subdivision shall not apply to any vehicle, vessel, or aircraft that is either purchased, or is the subject of a binding purchase contract that is entered into, on or before the operative date of this subdivision.",
     "(e) Notwithstanding subdivision (a), any aircraft or vessel brought into this state exclusively for the purpose of repair, retrofit, or modification shall not be deemed to be acquired for storage, use, or other consumption in this state if the repair, retrofit, or modification is, in the case of a vessel, performed by a repair facility that holds an appropriate permit issued by the department and is licensed to do business by the city, county, or city and county in which it is located if the city, county, or city and county so requires, or, in the case of an aircraft, performed by a repair station certified by the Federal Aviation Administration or a manufacturer’s maintenance facility.",
     "(f) The presumption set forth in subdivision (a) may be controverted by documentary evidence that the vehicle was brought into this state for the exclusive purpose of warranty or repair service and was used or stored in this state for that purpose for 30 days or less. The 30-day period begins when the vehicle enters this state, includes any time of travel to and from the warranty or repair facility, and ends when the vehicle is returned to a point outside the state. The documentary evidence shall include a work order stating the dates that the vehicle is in the possession of the warranty or repair facility and a statement by the owner of the vehicle specifying dates of travel to and from the warranty or repair facility."]
  -- CA:6249@RTC6249.19631858
  | .serviceman =>
    ["A member of the armed services on active duty who purchases a vehicle prior to the effective date of his discharge shall not be subject to the presumption established by Section 6248. He shall not be deemed to have purchased the vehicle for storage, use or other consumption in this State unless at the time of purchase he intended to use it in this State, such intent resulting from his own determination, rather than from official orders received as a member of the armed services transferring him to this State."]
  -- CA:6066@RTC6066.20009231.4
  | .mustApply =>
    ["(a) Every person desiring to engage in or conduct business as a seller within this state shall file with the board an application for a permit for each place of business. Every application for a permit shall be made upon a form prescribed by the board and shall set forth the name under which the applicant transacts or intends to transact business, the location of his place or places of business, and such other information as the board may require. An application for a permit shall be authenticated in a form or pursuant to methods as may be prescribed by the board. The application shall state that the applicant will actively engage in or conduct business as a seller of tangible personal property.",
     "(b) An application filed pursuant to this section may be filed using electronic media as prescribed by the board.",
     "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:6066.5@RTC6066.5.1980912
  | .misuseNotice =>
    ["At the time the board provides the applicant with an application form, the applicant shall be provided with a written notice in a form prescribed by the board outlining the provisions of Sections 6072 and 6094.5 and the penalties that will accrue to the applicant should the permit be used in a manner which is prohibited by those sections."]
  -- CA:6067@RTC6067.2006538614
  | .mustIssue =>
    ["After compliance with Sections 6066 and 6701 by the applicant, and after giving the applicant the notice required by Section 6066.5, the board shall grant and issue to each applicant a separate permit for each place of business within the state. A permit is not assignable and is valid only for the person in whose name it is issued and for the transaction of business at the place designated therein. It shall at all times be conspicuously displayed at the place for which issued."]
  -- CA:6068@RTC6068.19665
  | .reissue =>
    ["Upon such notification of a change of address as may be required by the board, a permit may be reissued for the new address of a business place of a permitholder without the filing of a new application."]
  -- CA:6069@RTC6069.20095451
  | .renewal =>
    ["A seller whose permit has been previously suspended or revoked shall pay the board a fee of one hundred dollars ($100) for the renewal or issuance of a permit."]
  -- CA:6066.3@RTC6066.3.200347121
  | .municipalList =>
    ["(a) A city, county, or city and county may collect information from persons desiring to engage in business in that jurisdiction for the purposes of selling tangible personal property under this part and shall transmit that information to the board. The information shall be provided to the board in a format to be determined by the board after consulting with the League of California Cities and the California State Association of Counties.",
     "(b) The information submitted to the board under subdivision (a) shall serve as all of the following:",
     "(1) The preliminary application for a seller’s permit.",
     "(2) Notification to the board by the city, county, or city and county of a person desiring to engage in the business of selling of tangible personal property in that jurisdiction.",
     "(3) Notice to the board for purposes of redistribution under Section 7209.",
     "(c) The board shall issue a determination regarding issuance of a seller’s permit and receipt of notification for purposes of paragraphs (2) and (3) of subdivision (b). The board shall provide a copy of that determination and receipt of notification to the city, county, or city and county from which the board has received information under subdivision (a). The board shall make its determination as follows:",
     "(1) For persons for whom a determination can be made based on the information submitted, the determination shall be issued within 30 days of receipt of the information.",
     "(2) For persons for whom additional information is required before a determination can be made, the determination shall be issued within 120 days of receipt of the information.",
     "(d) The board shall, after consulting with the League of California Cities and the California State Association of Counties, adopt standardized data addressing and naming conventions that are compatible with local jurisdiction conventions for new registrants and, to the extent possible, for current accounts.",
     "(e) A city, county, or city and county may not charge applicants a fee for collecting and transmitting information pursuant to this section."]
  -- CA:6066.4@RTC6066.4.200347121.1
  | .localNumber =>
    ["A city, county, or city and county may require each person desiring to engage in business in that jurisdiction for the purposes of selling tangible personal property to provide his or her seller’s permit account number, if any."]
  -- CA:6070@RTC6070.19665
  | .suspension =>
    ["Whenever any person fails to comply with any provision of this part relating to the sales tax or any rule or regulation of the board relating to the sales tax prescribed and adopted under this part, the board upon hearing, after giving the person 10 days’ notice in writing specifying the time and place of hearing and requiring him to show cause why his permit or permits should not be revoked, may revoke or suspend any one or more of the permits held by the person. The board shall give to the person written notice of the suspension or revocation of any of his permits. The notices herein required may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination. The board shall not issue a new permit after the revocation of a permit unless it is satisfied that the former holder of the permit will comply with the provisions of this part relating to the sales tax and the regulations of the board."]
  -- CA:6070.5@RTC6070.5.20117342
  | .refuse =>
    ["(a) The board may refuse to issue a permit to any person submitting an application for a permit as required in Section 6066 if the person desiring to engage in or conduct business as a seller within this state has an outstanding final liability with the board for any amount due under this part.",
     "(b) In addition to the provisions of subdivision (a), the board may also refuse to issue a permit if the person desiring to engage in or conduct business as a seller within this state is not a natural person or individual and any person controlling the person desiring to engage in or conduct business as a seller within this state has an outstanding final liability with the board as provided in subdivision (a). For the purposes of this section, “controlling” has the same meaning as defined in Section 22971 of the Business and Professions Code.",
     "(c) For purposes of this section, a liability will not be deemed to be outstanding if the person has entered into an installment payment agreement pursuant to Section 6832 for any liability and is in full compliance with the terms of the installment payment agreement.",
     "(d) If the person submitting an application for a seller’s permit has entered into an installment payment agreement as provided in subdivision (c) and fails to comply with the terms of the installment payment agreement, the board may seek revocation of the seller’s permit obtained by the person pursuant to this section.",
     "(e) (1) Whenever any person desiring to engage in or conduct business as a seller within this state is denied a permit pursuant to this section, the board shall give to the person written notice of the denial. The notice of the denial may be served personally, by mail, or by other means deemed appropriate by the board. If served by mail, the notice shall be placed in a sealed envelope, with postage paid, addressed to the person at the address as it appears in the records of the board. The giving of notice shall be deemed complete at the time of deposit of the notice at the United States Postal Service, or a mailbox, subpost office, substation or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason. In lieu of mailing, a notice may be served personally by delivering to the person to be served and service shall be deemed complete at the time of the delivery. Delivery of notice by other means deemed appropriate by the board may include, but is not limited to, electronic transmission. Personal service or delivery by other means deemed appropriate by the board to a corporation may be made by delivery of a notice to any person listed on the application as an officer.",
     "(2) Any person who is denied a seller’s permit pursuant to this section may request reconsideration of the board’s denial of the permit. This request shall be submitted in writing within 30 days of the date of the notice of denial. Timely submission of a written request for reconsideration shall afford the person a hearing in a manner that is consistent with a hearing provided for by Section 6070. If a request for reconsideration is not filed within the 30-day period, the denial becomes final at the end of the 30-day period.",
     "(f) The board shall consider offers in compromise when determining whether to issue a seller’s permit."]
  -- CA:6071@RTC6071.198613618
  | .unlicensed =>
    ["A person who engages in business as a seller in this state without a permit or permits or after a permit has been suspended or revoked, and each officer of any corporation which so engages in business, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6071.1@RTC6071.1.199311091
  | .ultimate =>
    ["(a) A permitholder who fails to surrender a seller’s permit upon transfer of a business shall be liable for any tax, interest, and penalty incurred by the transferee if the permitholder has actual or constructive knowledge that the transferee is using the permit in any manner. The predecessor’s liability shall be limited to the quarter in which the business is transferred, and the three subsequent quarters.",
     "(b) The limitation on liability provided for in subdivision (a) shall not apply in cases where, after the transfer, 80 percent or more of the real or ultimate ownership of the business transferred is held by the predecessor.",
     "(c) For purposes of this section, stockholders, bondholders, partners, or other persons holding an ownership interest in a corporation or other entity shall be regarded as having the “real or ultimate ownership” of the property of the corporation or other entity."]
  -- CA:6072@RTC6072.198410201
  | .inactiveSeller =>
    ["A permit shall be held only by persons actively engaging in or conducting a business as a seller of tangible personal property. Any person not so engaged shall forthwith surrender his or her permit to the board for cancellation. The board may revoke the permit of a person found to be not actively engaged in or conducting a business as a seller of tangible personal property.",
     "Any person who knowingly issues a resale certificate while the person is not actively engaged in business as a seller, for personal gain or to evade the payment of taxes, shall be liable for the taxes that would otherwise have been due on the transaction, plus a penalty of 10 percent or five hundred dollars ($500), whichever is greater, in addition to all other penalties imposed by this part, and interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:6073@RTC6073.19949032
  | .marketPlace =>
    ["(a) (1) When the board determines it is necessary for the efficient administration of this part, the board may require the operator of a swap meet, flea market, or special event as a prerequisite to renting or leasing space on the premises owned or controlled by that operator to a person desiring to engage in or conduct business as a seller, to obtain written evidence that the seller is the holder of a valid seller’s permit issued pursuant to Section 6067, or a written statement from the seller that he or she is not offering for sale any item that is taxable under this part or is otherwise not required to hold a valid seller’s permit.",
     "(2) In providing the board with documentation required by the board pursuant to paragraph (1), an operator of a swap meet, flea market, or special event may require each person desiring to engage in or conduct business as a seller at that swap meet, flea market, or special event to provide his or her driver’s license number to the operator on a form authorized by the board or under Section 6073.1.",
     "(b) At any time as the board may specify in a written notice, but in no case more than three times in a calendar year, the board may require an operator to submit to the board a list of vendors conducting business on their premises as a seller. Each listing shall be provided to the board within 30 days after the date of the board’s notice. The list shall contain the name and seller’s permit number for permitholders and the name, address, and driver’s license number for vendors who do not have seller’s permits. Records shall be retained to the same extent as all transactions involving sales or use tax liability as provided in Section 7053.",
     "(c) “Swap meet, flea market, or special event,” as used in this section, means an activity involving a series of sales sufficient in number, scope, and character to constitute a regular course of business, or any event at which two or more persons offer tangible personal property for sale or exchange and at which a fee is charged for the privilege of displaying the property for sale or exchange or at which a fee is charged to prospective buyers for admission to the area where the property is offered or displayed for sale or exchange.",
     "(d) Any operator of a swap meet, flea market, or special event who fails or refuses to comply with this section is subject to a penalty not exceeding one thousand dollars ($1,000) for each offense."]
  -- CA:6073.2@RTC6073.2.19943931
  | .tradeShow =>
    ["(a) Section 6073 shall not apply to any of the following:",
     "(1) An event or show for which all exhibitors’ contracts prohibit any sale of tangible personal property at the event or show and at which no tangible personal property is actually sold.",
     "(2) An event or show that is conducted for informational or educational purposes only, and at which no sales of tangible personal property occur.",
     "(3) A trade show.",
     "(b) For purposes of this section, a “trade show” means an event or show that complies with all of the following conditions:",
     "(1) The event or show is not open to the general public for any portion of the show.",
     "(2) Only orders for tangible personal property are solicited or taken during the event or show from sellers, as defined in Section 6014, for purposes of subsequent resale.",
     "(3) The event or show is operated by an organization that qualifies for tax exempt status under Section 501(c) of the Internal Revenue Code.",
     "(c) When the board determines it is necessary for the efficient administration of this part, the board may require the operator of a trade show, within 10 days from the close of that show, to provide the board with a listing of the names and addresses of the agents or representatives soliciting orders at the trade show, and their principals, including, but not limited to, manufacturers, wholesalers, distributors, or suppliers.",
     "(d) Any operator of a trade show who willfully fails or refuses to comply with subdivision (c) is subject to a penalty in an amount not to exceed one thousand dollars ($1,000) for each offense."]
  -- CA:6073.1@RTC6073.1.198811388
  | .verifiedVendor =>
    ["An operator of a swap meet or flea market, as defined in Section 6073, or special event, who verifies that a seller has a valid seller’s permit, or who obtains from the seller a certificate that the seller is not offering for sale any item that is taxable under this part and who completes the form requirements of Section 21663 of the Business and Professions Code, shall be deemed to have complied with the requirements of Section 6073. No additional forms will be required by the State Board of Equalization."]
  -- CA:6074@RTC6074.19961023413
  | .foodTruck =>
    ["(a) When the board determines it is necessary for the efficient administration of this part, the board may, by written notice, require any person making sales to operators of catering trucks, operated out of that person’s facility pursuant to Section 114295 of the Health and Safety Code, who resell the property in the regular course of his or her business, to obtain evidence that the operator is the holder of a valid seller’s permit issued pursuant to Section 6067.",
     "At any time as the board may specify in a written notice, but in no case more than three times in a calendar year, the board may require a person making sales to operators of catering trucks to submit to the board a listing of operators of catering trucks who purchase goods from that person. Each listing shall be provided to the board within 30 days after the date of the board’s notice, and shall include the name and seller’s permit number on file of each operator, or, for those operators who do not provide evidence of a valid seller’s permit, the operator’s name, address, and telephone number.",
     "The board may also, by written notice, require a person making sales to operators of catering trucks to promptly notify the board if a newly purchasing operator does not provide to the person, within 30 days of the date of the first purchase, evidence of a valid seller’s permit.",
     "Persons required by written notice of the board to obtain evidence, or provide a listing or notification, who fail to comply, may be subject to a penalty not to exceed five hundred dollars ($500) for each failure.",
     "(b) Persons making sales to operators of catering trucks who do not have valid seller’s permits or whose permits have been revoked shall report and pay the tax on property as if the property were sold at retail at the time of the sale. Nothing in this section shall relieve any operator of a catering truck of his or her obligations as a seller under this part.",
     "(c) If the board finds that a person’s failure to comply with this section is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty imposed by this section.",
     "Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:6075@RTC6075.19956961
  | .feedSale =>
    ["(a) No permit shall be required of any person who engages in business in this state as a seller of feed, for any form of animal life, that is exempt from taxation pursuant to subdivision (b) of Section 6358 and who engages in no other taxable sales of tangible personal property at retail.",
     "(b) In the case of any seller of hay who is also a grower of hay, the exemption provided in subdivision (a) shall apply only to growers who are either of the following:",
     "(1) A grower who produces hay for sale only to beef cattle feedlots or dairies.",
     "(2) A grower who sells exclusively through a farmer-owned cooperative.",
     "(c) Nothing in this section shall relieve any grower of hay that is not exempt pursuant to subdivision (b) of Section 6358 from obtaining a permit."]
  -- CA:6077@RTC6077.2004183322
  | .flowers =>
    ["(a) Any retail florist who fails to obtain a permit before engaging in or conducting business as a seller shall, in addition to any other applicable penalty, pay a penalty of five hundred dollars ($500).",
     "(b) Every mobile retail florist shall have a copy of the permit at each sales location which shall be in the possession of a person operating at that location.",
     "(c) For purposes of this section, the following terms have the following meanings:",
     "(1) “Retail florist” means any person selling any flowers, potted ornamental plants, floral arrangements, floral bouquets, wreaths, or any similar products at retail. “Retail florist” does not include any flower or ornamental plant grower who sells his or her own products.",
     "(2) “Mobile retail florist” means any retail florist who does not sell from a structure or retail shop, including, but not limited to, a florist who sells from a vehicle, pushcart, wagon, or other portable method, or who sells at a swap meet, flea market, or similar transient location."]
  -- CA:6150@RTC6150.20107257
  | .supportCategories =>
    ["For purposes of this article, notwithstanding any provision of Chapter 1 (commencing with Section 6001), the following words have the following meanings in extending the sales tax to support services:",
     "(a) “County” means a county, city and county, or a public authority or nonprofit consortium, as defined in Section 12301.6 of the Welfare and Institutions Code.",
     "(b) “Gross receipts” means the total amount of the sales of a provider, valued in money, whether paid in money or otherwise, without any deduction for the cost of materials used, any costs of transportation of the provider, or any other expenses. “Gross receipts” shall not include a supplementary payment received by a provider pursuant to Section 12306.6 of the Welfare and Institutions Code.",
     "(c) “Personal care services” means (1) assistance with ambulation, (2) bathing, oral hygiene, and grooming, (3) dressing, (4) care and assistance with prosthetic devices, (5) bowel, bladder, and menstrual care, (6) repositioning, skin care, range of motion exercises, and transfers, (7) feeding and assurance of adequate fluid intake, (8) respiration, and (9) assistance with self-administration of medications.",
     "(d) (1) “Provider” means a natural person who is authorized by law to provide all of the support services defined in subdivision (i) and who makes a retail sale.",
     "(2) “Provider” also means a nongovernmental person that arranges for the retail sale of all support services defined in subdivision (i). When this definition applies, any natural person described by paragraph (1) who provides services under the direction of the nongovernmental person is not a provider.",
     "(e) “Recipient” means a natural person who receives support services.",
     "(f) “Retail sale” means a sale to a recipient.",
     "(g) “Sale” means the furnishing of support services for a consideration.",
     "(h) “Seller” includes the State Department of Social Services in its capacity as the state agency that oversees the In-Home Supportive Services program, or a county in which county staff serve as homemakers pursuant to Section 12302 of the Welfare and Institutions Code in those instances where the department is not the seller, or a county that contracts with a nongovernmental contractor to arrange for the retail sale of support services to eligible recipients pursuant to Section 12301.6 or 12302 of the Welfare and Institutions Code, or any other nongovernmental person that arranges for the retail sale of support services, wherever located.",
     "(i) “Support services” means the following services provided by a provider:",
     "(1) Domestic services and services related to domestic services.",
     "(2) Heavy cleaning.",
     "(3) Personal care services, as defined in subdivision (c).",
     "(4) Accompaniment when needed during necessary travel to health-related appointments or to alternative resource sites.",
     "(5) Yard hazard abatement.",
     "(6) Protective supervision.",
     "(7) Teaching and demonstration directed at reducing the need for other supportive services.",
     "(8) Paramedical services that make it possible for the recipient to establish and maintain an independent living arrangement, including those necessary paramedical services that are ordered by a licensed health care professional who is lawfully authorized to do so, which persons could provide for themselves but for their functional limitations. Paramedical services include the administration of medications, puncturing the skin, or inserting a medical device into a body orifice, activities requiring sterile procedures, or other activities requiring judgment based on training given by a licensed health care professional."]
  -- CA:6151@RTC6151.2012475
  | .providerTax =>
    ["(a) Beginning on the date for which the federal Centers for Medicare and Medicaid Services approves implementation of the state plan amendment described in subdivision (c) of Section 12306.6 of the Welfare and Institutions Code, but no earlier than January 1, 2012, for the privilege of selling support services at retail, the sales tax is hereby extended to all providers at the rate, as described in subdivision (b), of the gross receipts of any provider from the sale of all support services sold at retail in this state.",
     "(b) The rate extended by subdivision (a) is the rate, as may be amended from time to time, imposed by Article 1 (commencing with Section 6051) plus the rate imposed by Section 35 of Article XIII of the California Constitution for the privilege of selling tangible personal property at retail in this state.",
     "(c) Notwithstanding the implementation date of this article as provided for in subdivision (a), no tax shall be collected pursuant to this article prior to the receipt of approval by the federal Centers for Medicare and Medicaid Services of the implementation of Section 12306.6 of the Welfare and Institutions Code."]
  -- CA:6152@RTC6152.20107257
  | .collectAtSource =>
    ["For the efficient administration of this article and the collection of tax from providers, a seller shall register with the board, collect the tax from the provider, and report and pay the tax to the board."]
  -- CA:6156@RTC6156.20107257
  | .planSales =>
    ["A seller shall file with the board an application pursuant to Section 6066, which shall state that the applicant will actively engage in arranging for the retail sale of support services."]
  -- CA:6158@RTC6158.20107257
  | .stateProvider =>
    ["After compliance by the seller with Section 6156 and by the seller and the board with Section 6067, the board shall grant and issue a permit or permits to each applicant pursuant to Section 6067, except that the board shall grant and issue a single permit to the State Department of Social Services without regard to its multiple places of business."]
  -- CA:6160@RTC6160.20107257
  | .supportInactive =>
    ["A permit issued pursuant to this article shall be held only by a seller that is actively engaged in arranging for the retail sale of support services. Any seller not so engaged shall forthwith surrender its permit to the board for cancellation. The board may revoke the permit of a seller found to be not actively engaged in arranging for the retail sale of support services."]
  -- CA:6162@RTC6162.20107257
  | .defaultAssessment =>
    ["For purposes of Section 6486, a seller is a retailer."]
  -- CA:6164@RTC6164.20107257
  | .keepRecords =>
    ["Every provider and seller shall keep any records, receipts, invoices, and other pertinent papers in such form as the board may require."]
  -- CA:6166@RTC6166.20107257
  | .mayExamine =>
    ["The board, or any person authorized in writing by the board, may examine the books, papers, records, and equipment of any seller or provider, and may investigate the character of the business of the seller, pursuant to Section 7054."]
  -- CA:6154@RTC6154.20107257
  | .supportPrepayment =>
    ["For the efficient administration of this article and the collection of tax from providers, Article 1.1 (commencing with Section 6470) of Chapter 5, pertaining to prepayment of taxes, shall not apply to sellers until no later than three months after the date that federal approval is obtained pursuant to subdivision (c) of Section 12306.6 of the Welfare and Institutions Code."]
  -- CA:6170@RTC6170.20107257
  | .mustApprove =>
    ["(a) (1) This article shall become operative only if federal Medicaid approval sought by the Director of Health Care Services pursuant to paragraph (1) of subdivision (c) of Section 12306.6 of the Welfare and Institutions Code is granted.",
     "(2) If approval is granted as described in paragraph (1), within 10 days of that approval the Director of Health Care Services shall notify the State Board of Equalization, and the fiscal and appropriate policy committees of the Legislature, of the approval pursuant to paragraph (3) of subdivision (c) of Section 12306.6 of the Welfare and Institutions Code.",
     "(b) The Department of Finance shall notify the board, within 10 days of the final decision, of a final decision by the California Supreme Court or any California Court of Appeal that the revenues collected pursuant to this article that are deposited in the Personal Care IHSS Quality Assurance Revenue Fund are “General Fund revenues which may be appropriated pursuant to Article XIII B” or “General Fund proceeds of taxes appropriated pursuant to Article XIII B” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution, without regard to the validity of this section. This article shall become inoperative on the first day of the next calendar quarter following 30 days after the date of that final decision."]
  -- CA:6172@RTC6172.20107257
  | .ceases =>
    ["This article shall remain in effect only until the January 1 following the date the tax extended by this article becomes inoperative pursuant to subdivision (b) of Section 6170, and as of that date is repealed."]
  -- CA:6168@RTC6168.20107257
  | .quality =>
    ["Notwithstanding Section 7101, all revenues, less refunds, derived from the taxes extended by this article shall be deposited in the State Treasury to the credit of the Personal Care IHSS Quality Assurance Revenue Fund, which is hereby created. Notwithstanding Section 13340 of the Government Code, the money in the fund is continuously appropriated, without regard to fiscal years, to the State Department of Social Services for disbursement in the manner, and for the purposes, set forth in Section 12306.6 of the Welfare and Institutions Code. All interest or other increment resulting from investment or deposit of moneys in the fund shall be deposited in the fund, notwithstanding Section 16305.7 of the Government Code."]
  -- CA:6051.8@RTC6051.8.2017523
  | .dieselSold =>
    ["(a) Except as provided by Section 6357.3, in addition to the taxes imposed by this part, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 1.75 percent of the gross receipts of any retailer from the sale of all diesel fuel, as defined in Section 60022.",
     "(b) Except as provided by Section 6357.3, in addition to the taxes imposed by this part and by subdivision (a), commencing November 1, 2017, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 4 percent of the gross receipts of any retailer from the sale of all diesel fuel, as defined in Section 60022, sold at retail in this state.",
     "(c) (1) Notwithstanding subdivision (b) of Section 7102, except as otherwise provided in paragraph (2), all of the revenues, less refunds, collected pursuant to this section shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation under the State Transit Assistance Program pursuant to Section 99312.1 of the Public Utilities Code.",
     "(2) The revenues, less refunds, attributable to a rate of 0.5 percent of the 4-percent increase in the rate pursuant to subdivision (b), amounting to one-eighth of revenues from the increase in the rate under that subdivision, shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation by the Transportation Agency to intercity rail and commuter rail purposes pursuant to Section 99312.3 of the Public Utilities Code."]
  -- CA:6201.8@RTC6201.8.2017524
  | .dieselUsed =>
    ["(a) Except as provided by Section 6357.3, in addition to the taxes imposed by this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of diesel fuel, as defined in Section 60022, at the rate of 1.75 percent of the sales price of the diesel fuel.",
     "(b) Except as provided by Section 6357.3, in addition to the taxes imposed by this part and by subdivision (a), commencing November 1, 2017, an excise tax is hereby imposed on the storage, use, or other consumption in this state of diesel fuel, as defined in Section 60022, at the rate of 4 percent of the sales price of the diesel fuel.",
     "(c) (1) Notwithstanding subdivision (b) of Section 7102, except as otherwise provided in paragraph (2), all of the revenues, less refunds, collected pursuant to this section shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation pursuant to Section 99312.1 of the Public Utilities Code.",
     "(2) The revenues, less refunds, attributable to a rate of 0.5 percent of the 4-percent increase in the rate pursuant to subdivision (b), amounting to one-eighth of revenues from the increase in the rate under that subdivision, shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation by the Transportation Agency to intercity rail and commuter rail purposes pursuant to Section 99312.3 of the Public Utilities Code."]
  -- CA:6357.1@RTC6357.1.20011566
  | .qualifiedAgriculture =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, diesel fuel used in farming activities and food processing. This section shall be implemented as soon as possible, but in no case later than September 1, 2001.",
     "(b) For purposes of this section, “farming activities” has the same meaning as “farming business” as set forth in Section 263A of the Internal Revenue Code. “Farming activities” also includes the transportation and delivery of farm products to the marketplace.",
     "(c) The exemption established by this section does not apply with respect to either of the following:",
     "(1) A tax imposed under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
     "(2) A tax imposed under Section 6051.2 or 6201.2, or under Section 35 of Article XIII of the California Constitution."]
  -- CA:6357.3@RTC6357.3.2011617
  | .certifiedDiesel =>
    ["(a) On and after July 1, 2011, there are exempted from the taxes imposed by Sections 6051.8 and 6201.8, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of both of the following:",
     "(1) Diesel fuel purchased for use or used in a manner that is exempt from the tax imposed pursuant to Part 31 (commencing with Section 60001) of Division 2 and not subject to the backup tax imposed by Section 60058 or the payment requirement specified in Section 60108.",
     "(2) Diesel fuel subject to the payment requirement specified in Section 60502.2.",
     "(b) No exemption from the tax imposed pursuant to Sections 6051.8 and 6201.8 shall be allowed under this section unless the purchaser furnishes the seller with an exemption certificate, completed in accordance with any instructions or regulations as the board may prescribe.",
     "(c) If a purchaser certifies in writing to the seller that the diesel fuel purchased without payment of the tax imposed pursuant to Section 6051.8 or 6201.8 will be used in a manner entitling the seller to regard the gross receipts or sales price from the sale as exempt from that tax, and uses the diesel fuel in a manner that subjects the diesel fuel to the tax imposed pursuant to Section 60050, the purchaser shall be liable for payment of the sales tax imposed pursuant to Section 6051.8, with applicable interest, as if the purchaser were a retailer making a retail sale of the diesel fuel at the time the fuel is so used, and the sales price of the diesel fuel to the purchaser shall be deemed the gross receipts from that retail sale."]
  -- CA:6263@RTC6263.2000324
  | .emissions =>
    ["No person, other than the manufacturer who has received authorization to sell the motor vehicle in California or a person authorized by the manufacturer, shall install a vehicle emission control label on any motor vehicle. No person shall remove, alter, deface, obscure, or destroy a vehicle emission control label or any label required to be affixed to any motor vehicle certified pursuant to the National Emissions Standards Act (42 U.S.C. Sec. 7521 et seq., and Subpart A (commencing with Sec. 86.078-3) of Part 86 of Title 40 of the Code of Federal Regulations). Any person who violates any provision of this section is guilty of a misdemeanor and is subject to a fine of not more than five thousand dollars ($5,000) or imprisonment in the county jail for not more than one year, or both that fine and imprisonment."]
  -- CA:6271@RTC6271.19652
  | .definitions =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this chapter."]
  -- CA:6272@RTC6272.19711816
  | .motorVehicle =>
    ["“Vehicle” is as defined in Section 670 of the Vehicle Code and shall include off-highway motor vehicles subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code."]
  -- CA:6273@RTC6273.19711634
  | .watercraft =>
    ["“Vessel” means any boat, ship, barge, craft, or floating thing designed for navigation in the water except:",
     "(a) A seaplane,",
     "(b) A watercraft specifically designed to operate on a permanently fixed course, the movement of which is restricted to or guided on such permanently fixed course by means of a mechanical device on a fixed track or arm to which the watercraft is attached or by which the watercraft is controlled, or by means of a mechanical device attached to the watercraft itself,",
     "(c) A watercraft of a type designed to be propelled solely by oars or paddles,",
     "(d) A watercraft of eight feet or less in length of a type designed to be propelled by sail.",
     "A motor or other component of a vessel, whether or not detachable, shall be deemed to be part of the vessel when sold therewith."]
  -- CA:6274@RTC6274.198215899
  | .aircraft =>
    ["“Aircraft” means any contrivance designed for powered navigation in the air except a rocket or missile."]
  -- CA:6275@RTC6275.20008616
  | .notified =>
    ["(a) Every person making any retail sale of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of a vessel or an aircraft as defined in this article, is a retailer for the purposes of this part of the vehicle, vessel, or aircraft, regardless of whether he or she is a retailer by reason of other provisions of this part, unless another person is the retailer, as provided in subdivision (b).",
     "(b) Every person, licensed or certificated under the Health and Safety Code or the Vehicle Code as a dealer, is the retailer of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code or of a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, when a retail sale of the vehicle is made through him or her and that person provides to the Department of Housing and Community Development or the Department of Motor Vehicles a notice of transfer with respect to the vehicle pursuant to Section 18080.5 of the Health and Safety Code or Section 5901 or Section 38200 of the Vehicle Code. That person shall hold a seller’s permit and remit tax to the board with respect to those sales in the same manner as a dealer licensed or certificated under the Vehicle Code and making sales on his or her own account. For purposes of this subdivision, “sale” does not include a lease."]
  -- CA:6276.1@RTC6276.1.198515394
  | .guide =>
    ["(a) For purposes of Section 6276, “sales price” of a used mobilehome, as defined in Section 18014 of the Health and Safety Code shall be based on the current value of the used mobilehome as specified by a recognized value guide. If the value guide does not specify the model or manufacturer of a used mobilehome the value of the used mobilehome shall be established by reference to the highest value in the value guide according to age and size or the actual sales price, whichever is less. If the actual sales price of a used mobilehome is less than the current value specified in the value guide, the “sales price” shall be based on the actual sales price of the mobilehome as evidenced by the purchase documents. The State Board of Equalization shall approve the value guides for use within this state through regulation.",
     "(b) For purposes of Section 6276, “sales price” of a mobilehome, whether new or used, shall exclude the amount of separately stated escrow fees on the sale of the mobilehome.",
     "(c) For the purposes of this section, the “actual sales price” means the total contract price, including, but not limited to, the value of the mobilehome, its in place location value, awning, skirting, carport, patio, landscaping, shrubs, unattached furnishings, or other items not part of the mobilehome, and documentation fees."]
  -- CA:6277@RTC6277.19761284
  | .endOfLease =>
    ["There shall be a presumption that a transfer of a vehicle to a lessee by a lessor, as defined in Section 372 of the Vehicle Code, was a sale for resale if the lessee transfers title and registration to a third party within 10 days from the date the lessee acquired title from the lessor at the expiration or termination of a lease. The presumption may be rebutted by evidence that the sale was not for resale prior to use.",
     "It is the intent of the Legislature in enacting this section to recognize the delay in processing documents when a lessee wishes to transfer title of a leased vehicle to a third party at the expiration or termination of a lease rather than acquiring a vehicle for his or her own use.",
     "This section does not provide an exemption for any use by a lessee after the expiration or termination of a lease."]
  -- CA:6282@RTC6282.198312861
  | .autoSold =>
    ["There are exempted from the computation of the amount of the sales tax the gross receipts from sales of mobilehomes or commercial coaches required to be annually registered under the Health and Safety Code or vehicles required to be registered under the Vehicle Code when the retailer is other than a person licensed or certificated pursuant to the Health and Safety Code or the Vehicle Code as a manufacturer, remanufacturer, dealer, dismantler, or lessor-retailer, subject to Section 11615.5 of the Vehicle Code.",
     "This exemption does not extend to the rentals payable under a lease of tangible personal property."]
  -- CA:6283@RTC6283.19955558
  | .boatSold =>
    ["(a) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale in this state of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or of a vessel or of an aircraft when the retailer is other than a person required to hold a seller’s permit pursuant to Article 2 (commencing with Section 6066) of Chapter 2 by reason of the number, scope, and character of his or her sales of those vehicles, vessels, or of aircraft, as the case may be.",
     "(b) The exemption provided in subdivision (a) shall not apply to either of the following:",
     "(1) Any sale of a vehicle required to be identified under Division 16.5 (commencing with Section 38000) of the Vehicle Code when the retailer is a person licensed or certificated pursuant to the Vehicle Code as a manufacturer, remanufacturer, dealer, or dismantler.",
     "(2) Any sale of a vessel or an aircraft when a broker arranges the sale between two private parties and the broker collects sales tax reimbursement on the transaction."]
  -- CA:6284@RTC6284.1982158911
  | .commercialSeller =>
    ["If a person is engaged in the business of selling vehicles, mobilehomes, commercial coaches, vessels or aircraft he or she shall not be excused from the requirements of Article 2 (commencing with Section 6066) of Chapter 2 of this part, by reason of the exemptions provided in Sections 6282 and 6283."]
  -- CA:6285@RTC6285.20008616.1
  | .privateParty =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code, or of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of a vessel or an aircraft, when either of the following occurs:",
     "(a) The person selling the property is either the parent, grandparent, child, grandchild, or spouse, or the brother or sister if the sale between that brother or sister is between two minors related by blood or adoption, of the purchaser, and the person selling is not engaged in the business of selling the type of property for which the exemption is claimed.",
     "(b) The sale is to a revocable trust in which all of the following occur:",
     "(1) The seller has an unrestricted power to revoke the trust.",
     "(2) The sale does not result in any change in the beneficial ownership of the property.",
     "(3) The trust provides that upon revocation the property will revert wholly to the seller.",
     "(4) The only consideration for the sale is the assumption by the trust of an existing loan for which the tangible personal property being transferred is the sole collateral for the assumed loan."]
  -- CA:6291@RTC6291.20008616.2
  | .useDue =>
    ["Notwithstanding Section 6451, the use taxes imposed by this part with respect to the storage, use or other consumption in this state of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code, or of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of a vessel or an aircraft as defined in this chapter are due and payable by the purchaser at the time the storage, use, or other consumption of the property first becomes taxable. Delinquency penalties and interest with respect to use tax for mobilehomes or commercial coaches registered annually with the Department of Housing and Community Development or for vehicles registered with the Department of Motor Vehicles shall be as provided in Section 6292. Delinquency penalties and interest with respect to use tax for vehicles subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code shall be as provided in Section 6293. Delinquency penalties and interest with respect to use tax for vessels and aircraft shall be imposed as if the due date of the tax were fixed by Section 6451."]
  -- CA:6292@RTC6292.19912362
  | .vehicleFiled =>
    ["(a) Except when the sale is by lease, when a mobilehome or commercial coach required to be registered annually under the Health and Safety Code or a vehicle required to be registered under the Vehicle Code is sold at retail by other than a person licensed or certificated pursuant to the Health and Safety Code or the Vehicle Code as a manufacturer, remanufacturer, dealer, dismantler, or lessor-retailer, subject to Section 11615.5 of the Vehicle Code, the retailer is not required or authorized to collect the use tax from the purchaser, but the purchaser of the vehicle shall pay the use tax to the Department of Housing and Community Development acting for and on behalf of the board pursuant to Section 18123 of the Health and Safety Code or to the Department of Motor Vehicles acting for and on behalf of the board pursuant to Section 4750.5 of the Vehicle Code.",
     "(b) If the purchaser makes an application to either department which is not timely, and is subject to penalty because of delinquency in effecting registration or transfer of registration of the vehicle, he or she then becomes liable also for penalty as specified in Section 6591, but no interest shall accrue.",
     "(c) Application to the appropriate department by the purchaser relieves the purchaser of the obligation to file a return with the board under Section 6452.",
     "(d) If the purchaser does not make application to either department, or does not pay the amount of use tax due, or files a return with the board under Section 6455 which is not timely, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451)."]
  -- CA:6293@RTC6293.20008616.3
  | .trailerFiled =>
    ["(a) Except when the sale is by lease, when a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, is sold at retail by other than a person licensed or certificated pursuant to the Vehicle Code as a manufacturer, remanufacturer, dealer, dismantler, or lessor-retailer, subject to Section 11615.5 of the Vehicle Code, or a person required to hold a seller’s permit pursuant to Article 2 (commencing with Section 6066) of Chapter 2 by reason of the number, scope, and character of his or her sales of those vehicles, the retailer is not required or authorized to collect the use tax from the purchaser, but the purchaser of the vehicle shall pay the use tax to the Department of Motor Vehicles acting for and on behalf of the board pursuant to Section 38211 of the Vehicle Code.",
     "(b) If the purchaser makes an application to that department which is not timely, and is subject to penalty because of delinquency in effecting identification or transfer of ownership of the vehicle, he or she then becomes liable also for penalty as specified in Section 6591 of this code, but no interest shall accrue.",
     "(c) Application to that department by the purchaser relieves the purchaser of the obligation to file a return with the board under Section 6452.",
     "(d) If the purchaser does not make application to that department, or does not pay the amount of use tax due, or files a return with the board under Section 6455 which is not timely, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451)."]
  -- CA:6294@RTC6294.19826651
  | .vesselFiled =>
    ["(a) When an undocumented vessel required to be registered under the Vehicle Code is sold at retail by other than a person holding a seller’s permit and regularly engaged in the business of selling vessels, the retailer is not required or authorized to collect the use tax from the purchaser, but the purchaser of the vessel must pay the use tax to the Department of Motor Vehicles acting for, and on behalf of, the board pursuant to Section 9928 of the Vehicle Code.",
     "(b) If the purchaser makes an application to the department which is not timely, and is subject to penalty because of delinquency in effecting registration or transfer of registration of the undocumented vessel, he or she then becomes liable also for penalty as specified in Section 6591, but no interest shall accrue.",
     "(c) Application to the department by the purchaser shall relieve the purchaser of the obligation to file a return with the board under Section 6452.",
     "(d) If the purchaser does not make application to either department, or does not pay the amount of use tax due, or files a return with the board under Section 6455 which is not timely, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451)."]
  -- CA:6295@RTC6295.2025172
  | .dealerFiling =>
    ["(a) (1) Except as provided in subdivision (h), when a motor vehicle required to be registered under the Vehicle Code, except for a recreational vehicle that is either truck-mounted, permanently towable on the highways without a permit or a park trailer, as these terms are used in Section 18010 of the Health and Safety Code, is sold at retail by a dealer holding a license issued pursuant to Chapter 4 (commencing with Section 11700) of Division 5 of the Vehicle Code, the dealer shall pay the applicable sales tax and any applicable use tax due under the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) to the Department of Motor Vehicles acting for and on behalf of the California Department of Tax and Fee Administration pursuant to Sections 4456 and 4750.6 of the Vehicle Code.",
     "(2) The amendments to this subdivision made by Section 11 of Chapter 256 of the Statutes of 2021 do not constitute a change in, but are declaratory of, existing law.",
     "(b) If the dealer makes an application to the Department of Motor Vehicles that is not timely, and is subject to penalty because of delinquency in effecting registration or transfer of registration of the vehicle, the dealer shall also be liable for penalty as specified in Section 6591, but no interest shall accrue.",
     "(c) (1) Application to the Department of Motor Vehicles by the dealer shall be deemed a return filed with the California Department of Tax and Fee Administration pursuant to Article 1 (commencing with Section 6451) of Chapter 5 with respect to amounts reported to the Department of Motor Vehicles pursuant to subdivision (a).",
     "(A) An application submitted to the Department of Motor Vehicles that is deemed a filed return pursuant to this subdivision shall be treated as filed on the date the application is submitted.",
     "(B) An application submitted to the Department of Motor Vehicles that is deemed a filed return pursuant to this subdivision shall be subject to the requirements of this part.",
     "(2) The amendments made to this subdivision by the act adding this paragraph shall apply to sales reported to the Department of Motor Vehicles for reporting periods beginning on and after January 1, 2021.",
     "(d) (1) If the dealer fails to make an application to the Department of Motor Vehicles, fails to pay the amount of sales or use tax due, or fails to timely file a return with the California Department of Tax and Fee Administration under Section 6452, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451).",
     "(2) The amendments to this section made by the act adding this subdivision do not constitute a change in, but are declaratory of, existing law.",
     "(e) For purposes of this section, the following shall apply:",
     "(1) “Dealer” shall not include a franchisee as defined in Section 331.1 of the Vehicle Code, a franchisee of a recreational vehicle franchise as defined in Section 331.3, a manufacturer or remanufacturer holding a license issued pursuant to Chapter 4 (commencing with Section 11700) of Division 5 of the Vehicle Code, an automobile dismantler holding a license and certificate issued pursuant to Chapter 3 (commencing with Section 11500) of Division 5 of the Vehicle Code, or a lessor-retailer holding a license issued pursuant to Chapter 3.5 (commencing with Section 11600) of Division 5 of the Vehicle Code, and subject to the provisions of Section 11615.5 of the Vehicle Code.",
     "(2) “Newly licensed dealer” means a dealer who was originally licensed by the Department of Motor Vehicles on or after January 1, 2019.",
     "(f) The Department of Motor Vehicles shall, through the adoption of regulations, establish any additional requirements for the implementation of this section.",
     "(g) (1) Subject to paragraph (2), this section shall apply to sales of vehicles occurring on and after January 1, 2021.",
     "(2) Based upon operational needs to effectively enforce the collection of taxes pursuant to this section, the Department of Motor Vehicles may establish the following compliance schedule for this section:",
     "(A) Newly licensed dealers, dealers whose seller’s permit was reinstated within the last two years, and dealers with a previous finding of underreporting within the last two years shall comply beginning January 1, 2021.",
     "(B) Except as provided in paragraph (3), all other dealers shall comply by January 1, 2023.",
     "(3) Based upon operational needs to effectively enforce the collection of taxes pursuant to this section, the California Department of Tax and Fee Administration, in consultation with the Department of Motor Vehicles, may delay the compliance schedule set forth in subparagraph (B) of paragraph (2) to no later than January 1, 2026, for dealers that made more than 300 retail vehicle sales in the previous calendar year and are not subject to the compliance schedule set forth in subparagraph (A) of paragraph (2).",
     "(h) (1) The California Department of Tax and Fee Administration, in consultation with the Department of Motor Vehicles, may exempt from the requirements of subdivision (a) any dealer, including any dealer that has paid the applicable sales tax and any applicable use tax due to the Department of Motor Vehicles pursuant to subdivision (a) prior to the operative date of the act adding this subdivision, if the dealer sold 1,000 or more vehicles at retail in the current or preceding calendar year and the dealer’s account is in good standing with the California Department of Tax and Fee Administration.",
     "(2) The California Department of Tax and Fee Administration may revoke the exemption provided by this subdivision after 30 days following the date the department provides notice to the dealer that either of the following has occurred:",
     "(A) The dealer is no longer in good standing.",
     "(B) The dealer’s retail vehicle sales drop below 1,000 vehicles in any calendar year beginning on or after the operative date of the act adding this subdivision.",
     "(3) For purposes of this subdivision, “good standing” means that the dealer has timely filed and remitted applicable payments, including applicable prepayments, for all required sales and use tax returns for the 12 quarterly reporting periods immediately preceding the issuance of the exemption."]
  -- CA:6422.1@RTC6422.1.1984144190
  | .certificateToRegister =>
    ["The board may provide for exemption certificates and other tax clearance certificates to be issued by it or by retailers selling vehicles as defined in Article 1 (commencing with Section 6271) of Chapter 3.5, commercial coaches as defined in Section 18001.8 of the Health and Safety Code or mobilehomes as defined by Section 18008 of the Health and Safety Code. The certificates shall be used to allow a completion of registration of a vehicle by the Department of Motor Vehicles or a commercial coach or mobilehome by the Department of Housing and Community Development. The certificates may indicate that the board finds that no use tax is due or is likely to become due with respect to the storage, use, or other consumption of the vehicle, commercial coach, or mobilehome, or that the tax has been paid or is to be paid in a manner not requiring the withholding of a registration or transfer of registration. The certificates shall be in such form as the board may prescribe and shall be executed, issued and accepted for clearance of registration on such conditions as the board may prescribe. The issuance, alteration, forgery, or use of any such certificate in a manner contrary to the requirements of the board constitutes a misdemeanor."]
  -- US:4053
  | .bodyExclusion =>
    ["No tax shall be imposed by section 4051 on any of the following articles:",
     "Any article designed—",
     "to be mounted or placed on automobile trucks, automobile truck chassis, or automobile chassis, and",
     "to be used primarily as living quarters or camping accommodations.",
     "Any body primarily designed—",
     "to process or prepare seed, feed, or fertilizer for use on farms,",
     "to haul feed, seed, or fertilizer to and on farms,",
     "to spread feed, seed, or fertilizer on farms,",
     "to load or unload feed, seed, or fertilizer on farms, or",
     "for any combination of the foregoing.",
     "Any house trailer.",
     "Any ambulance, hearse, or combination ambulance-hearse.",
     "Any article designed—",
     "to be placed or mounted on an automobile truck chassis or truck trailer or semitrailer chassis, and",
     "to be used to process or prepare concrete.",
     "Any box, container, receptacle, bin or other similar article—",
     "which is designed to be used as a trash container and is not designed for the transportation of freight other than trash, and",
     "which is not designed to be permanently mounted on or permanently affixed to an automobile truck chassis or body.",
     "Any chassis or body of a trailer or semitrailer which is designed for use both as a highway vehicle and a railroad car. For purposes of the preceding sentence, piggy-back trailer or semitrailer shall not be treated as designed for use as a railroad car.",
     "Any vehicle which consists of a chassis—",
     "to which there has been permanently mounted (by welding, bolting, riveting, or other means) machinery or equipment to perform a construction, manufacturing, processing, farming, mining, drilling, timbering, or similar operation if the operation of the machinery or equipment is unrelated to transportation on or off the public highways,",
     "which has been specially designed to serve only as a mobile carriage and mount (and a power source, where applicable) for the particular machinery or equipment involved, whether or not such machinery or equipment is in operation, and",
     "which, by reason of such special design, could not, without substantial structural modification, be used as a component of a vehicle designed to perform a function of transporting any load other than that particular machinery or equipment or similar machinery or equipment requiring such a specially designed chassis.",
     "Any device or system of devices which—",
     "is designed to provide to a vehicle those services (such as heat, air conditioning, or electricity) that would otherwise require the operation of the main drive engine while the vehicle is temporarily parked or remains stationary using one or more devices affixed to a tractor, and",
     "is determined by the Administrator of the Environmental Protection Agency, in consultation with the Secretary of Energy and the Secretary of Transportation, to reduce idling of such vehicle at a motor vehicle rest stop or other location where such vehicles are temporarily parked or remain stationary.",
     "Any insulation that has an R value of not less than R35 per inch."]
  -- US:4071
  | .tireRate =>
    ["There is hereby imposed on taxable tires sold by the manufacturer, producer, or importer thereof a tax at the rate of 9.45 cents (4.725 cents in the case of a biasply tire or super single tire) for each 10 pounds so much of the maximum rated load capacity thereof as exceeds 3,500 pounds.",
     "Under regulations prescribed by the Secretary, if the manufacturer, producer, or importer of any tire delivers such tire to a retail store or retail outlet of such manufacturer, producer, or importer, he shall be liable for tax under subsection (a) in respect of such tire in the same manner as if it had been sold at the time it was delivered to such retail store or outlet. This subsection shall not apply to an article in respect to which tax has been imposed by subsection (a). Subsection (a) shall not apply to an article in respect of which tax has been imposed by this subsection.",
     "For the purposes of subsection (a), if an article imported into the United States is equipped with tires—",
     "the importer of the article shall be treated as the importer of the tires with which such article is equipped, and",
     "the sale of the article by the importer thereof shall be treated as the sale of the tires with which such article is equipped.",
     "This subsection shall not apply with respect to the sale of an automobile bus chassis or an automobile bus body.",
     "On and after October 1, 2028 , the taxes imposed by subsection (a) shall not apply."]
  -- US:4072
  | .highwayRubber =>
    ["For purposes of this chapter, the term “taxable tire” means any tire of the type used on highway vehicles if wholly or in part made of rubber and if marked pursuant to Federal regulations for highway use.",
     "For purposes of this chapter, the term “rubber” includes synthetic and substitute rubber.",
     "For purposes of this part, the term “tires of the type used on highway vehicles” means tires of the type used on—",
     "motor vehicles which are highway vehicles, or",
     "vehicles of the type used in connection with motor vehicles which are highway vehicles.",
     "Such term shall not include tires of a type used exclusively on vehicles described in section 4053(8).",
     "For purposes of this part, the term “biasply tire” means a pneumatic tire on which the ply cords that extend to the beads are laid at alternate angles substantially less than 90 degrees to the centerline of the tread.",
     "For purposes of this part, the term “super single tire” means a single tire greater than 13 inches in cross section width designed to replace 2 tires in a dual fitment. Such term shall not include any tire designed for steering."]
  -- US:4073
  | .publicService =>
    ["The tax imposed by section 4071 shall not apply to tires sold for the exclusive use of the Department of Defense or the Coast Guard."]
  -- US:4051
  | .heavySale =>
    ["There is hereby imposed on the first retail sale of the following articles (including in each case parts or accessories sold on or in connection therewith or with the sale thereof) a tax of 12 percent of the amount for which the article is so sold:",
     "Automobile truck chassis.",
     "Automobile truck bodies.",
     "Truck trailer and semitrailer chassis.",
     "Truck trailer and semitrailer bodies.",
     "Tractors of the kind chiefly used for highway transportation in combination with a trailer or semitrailer.",
     "The tax imposed by paragraph (1) shall not apply to automobile truck chassis and automobile truck bodies, suitable for use with a vehicle which has a gross vehicle weight of 33,000 pounds or less (as determined under regulations prescribed by the Secretary).",
     "The tax imposed by paragraph (1) shall not apply to truck trailer and semitrailer chassis and bodies, suitable for use with a trailer or semitrailer which has a gross vehicle weight of 26,000 pounds or less (as determined under regulations prescribed by the Secretary).",
     "The tax imposed by paragraph (1) shall not apply to tractors of the kind chiefly used for highway transportation in combination with a trailer or semitrailer if—",
     "such tractor has a gross vehicle weight of 19,500 pounds or less (as determined by the Secretary), and",
     "such tractor, in combination with a trailer or semitrailer, has a gross combined weight of 33,000 pounds or less (as determined by the Secretary).",
     "For purposes of this subsection, a sale of an automobile truck or truck trailer or semitrailer shall be considered to be a sale of a chassis and of a body described in paragraph (1).",
     "Under regulations prescribed by the Secretary—",
     "If—",
     "the owner, lessee, or operator of any vehicle which contains an article taxable under subsection (a) installs (or causes to be installed) any part or accessory on such vehicle, and",
     "such installation is not later than the date 6 months after the date such vehicle (as it contains such article) was first placed in service,",
     "then there is hereby imposed on such installation a tax equal to 12 percent of the price of such part or accessory and its installation.",
     "Paragraph (1) shall not apply if—",
     "the part or accessory installed is a replacement part or accessory, or",
     "the aggregate price of the parts and accessories (and their installation) described in paragraph (1) with respect to any vehicle does not exceed $1,000 (or such other amount or amounts as the Secretary may by regulations prescribe).",
     "The owners of the trade or business installing the parts or accessories shall be secondarily liable for the tax imposed by paragraph (1).",
     "On and after October 1, 2028 , the taxes imposed by this section shall not apply.",
     "If—",
     "tires are sold on or in connection with the sale of any article, and",
     "tax is imposed by this subchapter on the sale of such tires,",
     "there shall be allowed as a credit against the tax imposed by this subchapter an amount equal to the tax (if any) imposed by section 4071 on such tires."]
  -- US:4052
  | .heavyBase =>
    ["For purposes of this subchapter—",
     "The term “first retail sale” means the first sale, for a purpose other than for resale or leasing in a long-term lease, after production, manufacture, or importation.",
     "Rules similar to the rules of section 4217 shall apply.",
     "If any person uses an article taxable under section 4051 before the first retail sale of such article, then such person shall be liable for tax under section 4051 in the same manner as if such article were sold at retail by him.",
     "Subparagraph (A) shall not apply to use of an article as material in the manufacture or production of, or as a component part of, another article to be manufactured or produced by him.",
     "In the case of any person made liable for tax by subparagraph (A), the tax shall be computed on the price at which similar articles are sold at retail in the ordinary course of trade, as determined by the Secretary.",
     "In determining price for purposes of this subchapter—",
     "there shall be included any charge incident to placing the article in condition ready for use,",
     "there shall be excluded—",
     "the amount of the tax imposed by this subchapter,",
     "if stated as a separate charge, the amount of any retail sales tax imposed by any State or political subdivision thereof or the District of Columbia, whether the liability for such tax is imposed on the vendor or vendee, and",
     "the value of any component of such article if—",
     "such component is furnished by the first user of such article, and",
     "such component has been used before such furnishing, and",
     "the price shall be determined without regard to any trade-in.",
     "In the case of any article sold (otherwise than through an arm’s-length transaction) at less than the fair market price, the tax under this subchapter shall be computed on the price for which similar articles are sold at retail in the ordinary course of trade, as determined by the Secretary.",
     "In the case of any long-term lease of an article which is treated as the first retail sale of such article, the tax under this subchapter shall be computed on a price equal to—",
     "the sum of—",
     "the price (determined under this subchapter but without regard to paragraph (4)) at which such article was sold to the lessor, and",
     "the cost of any parts and accessories installed by the lessor on such article before the first use by the lessee or leased in connection with such long-term lease, plus",
     "an amount equal to the presumed markup percentage of the sum described in clause (i).",
     "For purposes of subparagraph (A), the term “presumed markup percentage” means the average markup percentage of retailers of articles of the type involved, as determined by the Secretary.",
     "To the extent provided in regulations prescribed by the Secretary, subparagraph (A) shall not apply to specified types of leases where its application is not necessary to carry out the purposes of this subsection.",
     "In any case where the manufacturer, producer, or importer of any article (or a related person) is liable for tax imposed by this subchapter with respect to such article, the tax under this subchapter shall be computed on a price equal to the sum of—",
     "the price which would (but for this paragraph) be determined under this subchapter, plus",
     "the product of the price referred to in clause (i) and the presumed markup percentage determined under paragraph (3)(B).",
     "For purposes of this paragraph—",
     "Except as provided in clause (ii), the term “related person” means any person who is a member of the same controlled group (within the meaning of section 5061(e)(3)) as the manufacturer, producer, or importer.",
     "To the extent provided in regulations prescribed by the Secretary, a person shall not be treated as a related person with respect to the sale of any article if such article is sold through a permanent retail establishment in the normal course of the trade or business of being a retailer.",
     "For purposes of this subchapter (other than subsection (a)(3)(B)), a person shall not be treated as engaged in the manufacture of any article by reason of merely combining such article with any item listed in paragraph (2).",
     "The items listed in this paragraph are any coupling device (including any fifth wheel), wrecker crane, loading and unloading equipment (including any crane, hoist, winch, or power liftgate), aerial ladder or tower, snow and ice control equipment, earthmoving, excavation and construction equipment, spreader, sleeper cab, cab shield, or wood or metal floor.",
     "Under regulations prescribed by the Secretary, rules similar to the rules of subsections (c) and (d) of section 4216 (relating to partial payments) shall apply for purposes of this subchapter.",
     "For purposes of this section, the term “long-term lease” means any lease with a term of 1 year or more. In determining a lease term for purposes of the preceding sentence, the rules of section 168(i)(3)(A) shall apply.",
     "An article described in section 4051(a)(1) shall not be treated as manufactured or produced solely by reason of repairs or modifications to the article (including any modification which changes the transportation function of the article or restores a wrecked article to a functional condition) if the cost of such repairs and modifications does not exceed 75 percent of the retail price of a comparable new article.",
     "Paragraph (1) shall not apply if the article (as repaired or modified) would, if new, be taxable under section 4051 and the article when new was not taxable under such section or the corresponding provision of prior law.",
     "The Secretary shall prescribe regulations which permit, in lieu of any other certification, persons who are purchasing articles taxable under this subchapter for resale or leasing in a long-term lease to execute a statement (made under penalties of perjury) on the sale invoice that such sale is for resale. The Secretary shall not impose any registration requirement as a condition of using such procedure."]
  -- US:4481
  | .roadUse =>
    ["A tax is hereby imposed on the use of any highway motor vehicle which (together with the semitrailers and trailers customarily used in connection with highway motor vehicles of the same type as such highway motor vehicle) has a taxable gross weight of at least 55,000 pounds at the rate specified in the following table: Taxable gross weight: Rate of tax: At least 55,000 pounds, but not over 75,000 pounds $100 per year plus $22 for each 1,000 pounds (or fraction thereof) in excess of 55,000 pounds. Over 75,000 pounds $550.",
     "The tax imposed by this section shall be paid by the person in whose name the highway motor vehicle is, or is required to be, registered under the law of the State or contiguous foreign country in which such vehicle is, or is required to be, registered, or, in case the highway motor vehicle is owned by the United States, by the agency or instrumentality of the United States operating such vehicle.",
     "If in any taxable period the first use of the highway motor vehicle is after the first month in such period, the tax shall be reckoned proportionately from the first day of the month in which such use occurs to and including the last day in such taxable period.",
     "If in any taxable period a highway motor vehicle is sold, destroyed, or stolen before the first day of the last month in such period and not subsequently used during such taxable period, the tax shall be reckoned proportionately from the first day of the month in such period in which the first use of such highway motor vehicle occurs to and including the last day of the month in which such highway motor vehicle was sold, destroyed, or stolen.",
     "For purposes of subparagraph (A), a highway motor vehicle is destroyed if such vehicle is damaged by reason of an accident or other casualty to such an extent that it is not economic to rebuild.",
     "To the extent that the tax imposed by this section is paid with respect to any highway motor vehicle for any taxable period, no further tax shall be imposed by this section for such taxable period with respect to such vehicle.",
     "Any taxpayer who files a return under this section with respect to 25 or more vehicles for any taxable period shall file such return electronically.",
     "The tax imposed by this section shall apply only to use before October 1, 2029 ."]
  -- US:4482
  | .loadAndPeriod =>
    ["For purposes of this subchapter, the term “highway motor vehicle” means any motor vehicle which is a highway vehicle.",
     "For purposes of this subchapter, the term “taxable gross weight”, when used with respect to any highway motor vehicle, means the sum of—",
     "the actual unloaded weight of—",
     "such highway motor vehicle fully equipped for service, and",
     "the semitrailers and trailers (fully equipped for service) customarily used in connection with highway motor vehicles of the same type as such highway motor vehicle, and",
     "the weight of the maximum load customarily carried on highway motor vehicles of the same type as such highway motor vehicle and on the semitrailers and trailers referred to in paragraph (1)(B).",
     "Taxable gross weight shall be determined under regulations prescribed by the Secretary (which regulations may include formulas or other methods for determining the taxable gross weight of vehicles by classes, specifications, or otherwise).",
     "For purposes of this subchapter—",
     "The term “State” means a State and the District of Columbia.",
     "The term “year” means the one-year period beginning on July 1.",
     "The term “use” means use in the United States on the public highways.",
     "The term “taxable period” means any year beginning before July 1, 2029 , and the period which begins on July 1, 2029 , and ends at the close of September 30, 2029 .",
     "A semitrailer or trailer shall be treated as customarily used in connection with a highway motor vehicle if such vehicle is equipped to tow such semitrailer or trailer.",
     "In the case of the taxable period which ends on September 30, 2029 , the amount of the tax imposed by section 4481 with respect to any highway motor vehicle shall be determined by reducing each dollar amount in the table contained in section 4481(a) by 75 percent."]
  -- US:4483
  | .roadRelief =>
    ["Under regulations prescribed by the Secretary, no tax shall be imposed by section 4481 on the use of any highway motor vehicle by any State or any political subdivision of a State.",
     "The Secretary of the Treasury may authorize exemption from the tax imposed by section 4481 as to the use by the United States of any particular highway motor vehicle, or class of highway motor vehicles, if he determines that the imposition of such tax with respect to such use will cause substantial burden or expense which can be avoided by granting tax exemption and that full benefit of such exemption, if granted, will accrue to the United States.",
     "Under regulations prescribed by the Secretary, no tax shall be imposed by section 4481 on the use of any bus which is of the transit type (rather than of the intercity type) by a person who, for the last 3 months of the preceding year (or for such other period as the Secretary may by regulations prescribe for purposes of this subsection), met the 60-percent passenger fare revenue test set forth in section 6421(b)(2) (as in effect on the day before the date of the enactment of the Energy Tax Act of 1978) as applied to the period prescribed for purposes of this subsection.",
     "If—",
     "it is reasonable to expect that the use of any highway motor vehicle on public highways during any taxable period will be less than 5,000 miles, and",
     "the owner of such vehicle furnishes such information as the Secretary may by forms or regulations require with respect to the expected use of such vehicle,",
     "then the collection of the tax imposed by section 4481 with respect to the use of such vehicle shall be suspended during the taxable period.",
     "Subparagraph (A) shall cease to apply with respect to any highway motor vehicle whenever the use of such vehicle on public highways during the taxable period exceeds 5,000 miles.",
     "If—",
     "the collection of the tax imposed by section 4481 with respect to any highway motor vehicle is suspended under paragraph (1),",
     "such vehicle is not used during the taxable period on public highways for more than 5,000 miles, and",
     "except as otherwise provided in regulations, the owner of such vehicle furnishes such information as the Secretary may require with respect to the use of such vehicle during the taxable period,",
     "then no tax shall be imposed by section 4481 on the use of such vehicle for the taxable period.",
     "If—",
     "the tax imposed by section 4481 is paid with respect to any highway motor vehicle for any taxable period, and",
     "the requirements of subparagraphs (B) and (C) of paragraph (2) are met with respect to such taxable period,",
     "the amount of such tax shall be credited or refunded (without interest) to the person who paid such tax.",
     "Under regulations prescribed by the Secretary, the owner of a highway motor vehicle with respect to which the collection of the tax imposed by section 4481 is suspended under paragraph (1) shall not be liable for the tax imposed by section 4481 (and the new owner shall be liable for such tax) with respect to such vehicle if—",
     "such vehicle is transferred to a new owner,",
     "such suspension is in effect at the time of such transfer, and",
     "the old owner furnishes such information as the Secretary by forms and regulations requires with respect to the transfer of such vehicle.",
     "In the case of an agricultural vehicle, paragraphs (1) and (2) shall be applied by substituting “7,500” for “5,000” each place it appears.",
     "For purposes of this paragraph—",
     "The term “agricultural vehicle” means any highway motor vehicle—",
     "used primarily for farming purposes, and",
     "registered (under the laws of the State in which such vehicle is required to be registered) as a highway motor vehicle used for farming purposes.",
     "The term “farming purposes” means the transporting of any farm commodity to or from a farm or the use directly in agricultural production.",
     "The term “farm commodity” means any agricultural or horticultural commodity, feed, seed, fertilizer, livestock, bees, poultry, fur-bearing animals, or wildlife.",
     "For purposes of this subsection, the term “owner” means, with respect to any highway motor vehicle, the person described in section 4481(b).",
     "The tax imposed by section 4481 shall be reduced by 25 percent with respect to any highway motor vehicle if—",
     "the exclusive use of such vehicle during any taxable period is the transportation, to and from a point located on a forested site, of products harvested from such forested site, and",
     "such vehicle is registered (under the laws of the State in which such vehicle is required to be registered) as a highway motor vehicle used in the transportation of harvested forest products.",
     "",
     "No tax shall be imposed by section 4481 on the use of any vehicle described in section 4053(8).",
     "No tax shall be imposed by section 4481 on the use of any qualified blood collector vehicle by a qualified blood collector organization.",
     "For purposes of this subsection, the term “qualified blood collector vehicle” means a vehicle at least 80 percent of the use of which during the prior taxable period was by a qualified blood collector organization in the collection, storage, or transportation of blood.",
     "In the case of a vehicle first placed in service in a taxable period, a vehicle shall be treated as a qualified blood collector vehicle for such taxable period if such qualified blood collector organization certifies to the Secretary that the organization reasonably expects at least 80 percent of the use of such vehicle by the organization during such taxable period will be in the collection, storage, or transportation of blood.",
     "The term “qualified blood collector organization” has the meaning given such term by section 7701(a)(49).",
     "Subsections (a) and (c) shall not apply on and after October 1, 2029 ."]
  -- US:4064
  | .fuelEconomy =>
    ["There is hereby imposed on the sale by the manufacturer of each automobile a tax determined in accordance with the following table: If the fuel economy of the model type in which the automobile falls is: The tax is: At least 22.5 $0 At least 21.5 but less than 22.5 1,000 At least 20.5 but less than 21.5 1,300 At least 19.5 but less than 20.5 1,700 At least 18.5 but less than 19.5 2,100 At least 17.5 but less than 18.5 2,600 At least 16.5 but less than 17.5 3,000 At least 15.5 but less than 16.5 3,700 At least 14.5 but less than 15.5 4,500 At least 13.5 but less than 14.5 5,400 At least 12.5 but less than 13.5 6,400 Less than 12.5 7,700.",
     "For purposes of this section—",
     "The term “automobile” means any 4-wheeled vehicle propelled by fuel—",
     "which is manufactured primarily for use on public streets, roads, and highways (except any vehicle operated exclusively on a rail or rails), and",
     "which is rated at 6,000 pounds unloaded gross vehicle weight or less.",
     "The term “automobile” does not include any vehicle which is treated as a nonpassenger automobile under the rules which were prescribed by the Secretary of Transportation for purposes of section 32901 of title 49 , United States Code, and which were in effect on the date of the enactment of this section.",
     "The term “automobile” does not include any vehicle sold for use and used—",
     "as an ambulance or combination ambulance-hearse,",
     "by the United States or by a State or local government for police or other law enforcement purposes, or",
     "for other emergency uses prescribed by the Secretary by regulations.",
     "The term “fuel economy” means the average number of miles traveled by an automobile per gallon of gasoline (or equivalent amount of other fuel) consumed, as determined by the EPA Administrator in accordance with procedures established under subsection (c).",
     "The term “model type” means a particular class of automobile as determined by regulation by the EPA Administrator.",
     "The term “model year”, with reference to any specific calendar year, means a manufacturer’s annual production period (as determined by the EPA Administrator) which includes January 1 of such calendar year. If a manufacturer has no annual production period, the term “model year” means the calendar year.",
     "The term “manufacturer” includes a producer or importer.",
     "For purposes of this section, subchapter G of this chapter, and section 6416(b)(3), the lengthening of an automobile by any person shall be treated as the manufacture of an automobile by such person.",
     "The term “EPA Administrator” means the Administrator of the Environmental Protection Agency.",
     "The term “fuel” means gasoline and diesel fuel. The Secretary (after consultation with the Secretary of Transportation) may, by regulation, include any product of petroleum or natural gas within the meaning of such term if he determines that such inclusion is consistent with the need of the Nation to conserve energy.",
     "For purposes of this section—",
     "Fuel economy for any model type shall be measured in accordance with testing and calculation procedures established by the EPA Administrator by regulation. Procedures so established shall be the procedures utilized by the EPA Administrator for model year 1975 (weighted 55 percent urban cycle, and 45 percent highway cycle), or procedures which yield comparable results. Procedures under this subsection, to the extent practicable, shall require that fuel economy tests be conducted in conjunction with emissions tests conducted under section 206 of the Clean Air Act. The EPA Administrator shall report any measurements of fuel economy to the Secretary.",
     "The EPA Administrator shall by regulation determine that quantity of any other fuel which is the equivalent of one gallon of gasoline.",
     "Testing and calculation procedures applicable to a model year, and any amendment to such procedures (other than a technical or clerical amendment), shall be promulgated not less than 12 months before the model year to which such procedures apply."]
  -- CA:6041.2@RTC6041.2.20214212
  | .earlierElectronics =>
    ["For purposes of this chapter, the following shall apply:",
     "(a) A person is related to another person if both persons are related to each other pursuant to Section 267(b) of the Internal Revenue Code and the regulations thereunder.",
     "(b) (1) A “fee administered pursuant to Part 30 (commencing with Section 55001)” shall include a charge pursuant to the Lead-Acid Battery Recycling Act of 2016 (Article 10.5 (commencing with Section 25215) of Chapter 6.5 of Division 20 of the Health and Safety Code), a lumber products assessment pursuant to Article 9.5 (commencing with Section 4629) of Chapter 8 of Part 2 of Division 4 of the Public Resources Code, a covered electronic waste recycling fee pursuant to Chapter 8.5 (commencing with Section 42460) of Part 3 of Division 30 of the Public Resources Code, and a California tire fee pursuant to Article 5 (commencing with Section 42885) of Chapter 17 of Part 3 of Division 30 of the Public Resources Code.",
     "(2) A “fee administered pursuant to Part 30 (commencing with Section 55001)” shall not include the fee administered pursuant to Part 21.1 (commencing with Section 42100)."]
  -- CA:6247@RTC6247.19531656
  | .olderDelivery =>
    ["On and after the effective date of this section, it shall be further presumed that tangible personal property delivered outside this State to a purchaser known by the retailer to be a resident of this State was purchased from a retailer for storage, use or other consumption in this State and stored, used or otherwise consumed in this State.",
     "This presumption may be controverted by a statement in writing, signed by the purchaser or his authorized representative, and retained by the vendor, that the property was purchased for use at a designated point or points outside this State. This presumption may also be controverted by other evidence satisfactory to the board that the property was not purchased for storage, use, or other consumption in this State."]
  -- CA:6248@RTC6248.20117275
  | .priorResident =>
    ["(a) There shall be a rebuttable presumption that any vehicle, vessel, or aircraft bought outside of this state on or after the effective date of this section, and which is brought into California within 12 months from the date of its purchase, was acquired for storage, use, or other consumption in this state and is subject to use tax if any of the following occurs:",
     "(1) The vehicle, vessel, or aircraft was purchased by a California resident as defined in Section 516 of the Vehicle Code. For purposes of this section, a closely held corporation or limited liability company shall also be considered a California resident if 50 percent or more of the shares or membership interests are held by shareholders or members who are residents of California as defined in Section 516 of the Vehicle Code.",
     "(2) In the case of a vehicle, the vehicle was subject to registration under Chapter 1 (commencing with Section 4000) of Division 3 of the Vehicle Code during the first 12 months of ownership.",
     "(3) In the case of a vessel or aircraft, that vessel or aircraft was subject to property tax in this state during the first 12 months of ownership.",
     "(4) If purchased by a nonresident of California, the vehicle, vessel, or aircraft is used or stored in this state more than one-half of the time during the first 12 months of ownership.",
     "(b) This presumption may be controverted by documentary evidence that the vehicle, vessel, or aircraft was purchased for use outside of this state during the first 12 months of ownership. This evidence may include, but is not limited to, evidence of registration of that vehicle, vessel, or aircraft, with the proper authority, outside of this state.",
     "(c) This section shall not apply to any vehicle, vessel, or aircraft used in interstate or foreign commerce pursuant to regulations prescribed by the board.",
     "(d) The amendments made to this section by the act adding this subdivision shall not apply to any vehicle, vessel, or aircraft that is either purchased, or is the subject of a binding purchase contract that is entered into, on or before the operative date of this subdivision.",
     "(e) Notwithstanding subdivision (a), any aircraft or vessel brought into this state exclusively for the purpose of repair, retrofit, or modification shall not be deemed to be acquired for storage, use, or other consumption in this state if the repair, retrofit, or modification is, in the case of a vessel, performed by a repair facility that holds an appropriate permit issued by the board and is licensed to do business by the city, county, or city and county in which it is located if the city, county, or city and county so requires, or, in the case of an aircraft, performed by a repair station certified by the Federal Aviation Administration or a manufacturer’s maintenance facility.",
     "(f) The presumption set forth in subdivision (a) may be controverted by documentary evidence that the vehicle was brought into this state for the exclusive purpose of warranty or repair service and was used or stored in this state for that purpose for 30 days or less. The 30-day period begins when the vehicle enters this state, includes any time of travel to and from the warranty or repair facility, and ends when the vehicle is returned to a point outside the state. The documentary evidence shall include a work order stating the dates that the vehicle is in the possession of the warranty or repair facility and a statement by the owner of the vehicle specifying dates of travel to and from the warranty or repair facility."]
end TaxLaw.RetailTransactionsLaw
