import TaxLaw.VersionsOfCollection
namespace TaxLaw.GoodsLaw
open Lean
-- The independent importer must prove equality of every paragraph.
inductive Code where
  | caption
  | definitions
  | meansSales
  | meansUse
  | person
  | sale
  | electronicSale
  | lessor
  | hire
  | occasional
  | auction
  | retail
  | construction
  | keeping
  | use
  | electronicUse
  | exportOnly
  | convicted
  | installOnly
  | purchase
  | electronicPurchase
  | lessee
  | printType
  | pool
  | physical
  | atSale
  | atUse
  | production
  | chemical
  | contractor
  | participation
  | custom
  | customRevised
  | climate
  | transitLease
  | redemption
  | drawings
  | pets
  | wildlife
  | acquisitionLeaseback
  | salesPrice
  | membershipPrice
  | grossReceipts
  | membershipSale
  | valuation
  | cancellationOption
  | restocking
  | savedCarriage
  | school
  | factory
  | foundation
  | occupancy
  | benefit
  | seller
  | merchant
  | tangibleGoods
  | electronicGoods
  | digital
  | meansChannel
  | fixtures
  | lines
  | inState
  | eye
  | vet
  | repayment
  | chiropractic
  | foot
  | tailoring
  | hearing
  | transit
  | volunteer
  | frequency
  | diagnostic
  | vending
  | vehicle
  | transport
  | trucks
  | baseSale
  | temporarySale
  | earmarkSale
  | localSale
  | additionalSale
  | quarterSale
  | overrideSale
  | fiscalSale
  | airSale
  | softwareSale
  | effort
  | badSale
  | badLaterSale
  | costInstead
  | baseUse
  | temporaryUse
  | earmarkUse
  | localUse
  | additionalUse
  | quarterUse
  | overrideUse
  | fiscalUse
  | softwareUse
  | airUse
  | addedUse
  | unpaid
  | zooRetail
  | university
  | collecting
  | mail
  | judicial
  | errors
  | badUse
  | badLaterUse
  | retailerDebt
  | advertising
  | display
  | criminal
  | purchases
  | receipts
  | register
  | continuity
  | bothParks
  | otherOccasional
  | freight
  | freightLater
  | rentSales
  | saleTaxed
  | priorCredit
  | futureCredit
  | acceptable
  | incomeReturn
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:6001@RTC6001.194136
  | .caption => 
    ["This part is known and may be cited as the “Sales and Use Tax Law.”"]
  -- CA:6002@RTC6002.194136
  | .definitions => 
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:6003@RTC6003.194136
  | .meansSales => 
    ["“Sales tax” means the tax imposed by Chapter 2 of this part."]
  -- CA:6004@RTC6004.194136
  | .meansUse => 
    ["“Use tax” means the tax imposed by Chapter 3 of this part."]
  -- CA:6005@RTC6005.1994120046
  | .person => 
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, assignee for the benefit of creditors, trustee, trustee in bankruptcy, syndicate, the United States, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit."]
  -- CA:6006@RTC6006.19879153
  | .sale => 
    ["“Sale” means and includes:",
     "(a) Any transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of tangible personal property for a consideration. “Transfer of possession” includes only transactions found by the board to be in lieu of a transfer of title, exchange, or barter.",
     "(b) The producing, fabricating, processing, printing, or imprinting of tangible personal property for a consideration for consumers who furnish either directly or indirectly the materials used in the producing, fabricating, processing, printing, or imprinting.",
     "(c) The furnishing and distributing of tangible personal property for a consideration by social clubs and fraternal organizations to their members or others.",
     "(d) The furnishing, preparing, or serving for a consideration of food, meals, or drinks.",
     "(e) A transaction whereby the possession of property is transferred but the seller retains the title as security for the payment of the price.",
     "(f) A transfer for a consideration of the title or possession of tangible personal property which has been produced, fabricated, or printed to the special order of the customer, or of any publication.",
     "(g) Any lease of tangible personal property in any manner or by any means whatsoever, for a consideration, except a lease of:",
     "(1) Motion pictures or animated motion pictures, including television, films, and tapes.",
     "(2) Linen supplies and similar articles when an essential part of the lease agreement is the furnishing of the recurring service of laundering or cleaning the articles.",
     "(3) Household furnishings with a lease of the living quarters in which they are to be used.",
     "(4) Mobile transportation equipment for use in transportation of persons or property as defined in Section 6023.",
     "(5) Tangible personal property leased in substantially the same form as acquired by the lessor or leased in substantially the same form as acquired by a transferor, as to which the lessor or transferor has paid sales tax reimbursement or has paid use tax measured by the purchase price of the property. For purposes of this paragraph, “transferor” shall mean the following:",
     "(A) A person from whom the lessor acquired the property in a transaction described in subdivision (b) of Section 6006.5.",
     "(B) A decedent from whom the lessor acquired the property by will or the laws of succession.",
     "(6) A mobilehome, as defined in Sections 18008 and 18211 of the Health and Safety Code, other than a mobilehome originally sold new prior to July 1, 1980, and not subject to local property taxation.",
     "(7) Paragraphs (1) and (5) and Section 6094.1 shall not apply to rentals or leases of video cassettes, video tapes, and video discs for private use under which the lessee or renter does not obtain or acquire the right to license, broadcast, exhibit, or reproduce the video cassette, video tape, or video disc."]
  -- CA:6006@RTC6006.2026232
  | .electronicSale => 
    ["“Sale” means and includes:",
     "(a) Any transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of tangible personal property for a consideration. “Transfer of possession” includes only transactions found by the department to be in lieu of a transfer of title, exchange, or barter.",
     "(b) The producing, fabricating, processing, printing, or imprinting of tangible personal property for a consideration for consumers who furnish either directly or indirectly the materials used in the producing, fabricating, processing, printing, or imprinting.",
     "(c) The furnishing and distributing of tangible personal property for a consideration by social clubs and fraternal organizations to their members or others.",
     "(d) The furnishing, preparing, or serving for a consideration of food, meals, or drinks.",
     "(e) A transaction whereby the possession of property is transferred but the seller retains the title as security for the payment of the price.",
     "(f) A transfer for a consideration of the title or possession of tangible personal property which has been produced, fabricated, or printed to the special order of the customer, or of any publication.",
     "(g) Any lease of tangible personal property in any manner or by any means whatsoever, for a consideration, except a lease of:",
     "(1) Motion pictures or animated motion pictures, including television, films, and tapes.",
     "(2) Linen supplies and similar articles when an essential part of the lease agreement is the furnishing of the recurring service of laundering or cleaning the articles.",
     "(3) Household furnishings with a lease of the living quarters in which they are to be used.",
     "(4) Mobile transportation equipment for use in transportation of persons or property as defined in Section 6023.",
     "(5) Tangible personal property leased in substantially the same form as acquired by the lessor or leased in substantially the same form as acquired by a transferor, as to which the lessor or transferor has paid sales tax reimbursement or has paid use tax measured by the purchase price of the property. For purposes of this paragraph, “transferor” shall mean the following:",
     "(A) A person from whom the lessor acquired the property in a transaction described in subdivision (b) of Section 6006.5.",
     "(B) A decedent from whom the lessor acquired the property by will or the laws of succession.",
     "(6) A mobilehome, as defined in Sections 18008 and 18211 of the Health and Safety Code, other than a mobilehome originally sold new prior to July 1, 1980, and not subject to local property taxation.",
     "(7) Paragraphs (1) and (5) and Section 6094.1 shall not apply to rentals or leases of video cassettes, video tapes, and video discs for private use under which the lessee or renter does not obtain or acquire the right to license, broadcast, exhibit, or reproduce the video cassette, video tape, or video disc.",
     "(h) Any transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means, of a digital product transferred on tangible storage media for a consideration.",
     "(i) Any permanent or temporary transfer of the right, in any manner or by any means whatsoever, to open, view, access, download, copy, update, possess, store, manipulate, or otherwise use a digital product transferred electronically or accessed remotely for a consideration, beginning January 1, 2027.",
     "(j) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6006.1@RTC6006.1.19652
  | .lessor => 
    ["The granting of possession of tangible personal property by a lessor to a lessee, or to another person at the direction of the lessee, is a continuing sale in this state by the lessor for the duration of the lease as respects any period of time the leased property is situated in this state, irrespective of the time or place of delivery of the property to the lessee or such other person."]
  -- CA:6006.3@RTC6006.3.19868251
  | .hire => 
    ["“Lease” includes rental, hire and license. “Lease” does not include a use of tangible personal property for a period of less than one day for a charge of less than twenty dollars ($20) when the privilege to use the property is restricted to use thereof on the premises or at a business location of the grantor of the privilege. Where a contract designated as a lease binds the lessee for a fixed term and the lessee is to obtain title at the end of the term upon the completion of the required payment or has the option at that time to purchase the property for a nominal amount, the contract shall be regarded as a sale under a security agreement from its inception and not as a lease. In the case of a contract designated as a lease with any state or local governmental body, or any agency or instrumentality thereof, the lessee shall be treated as bound for a fixed term notwithstanding any right of the lessee to terminate the contract in the event that sufficient funds are not appropriated to pay amounts due under the contract."]
  -- CA:6006.5@RTC6006.5.19949031
  | .occasional => 
    ["“Occasional sale” includes all of the following:",
     "(a) A sale of property not held or used by a seller in the course of activities for which he or she is required to hold a seller’s permit or permits or would be required to hold a seller’s permit or permits if the activities were conducted in this state, provided that the sale is not one of a series of sales sufficient in number, scope, and character to constitute an activity for which he or she is required to hold a seller’s permit or would be required to hold a seller’s permit if the activity were conducted in this state.",
     "(b) Any transfer of all or substantially all the property held or used by a person in the course of those activities when after the transfer the real or ultimate ownership of the property is substantially similar to that which existed before the transfer. For the purposes of this section, stockholders, bondholders, partners, or other persons holding an ownership interest in a corporation or other entity are regarded as having the “real or ultimate ownership” of the property of the corporation or other entity.",
     "(c) A sale of property, other than hay, by a producer of hay, provided that the sale is not one of a series of sales sufficient in number, scope, or character to constitute an activity for which the producer would be required to hold a seller’s permit if the producer were not also selling hay."]
  -- CA:6006.6@RTC6006.6.19571482
  | .auction => 
    ["“Sale” includes any sale at an auction in respect to tangible personal property which is sold to a successful bidder at the auction upon an agreement or understanding at the time of the sale that the property involved either will not be delivered to the successful bidder or that any amount which he may pay for the property pursuant to the sale will be returned to him. The tax shall be computed in such case upon the amount of the successful bid."]
  -- CA:6007@RTC6007.20154272
  | .retail => 
    ["(a) (1) A “retail sale” or “sale at retail” means a sale for a purpose other than resale in the regular course of business in the form of tangible personal property.",
     "(2) When tangible personal property is delivered by an owner or former owner thereof, or by a factor or agent of that owner, former owner, or factor to a consumer or to a person for redelivery to a consumer, pursuant to a retail sale made by a retailer not engaged in business in this state, the person making the delivery shall be deemed the retailer of that property. He or she shall include the retail selling price of the property in his or her gross receipts or sales price.",
     "(b) (1) Notwithstanding subdivision (a), a “retail sale” or “sale at retail” shall include a sale by a convicted seller of tangible personal property with a counterfeit mark, a counterfeit label, or an illicit label on that property, or in connection with that sale, regardless of whether the sale is for resale in the regular course of business.",
     "(2) For purposes of this subdivision, all of the following shall apply:",
     "(A) A “convicted seller” means a person convicted of a counterfeiting offense, including, but not limited to, a violation under Section 350 or 653w of the Penal Code or Section 2318, 2319, or 2320 of Title 18 of the United States Code on or after the date of sale.",
     "(B) “Counterfeit mark” has the same meaning as that term is defined in Section 2320 of Title 18 of the United States Code.",
     "(C) “Counterfeit label” has the same meaning as that term is defined in Section 2318 of Title 18 of the United States Code.",
     "(D) “Illicit label” has the same meaning as that term is defined in Section 2318 of Title 18 of the United States Code.",
     "(E) Chapter 5 (commencing with Section 17200) of Part 2 of Division 7 of, and Article 1 (commencing with Section 17500) of Chapter 1 of Part 3 of Division 7 of, the Business and Professions Code, and Title 1.5 (commencing with Section 1750) of Part 4 of Division 3 of the Civil Code shall not apply to any person other than a convicted seller.",
     "(F) Notwithstanding Article 2 (commencing with Section 6481) of Chapter 5, any notice of deficiency determination to a convicted seller shall be mailed within one year after the last day of the calendar month following the date of conviction."]
  -- CA:6007.5@RTC6007.5.1955795
  | .construction => 
    ["A sale of tangible personal property to a contractor or subcontractor for use in the performance of contracts with the United States for the construction of improvements on or to real property in this State is a retail sale. The gross receipts from such a sale or the sales price of property so sold shall be included in the measure of the taxes imposed by this part."]
  -- CA:6008@RTC6008.194136
  | .keeping => 
    ["“Storage” includes any keeping or retention in this State for any purpose except sale in the regular course of business or subsequent use solely outside this State of tangible personal property purchased from a retailer."]
  -- CA:6009@RTC6009.19652
  | .use => 
    ["“Use” includes the exercise of any right or power over tangible personal property incident to the ownership of that property, and also includes the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease, except that it does not include the sale of that property in the regular course of business."]
  -- CA:6009@RTC6009.2026233
  | .electronicUse => 
    ["(a) “Use” includes the exercise of any right or power over tangible personal property incident to the ownership of that property, and also includes the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease, except that it does not include the sale of that property in the regular course of business.",
     "(b) For purposes of subdivision (a), the exercise of any right or power over tangible personal property incident to the ownership of that property includes opening, viewing, accessing, downloading, copying, updating, possessing, storing, or manipulating a digital product transferred electronically or accessed remotely.",
     "(c) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6009.1@RTC6009.1.19805461
  | .exportOnly => 
    ["“Storage” and “use” do not include the keeping, retaining or exercising any right or power over tangible personal property for the purpose of subsequently transporting it outside the state for use thereafter solely outside the state, or for the purpose of being processed, fabricated, or manufactured into, attached to or incorporated into, other tangible personal property to be transported outside the state and thereafter used solely outside the state."]
  -- CA:6009.2@RTC6009.2.20154273
  | .convicted => 
    ["(a) Notwithstanding Sections 6008, 6009, and 6009.1, “storage” and “use” each shall include a purchase by a convicted purchaser of tangible personal property with a counterfeit mark, a counterfeit label, or an illicit label on that property, or in connection with that purchase, regardless of whether the purchase is for resale in the regular course of business.",
     "(b) “Convicted purchaser” means a person convicted of a counterfeiting offense, including, but not limited to, a violation under Section 350 or 653w of the Penal Code or Section 2318, 2319, or 2320 of Title 18 of the United States Code on or after the date of purchase.",
     "(c) For purposes of this section, Chapter 5 (commencing with Section 17200) of Part 2 of Division 7 of, and Article 1 (commencing with Section 17500) of Chapter 1 of Part 3 of Division 7 of, the Business and Professions Code, and Title 1.5 (commencing with Section 1750) of Part 4 of Division 3 of the Civil Code shall not apply to any person other than a convicted seller.",
     "(d) “Counterfeit mark” has the same meaning as that term is defined in Section 2320 of Title 18 of the United States Code.",
     "(e) “Counterfeit label” has the same meaning as that term is defined in Section 2318 of Title 18 of the United States Code.",
     "(f) “Illicit label” has the same meaning as that term is defined in Section 2318 of Title 18 of the United States Code.",
     "(g) Notwithstanding Article 2 (commencing with Section 6481) of Chapter 5, any notice of deficiency determination to a convicted purchaser shall be mailed within one year after the last day of the calendar month following the date of conviction."]
  -- CA:6009.5@RTC6009.5.2026234
  | .installOnly => 
    ["(a) For purposes of the use tax liability imposed pursuant to Sections 6052 and 6201.55, “storage” and “use” do not include the keeping, retaining, or exercising of any right or power over a digital product for the purpose of installing or deploying the digital product for use thereafter solely outside the state.",
     "(b) This section shall become operative on January 1, 2027."]
  -- CA:6010@RTC6010.19879154
  | .purchase => 
    ["“Purchase” means and includes:",
     "(a) Any transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of tangible personal property for a consideration. “Transfer of possession” includes only transactions found by the board to be in lieu of a transfer of title, exchange, or barter.",
     "(b) When performed outside this state or when the customer gives a resale certificate pursuant to Article 3 (commencing with Section 6091) of Chapter 2, the producing, fabricating, processing, printing, or imprinting of tangible personal property for a consideration for consumers who furnish either directly or indirectly the materials used in the producing, fabricating, processing, printing, or imprinting.",
     "(c) A transaction whereby the possession of property is transferred but the seller retains the title as security for the payment of the price.",
     "(d) A transfer for a consideration of tangible personal property which has been produced, fabricated, or printed to the special order of the customer, or of any publication.",
     "(e) Any lease of tangible personal property in any manner or by any means whatsoever, for consideration, except a lease of:",
     "(1) Motion pictures or animated motion pictures, including television, films, and tapes.",
     "(2) Linen supplies and similar articles when an essential part of the lease agreement is the furnishing of the recurring service of laundering or cleaning the articles.",
     "(3) Household furnishings with a lease of the living quarters in which they are to be used.",
     "(4) Mobile transportation equipment for use in transportation of persons or property as defined in Section 6023.",
     "(5) Tangible personal property leased in substantially the same form as acquired by the lessor or leased in substantially the same form as acquired by a transferor, as to which the lessor or transferor has paid sales tax reimbursement or has paid use tax measured by the purchase price of the property. For purposes of this paragraph, “transferor” shall mean the following:",
     "(A) A person from whom the lessor acquired the property in a transaction described in subdivision (b) of Section 6006.5.",
     "(B) A decedent from whom the lessor acquired the property by will or the laws of succession.",
     "(6) A mobilehome, as defined in Sections 18008 and 18211 of the Health and Safety Code, other than a mobilehome originally sold new prior to July 1, 1980, and not subject to local property taxation.",
     "(7) Paragraphs (1) and (5) and Section 6094.1 shall not apply to rentals or leases of video cassettes, video tapes, and video discs for private use under which the lessee or renter does not obtain or acquire the right to license, broadcast, exhibit, or reproduce the video cassette, video tape, or video disc."]
  -- CA:6010@RTC6010.2026235
  | .electronicPurchase => 
    ["“Purchase” means and includes:",
     "(a) Any transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of tangible personal property for a consideration. “Transfer of possession” includes only transactions found by the department to be in lieu of a transfer of title, exchange, or barter.",
     "(b) When performed outside this state or when the customer gives a resale certificate pursuant to Article 3 (commencing with Section 6091) of Chapter 2, the producing, fabricating, processing, printing, or imprinting of tangible personal property for a consideration for consumers who furnish either directly or indirectly the materials used in the producing, fabricating, processing, printing, or imprinting.",
     "(c) A transaction whereby the possession of property is transferred but the seller retains the title as security for the payment of the price.",
     "(d) A transfer for a consideration of tangible personal property which has been produced, fabricated, or printed to the special order of the customer, or of any publication.",
     "(e) Any lease of tangible personal property in any manner or by any means whatsoever, for consideration, except a lease of:",
     "(1) Motion pictures or animated motion pictures, including television, films, and tapes.",
     "(2) Linen supplies and similar articles when an essential part of the lease agreement is the furnishing of the recurring service of laundering or cleaning the articles.",
     "(3) Household furnishings with a lease of the living quarters in which they are to be used.",
     "(4) Mobile transportation equipment for use in transportation of persons or property as defined in Section 6023.",
     "(5) Tangible personal property leased in substantially the same form as acquired by the lessor or leased in substantially the same form as acquired by a transferor, as to which the lessor or transferor has paid sales tax reimbursement or has paid use tax measured by the purchase price of the property. For purposes of this paragraph, “transferor” shall mean the following:",
     "(A) A person from whom the lessor acquired the property in a transaction described in subdivision (b) of Section 6006.5.",
     "(B) A decedent from whom the lessor acquired the property by will or the laws of succession.",
     "(6) A mobilehome, as defined in Sections 18008 and 18211 of the Health and Safety Code, other than a mobilehome originally sold new prior to July 1, 1980, and not subject to local property taxation.",
     "(7) Paragraphs (1) and (5) and Section 6094.1 shall not apply to rentals or leases of video cassettes, video tapes, and video discs for private use under which the lessee or renter does not obtain or acquire the right to license, broadcast, exhibit, or reproduce the video cassette, video tape, or video disc.",
     "(f) Any transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of a digital product transferred on tangible storage media for a consideration.",
     "(g) Any permanent or temporary transfer of the right, in any manner or by any means whatsoever, to open, view, access, download, copy, update, possess, store, manipulate, or otherwise use a digital product transferred electronically or accessed remotely for a consideration, beginning January 1, 2027.",
     "(h) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6010.1@RTC6010.1.19652
  | .lessee => 
    ["The possession of tangible personal property by a lessee, or by another person at the direction of the lessee, is a continuing purchase for use in this state by the lessee as respects any period of time the leased property is situated in this state, irrespective of the time or place of delivery of the property to the lessee or such other person."]
  -- CA:6010.3@RTC6010.3.19681061
  | .printType => 
    ["“Sale” and “purchase,” for the purposes of this part, do not include (a) the fabrication or transfer by a typographer of composed type or reproduction proofs thereof for use in the preparation of printed matter, or (b) the fabrication or transfer of such reproduction proofs or impressed mats when the fabrication is for, and the transfer is to, a printer or publisher for use in printing.",
     "The foregoing provisions shall not apply to the fabrication or transfer of a “pasteup,” “mechanical” or “assembly” of which a reproduction proof is a component part."]
  -- CA:6010.4@RTC6010.4.1972640
  | .pool => 
    ["If two or more persons engaged in the production and distribution of motion pictures for use in any media form a partnership for the purpose of reducing the cost of producing motion pictures through the sharing of the use of equipment, studio facilities and the services of personnel, the furnishing (without transferring title to tangible personal property) of such equipment, facilities and services by the partnership to its members for the purpose of the production of motion pictures by its members shall not constitute either a “sale” or “purchase.”"]
  -- CA:6010.5@RTC6010.5.19651960
  | .physical => 
    ["For the purposes of this part, the place of the sale or purchase of tangible personal property is the place where the property is physically located at the time the act constituting the sale or purchase, as defined in this part, takes place."]
  -- CA:6010.5@RTC6010.5.2026236
  | .atSale => 
    ["(a) Subject to subdivision (b), for the purposes of this part, the place of the sale or purchase of tangible personal property is the place where the property is physically located at the time the act constituting the sale or purchase, as defined in this part, takes place.",
     "(b) (1) For a digital product transferred on tangible storage media, the place of the sale or purchase of that digital product shall be the place where the tangible storage media is physically located at the time the act constituting the sale or purchase takes place.",
     "(2) If the sale or purchase of a digital product that is not transferred on tangible storage media is an in-person sale or purchase at a location of the seller for which the seller is required to hold a seller’s permit pursuant to Section 6066, the place of the sale or purchase of the digital product transferred electronically or accessed remotely shall be the seller’s place of business in this state where the in-person sale or purchase occurred.",
     "(3) (A) If the sale or purchase of a digital product that is not transferred on tangible storage media is not an in-person sale or purchase, the place of the sale or purchase of a digital product transferred electronically or accessed remotely shall be deemed to be the purchaser’s known address in this state shown in the seller’s records maintained in good faith in the ordinary course of business.",
     "(B) If the purchaser provided more than one address to the seller during the consummation of the sale or purchase, the purchaser’s known address shall be determined from those addresses in this state in the following order of priority:",
     "(i) The purchaser’s billing address.",
     "(ii) The purchaser’s shipping or delivery address.",
     "(iii) The mailing address associated with the purchaser’s payment instrument.",
     "(iv) The purchaser’s mailing address.",
     "(C) If a purchaser does not provide an address to the seller during the consummation of the sale or purchase, the purchaser’s known address in this state shall be determined from the addresses in this state the purchaser previously provided to the seller in the following order of priority:",
     "(i) The purchaser’s most recent billing address.",
     "(ii) The purchaser’s most recent shipping or delivery address.",
     "(iii) The purchaser’s most recent mailing address associated with the purchaser’s payment instrument.",
     "(iv) The purchaser’s most recent mailing address.",
     "(4) If neither paragraph (2) or (3) apply, the place of the sale or purchase of a digital product transferred electronically or accessed remotely shall be deemed to be outside of this state.",
     "(c) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6010.5.1@RTC6010.5.1.2026237
  | .atUse => 
    ["(a) The place of use of a digital product shall be the place where any right or power is exercised over the digital product. The right or power to remotely access a digital product is exercised at the place where the person accessing the digital product is located.",
     "(b) It shall be presumed that a digital product that was purchased outside of this state, as determined pursuant to Section 6010.5, and used in this state within 90 days from the date of sale or purchase was purchased for storage, use, or other consumption in this state.",
     "(c) This section shall become operative on January 1, 2027."]
  -- CA:6010.6@RTC6010.6.198811571
  | .production => 
    ["(a) Except as provided in subdivision (c), “sale” and “purchase,” for the purposes of this part, do not include any of the following:",
     "(1) The performance of any qualified production services in connection with the production of all or any part of any qualified motion picture. Persons performing those qualified production services are consumers of paintings, models, and art work used by those filming special effects, titles, or credits, and of film, tape, or other embodiment upon which sound, visual images, or computer-generated graphics are created or recorded, notwithstanding that title to the property may be transferred pursuant to the qualified production services contract.",
     "(2) Any transfer of all or any part of any qualified motion picture, or any interest therein or any rights relating thereto, under either of the following circumstances:",
     "(A) The transfer is made prior to the date that the qualified motion picture is exhibited or broadcast to its general audience.",
     "(B) The transfer is made to any person or persons holding, either directly or indirectly, or by affiliation, any exploitation rights obtained prior to the date that the qualified motion picture is exhibited or broadcast to its general audience.",
     "(b) For purposes of this section:",
     "(1) “Motion picture” means any audiovisual work (at any stage of the production thereof) consisting of a series of related images, either on film, tape, or other embodiment, whether photographic, or otherwise, and for these purposes, includes all physical materials comprising part of, or synchronized with, the motion picture, including the original, duplicate, and other negatives, intermediary film products, tapes, prints and original, duplicate, and other sound or visual recordings created to accompany the pictorial material depicted in the motion picture.",
     "(2) “Produce or production of any qualified motion picture” means to originate, create, invent, design, devise, develop, photograph, edit, record, imprint, adapt, alter, make, process, fabricate, assemble, construct, or manufacture all or any part of that qualified motion picture by any means, method, or devise of any kind or character, whether before or after commencement of principal photography.",
     "(3) “Qualified motion picture” means any motion picture, whether or not the production of that motion picture is completely finished, which is produced, adapted, or altered for exploitation in, on, or through any medium or by any device, including, but not limited to, a motion picture produced for exploitation in movie theaters, through any form of television, or videocassettes, videotapes, or videodiscs, in amusement parks, or on commercial carriers, for any purpose, including, but not limited to, for any entertainment, commercial, advertising, promotional, industrial, or educational purpose. Qualified motion picture includes, but is not limited to, all adapted versions thereof (whether adapted for exploitation in any language, for any media, or otherwise) creative advertising, and publicity materials, such as trailers, television spots, or featurettes. Qualified motion picture does not include motion pictures produced for private noncommercial use, such as weddings or graduations.",
     "(4) “Qualified production services” means any fabrication performed by any person in any capacity (whether as an employee, agent, independent contractor, or otherwise) on film, tape, or other audiovisual embodiment in connection with the production of all or any part of any qualified motion picture, including, but not limited to, photography, sound, music, special effects, animation, adaptation (language, media, electronic, or otherwise), technological modifications, computer graphics, dubbing, mixing, editing, or cutting services. “Qualified production services” do not include services or other work to manufacture release prints or to duplicate tapes for exhibition or broadcast.",
     "(5) “Transfer” means any change of title or possession in any manner or form by any means whatsoever, conditional or otherwise, including, but not limited to, any sale, assignment, exchange, lease, license, or barter.",
     "(6) “Rights relating to any qualified motion picture” includes, but is not limited to, any and all rights to produce or exploit all or any part of the qualified motion picture by any means and in or through any medium.",
     "(7) “Exploit” or “exploitation” with respect to any qualified motion picture includes, but is not limited to, exhibiting, broadcasting, telecasting, displaying, projecting, transmitting, duplicating, reproducing, distributing, promoting, advertising, commercializing, merchandising, marketing, or otherwise using all or any part of the qualified motion picture in any or all media markets and territories and by any or all means, methods, modes, processes, and devices or delivery systems of every kind and character. “Exploitation” includes each and every act comprising part of any phase of the process of exploiting all or any qualified motion picture, whether before or after commencement of principal photography.",
     "(c) Subdivision (a) shall not apply to any of the following:",
     "(1) Any sale or purchase of raw film or videotape stock.",
     "(2) Any sale or purchase of release prints or tapes for exhibition or broadcast.",
     "(3) Any rentals or leases of videocassettes, videotapes, or videodiscs for private use, as described in paragraph (7) of subdivision (g) of Section 6006 and paragraph (7) of subdivision (e) of Section 6010."]
  -- CA:6010.7@RTC6010.7.19781211
  | .chemical => 
    ["Paragraph (5) of subdivision (g) of Section 6006, paragraph (5) of subdivision (e) of Section 6010, and Section 6094.1 shall have no application to a lease of a chemical toilet unit. Such a lease is a “sale” and “purchase” and the taxes imposed by this part apply measured by the lease or rental price accordingly, regardless of whether the unit is leased in substantially the same form as acquired and regardless of whether sales tax or use tax has been paid with respect to the chemical toilets at the time of their acquisition."]
  -- CA:6010.8@RTC6010.8.20252116
  | .contractor => 
    ["(a) (1) “Sale” and “purchase” do not include any lease or transfer of title of tangible personal property constituting any project to any participating party.",
     "(2) On and after September 21, 2018, “sale” and “purchase” do not include any lease or transfer of title of tangible personal property constituting any project to any contractor for use in the performance of a construction contract for the participating party that will use that property as an integral part of the approved project.",
     "(b) As used in this section, “project” has the meaning specified in subparagraph (B) of paragraph (8) of subdivision (a) of Section 26003 of the Public Resources Code and “participating party” has the meaning specified in subparagraph (B) of paragraph (7) of subdivision (a) of Section 26003 of the Public Resources Code.",
     "(c) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:6010.8@RTC6010.8.20252117
  | .participation => 
    ["(a) “Sale” and “purchase” do not include any lease or transfer of title of tangible personal property constituting any project to any participating party. As used in this section, “project” has the meaning specified in subparagraph (B) of paragraph (7) of subdivision (a) of Section 26003 of the Public Resources Code and “participating party” has the meaning specified in subparagraph (B) of paragraph (6) of subdivision (a) of Section 26003 of the Public Resources Code.",
     "(b) This section shall become operative on January 1, 2028."]
  -- CA:6010.9@RTC6010.9.198212742
  | .custom => 
    ["“Sale” and “purchase,” for the purposes of this part, do not include the design, development, writing, translation, fabrication, lease, or transfer for a consideration of title or possession, of a custom computer program, other than a basic operational program (as defined in Section 995.2), either in the form of written procedures or in the form of storage media on which, or in which, the program is recorded, or any required documentation or manuals designed to facilitate the use of the custom computer program so transferred.",
     "As used in this section:",
     "(a) “Storage media” includes punched cards, tapes, discs, diskettes, or drums on which computer programs may be embodied or stored.",
     "(b) “Computer” does not include tape-controlled automatic drilling, milling, or other manufacturing machinery or equipment.",
     "(c) “Computer program” means the complete plan for the solution of a problem, such as the complete sequence of automatic data-processing equipment instructions necessary to solve a problem and includes both systems and application programs and subdivisions, such as assemblers, compilers, routines, generators, and utility programs.",
     "(d) “Custom computer program” means a computer program prepared to the special order of the customer and includes those services represented by separately stated charges for modifications to an existing prewritten program which are prepared to the special order of the customer. The term does not include a “canned” or prewritten computer program which is held or existing for general or repeated sale or lease, even if the prewritten or “canned” program was initially developed on a custom basis or for in-house use. Modification to an existing prewritten program to meet the customer’s needs is custom computer programming only to the extent of the modification."]
  -- CA:6010.9@RTC6010.9.2026238
  | .customRevised => 
    ["(a) “Sale” and “purchase,” for the purposes of this part, do not include the design, development, writing, translation, fabrication, lease, or transfer for a consideration of title or possession, of custom computer software, other than a basic operational program, either in the form of written procedures or in the form of tangible storage media on which, or in which, the custom computer software is recorded, or any required documentation or manuals designed to facilitate the use of the custom computer software so transferred.",
     "(b) As used in this section:",
     "(1) “Basic operational program” has the meaning defined in Section 995.2.",
     "(2) “Computer” means an electronic device, including word processing equipment, that is programmable and includes a processor (CPU) and internal memory.",
     "(3) “Computer software” means a set of coded instructions designed to cause a computer or automatic data processing equipment to perform a task.",
     "(4) (A) “Custom computer software” means computer software prepared to the special order of a single customer and includes those services represented by separately stated charges for modifications to existing prewritten computer software that are prepared to the special order of the customer.",
     "(B) “Custom computer software” does not include prewritten computer software that is held or existing for general or repeated sale or lease, even if the prewritten computer software was initially developed on a custom basis or for in-house use. Modification to existing prewritten computer software to meet the customer’s needs is custom computer software only to the extent of the modification.",
     "(c) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6010.10@RTC6010.10.202571019
  | .climate => 
    ["(a) “Sale” and “purchase,” for the purposes of this part, do not include any transfer of title of tangible personal property constituting any project or pollution control facility to the Capital Programs and Climate Financing Authority by any participating party, nor any lease or transfer of title of tangible personal property constituting any project or pollution control facility by the authority to any participating party, when the transfer or lease is made pursuant to Division 27 (commencing with Section 44500) of the Health and Safety Code. The terms “project,” “pollution control facility,” and “participating party” as used in this section have the meanings ascribed to them in Sections 44506 and 44508 of the Health and Safety Code.",
     "(b) This section shall only apply to a project or pollution control facility that is a “project” or “pollution control facility” as defined in Section 44508 of the Health and Safety Code as amended by Chapter 756 of the Statutes of 1999.",
     "(c) This section shall not apply to a project for which the authority refunds bonds or evidences of indebtedness not originally issued by the authority, and the authority makes a finding that the project being refinanced qualifies as a project under Division 27 (commencing with Section 44500) of the Health and Safety Code."]
  -- CA:6010.11@RTC6010.11.198415111
  | .transitLease => 
    ["“Sale” and “purchase,” for the purpose of this part, do not include any transfer of a qualified mass commuting vehicle pursuant to a safe harbor lease arrangement described in Section 168(f)(8) of the Internal Revenue Code of 1954, as amended by Section 208 of Public Law 97-248, Section 5 of Public Law 97-354, and Section 102 of Public Law 97-448, or pursuant to a sale-leaseback or lease-leaseback arrangement which includes a safe harbor lease arrangement. For purposes of this section, “qualified mass commuting vehicle” means a qualified mass commuting vehicle as defined in Section 103(b)(9) of the Internal Revenue Code of 1954."]
  -- CA:6010.15@RTC6010.15.2026761
  | .redemption => 
    ["(a) “Sale” and “purchase” for the purposes of this part do not include the transfer of title to vested property by a pawnbroker to a person who pledged the property to the pawnbroker as security for a loan and from whom title to the property transferred to the pawnbroker pursuant to Section 21201 of the Financial Code, if all of the following requirements are met:",
     "(1) The transfer occurs no more than six months after title to the property transferred to the pawnbroker from the person pursuant to Section 21201 of the Financial Code.",
     "(2) As consideration for the transfer of the property, the person is required to pay the pawnbroker only the remaining unpaid balance of the loan, including accrued charges and interest, as of the date the pawnbroker becomes vested with title to the property, together with one of the following:",
     "(A) For an original loan amount not exceeding two thousand four hundred ninety-nine dollars and ninety-nine cents ($2,499.99), charges and interest allowable under the loan pursuant to Chapter 2 (commencing with Section 21200) of Division 8 of the Financial Code, from the date the pawnbroker is vested with title to the property to the date of the transfer to the person who pledged the property.",
     "(B) For an original loan amount of two thousand five hundred dollars ($2,500) or more, charges and interest due in accordance with the last monthly contractual interest rate, from the date the pawnbroker is vested with title to the property until the date of the transfer to the person who pledged the property.",
     "(3) The person has proof, such as a receipt or similar document provided to the purchaser, that the person originally paid sales tax on the item.",
     "(b) As used in this section:",
     "(1) “Pawnbroker” has the meaning described in Section 21000 of the Financial Code.",
     "(2) “Vested property” has the meaning described in subdivision (b) of Section 21002 of the Financial Code.",
     "(c) This section shall become inoperative on January 1, 2032."]
  -- CA:6010.30@RTC6010.30.19997991
  | .drawings => 
    ["(a) “Sale” and “purchase,” for the purpose of this part, do not include the transfer of original drawings, sketches, illustrations, or paintings by an artist or designer at a social gathering for entertainment purposes, if all of the following requirements are met:",
     "(1) Substantially all of the drawings, sketches, illustrations, or paintings are delivered by the artist or designer to a person or persons other than the purchaser.",
     "(2) Substantially all of the drawings, sketches, illustrations, or paintings are received by a person or persons, other than the purchaser, at no cost to the person or persons who become the owner of the drawings, sketches, illustrations, or paintings.",
     "(3) The charge for the drawings, sketches, illustrations, or paintings is based on a preset fee.",
     "(4) The fee charged for the drawings, sketches, illustrations, or paintings is contingent upon a minimum number of at least three drawings, sketches, illustrations, or paintings to be produced by the artist or designer at the social gathering.",
     "(b) For purposes of this section, “substantially all” means 80 percent or more."]
  -- CA:6010.40@RTC6010.40.19993612
  | .pets => 
    ["“Sale” and “purchase,” for the purpose of this part, do not include the transfer by a city, city and county, county, or other local government animal shelter or a nonprofit animal welfare organization of any animal to an individual for use as a pet, or any charges made by the government shelter or nonprofit organization for services in connection with the transfer of that animal, including, but not limited to, the spaying or neutering or future spaying or neutering of the animal, or any vaccination, future vaccination, or similar service. For purposes of this section, “nonprofit animal welfare organization” means any organization formed and operated for the primary purpose of prevention of abuse, neglect, or exploitation of animals and that qualifies for the exemption from taxation pursuant to Section 23701d."]
  -- CA:6010.50@RTC6010.50.19947711
  | .wildlife => 
    ["(a) For purposes of this part, “sale” and “purchase” do not include any transfer of an endangered or threatened animal or plant species acquired or disposed of through a trade or exchange between nonprofit zoological societies or between a member of the American Zoo and Aquarium Association (AZA) and a nonprofit zoological society.",
     "(b) For purposes of this section and Section 6366.5, “endangered or threatened animal or plant species” means animals or plants that are any of the following:",
     "(1) Listed in Appendix I, II, or III to the Convention for International Trade of Endangered Species.",
     "(2) Listed as endangered or threatened by the United States Department of the Interior, Fish and Wildlife Service.",
     "(c) For purposes of this section and Section 6366.5, a “nonprofit zoological society” includes both of the following:",
     "(1) A zoological society operated for charitable, educational, or scientific purposes and qualified for exemption under Section 501(c)(3) of the Internal Revenue Code.",
     "(2) A zoological park owned or operated by a city, county, or other instrumentality of any state or foreign government."]
  -- CA:6010.65@RTC6010.65.19942861
  | .acquisitionLeaseback => 
    ["(a) “Sale” and “purchase,” for purposes of this part, do not include any transfer of title to, nor any lease of, tangible personal property pursuant to an acquisition sale and leaseback. An acquisition sale and leaseback is a sale by a person and leaseback to that person of tangible personal property where both of the following conditions are satisfied:",
     "(1) That person has paid sales tax reimbursement or use tax with respect to that person’s purchase of the property.",
     "(2) The acquisition sale and leaseback is consummated within 90 days of that person’s first functional use of the property.",
     "(b) “Sale” and “purchase” include, for purposes of this part, the transfer of title to a lessee upon termination of an acquisition sale and leaseback.",
     "(c) This section shall apply to acquisition sale and leaseback arrangements executed on or after the operative date of this section."]
  -- CA:6011@RTC6011.20025931
  | .salesPrice => 
    ["(a) “Sales price” means the total amount for which tangible personal property is sold or leased or rented, as the case may be, valued in money, whether paid in money or otherwise, without any deduction on account of any of the following:",
     "(1) The cost of the property sold.",
     "(2) The cost of materials used, labor or service cost, interest charged, losses, or any other expenses.",
     "(3) The cost of transportation of the property, except as excluded by other provisions of this section.",
     "(b) The total amount for which the property is sold or leased or rented includes all of the following:",
     "(1) Any services that are a part of the sale.",
     "(2) Any amount for which credit is given to the purchaser by the seller.",
     "(3) The amount of any tax imposed by the United States upon producers and importers of gasoline and the amount of any tax imposed pursuant to Part 2 (commencing with Section 7301) of this division.",
     "(c) “Sales price” does not include any of the following:",
     "(1) Cash discounts allowed and taken on sales.",
     "(2) The amount charged for property returned by customers when that entire amount is refunded either in cash or credit, but this exclusion shall not apply in any instance when the customer, in order to obtain the refund, is required to purchase other property at a price greater than the amount charged for the property that is returned. For the purpose of this section, refund or credit of the entire amount shall be deemed to be given when the purchase price less rehandling and restocking costs are refunded or credited to the customer. The amount withheld for rehandling and restocking costs may be a percentage of the sales price determined by the average cost of rehandling and restocking returned merchandise during the previous accounting cycle.",
     "(3) The amount charged for labor or services rendered in installing or applying the property sold.",
     "(4) (A) The amount of any tax (not including, however, any manufacturers’ or importers’ excise tax, except as provided in subparagraph (B)) imposed by the United States upon or with respect to retail sales whether imposed upon the retailer or the consumer.",
     "(B) The amount of manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for which the purchaser certifies that he or she is entitled to either a direct refund or credit against his or her income tax for the federal excise tax paid or for which the purchaser issues a certificate pursuant to Section 6245.5.",
     "(5) The amount of any tax imposed by any city, county, city and county, or rapid transit district within the State of California upon or with respect to retail sales of tangible personal property, measured by a stated percentage of sales price or gross receipts, whether imposed upon the retailer or the consumer.",
     "(6) The amount of any tax imposed by any city, county, city and county, or rapid transit district within the State of California with respect to the storage, use or other consumption in that city, county, city and county, or rapid transit district of tangible personal property measured by a stated percentage of sales price or purchase price, whether the tax is imposed upon the retailer or the consumer.",
     "(7) Separately stated charges for transportation from the retailer’s place of business or other point from which shipment is made directly to the purchaser, but the exclusion shall not exceed a reasonable charge for transportation by facilities of the retailer or the cost to the retailer of transportation by other than facilities of the retailer. However, if the transportation is by facilities of the retailer, or the property is sold for a delivered price, this exclusion shall be applicable solely with respect to transportation which occurs after the purchase of the property is made.",
     "(8) Charges for transporting landfill from an excavation site to a site specified by the purchaser, either if the charge is separately stated and does not exceed a reasonable charge or if the entire consideration consists of payment for transportation.",
     "(9) The amount of any motor vehicle, mobilehome, or commercial coach fee or tax imposed by and paid the State of California that has been added to or is measured by a stated percentage of the sales or purchase price of a motor vehicle, mobilehome, or commercial coach.",
     "(10) (A) The amount charged for intangible personal property transferred with tangible personal property in any technology transfer agreement, if the technology transfer agreement separately states a reasonable price for the tangible personal property.",
     "(B) If the technology transfer agreement does not separately state a price for the tangible personal property, and the tangible personal property or like tangible personal property has been previously sold or leased, or offered for sale or lease, to third parties at a separate price, the price at which the tangible personal property was sold, leased, or offered to third parties shall be used to establish the retail fair market value of the tangible personal property subject to tax. The remaining amount charged under the technology transfer agreement is for the intangible personal property transferred.",
     "(C) If the technology transfer agreement does not separately state a price for the tangible personal property, and the tangible personal property or like tangible personal property has not been previously sold or leased, or offered for sale or lease, to third parties at a separate price, the retail fair market value shall be equal to 200 percent of the cost of materials and labor used to produce the tangible personal property subject to tax. The remaining amount charged under the technology transfer agreement is for the intangible personal property transferred.",
     "(D) For purposes of this paragraph, “technology transfer agreement” means any agreement under which a person who holds a patent or copyright interest assigns or licenses to another person the right to make and sell a product or to use a process that is subject to the patent or copyright interest.",
     "(11) The amount of any tax imposed upon diesel fuel pursuant to Part 31 (commencing with Section 60001).",
     "(12) (A) The amount of tax imposed by any Indian tribe within the State of California with respect to a retail sale of tangible personal property measured by a stated percentage of the sales or purchase price, whether the tax is imposed upon the retailer or the consumer.",
     "(B) The exclusion authorized by subparagraph (A) shall only apply to those retailers who are in substantial compliance with this part."]
  -- CA:6011.1@RTC6011.1.19824061
  | .membershipPrice => 
    ["(a) Notwithstanding Section 6011, “sales price” from the sale of tangible personal property by consumer cooperatives, as defined in subdivision (b), shall not include the value of initial or periodic membership fees and the value of labor performed in lieu of, or as part of, monthly membership fees; provided, the exclusion authorized by this section shall not be interpreted to permit consumer cooperatives to exclude from “sales price” the cost of the property sold.",
     "(b) As used in this section, consumer cooperative means a corporation or group of persons composed of ultimate producers or consumers, or both, organized for the purpose of conducting any lawful business primarily for the mutual benefit of its shareholders who may be natural or legal persons, and the earnings, savings, or benefits of which are used for the general welfare of the shareholders or patrons or are distributed in the form of cash, stock, evidences of indebtedness, goods, or services, proportionately and equitably among the persons for which it does business upon the basis of the amount of their transactions or participation in production, or both. However, any such corporation may pay out of its net surplus earnings, savings, or benefits, not to exceed 5 percent interest upon its capital stock."]
  -- CA:6012@RTC6012.20025932
  | .grossReceipts => 
    ["(a) “Gross receipts” mean the total amount of the sale or lease or rental price, as the case may be, of the retail sales of retailers, valued in money, whether received in money or otherwise, without any deduction on account of any of the following:",
     "(1) The cost of the property sold. However, in accordance with any rules and regulations as the board may prescribe, a deduction may be taken if the retailer has purchased property for some other purpose than resale, has reimbursed his or her vendor for tax which the vendor is required to pay to the state or has paid the use tax with respect to the property, and has resold the property prior to making any use of the property other than retention, demonstration, or display while holding it for sale in the regular course of business. If that deduction is taken by the retailer, no refund or credit will be allowed to his or her vendor with respect to the sale of the property.",
     "(2) The cost of the materials used, labor or service cost, interest paid, losses, or any other expense.",
     "(3) The cost of transportation of the property, except as excluded by other provisions of this section.",
     "(4) The amount of any tax imposed by the United States upon producers and importers of gasoline and the amount of any tax imposed pursuant to Part 2 (commencing with Section 7301) of this division.",
     "(b) The total amount of the sale or lease or rental price includes all of the following:",
     "(1) Any services that are a part of the sale.",
     "(2) All receipts, cash, credits and property of any kind.",
     "(3) Any amount for which credit is allowed by the seller to the purchaser.",
     "(c) “Gross receipts” do not include any of the following:",
     "(1) Cash discounts allowed and taken on sales.",
     "(2) Sale price of property returned by customers when that entire amount is refunded either in cash or credit, but this exclusion shall not apply in any instance when the customer, in order to obtain the refund, is required to purchase other property at a price greater than the amount charged for the property that is returned. For the purpose of this section, refund or credit of the entire amount shall be deemed to be given when the purchase price less rehandling and restocking costs are refunded or credited to the customer. The amount withheld for rehandling and restocking costs may be a percentage of the sales price determined by the average cost of rehandling and restocking returned merchandise during the previous accounting cycle.",
     "(3) The price received for labor or services used in installing or applying the property sold.",
     "(4) (A) The amount of any tax (not including, however, any manufacturers’ or importers’ excise tax, except as provided in subparagraph (B)) imposed by the United States upon or with respect to retail sales whether imposed upon the retailer or the consumer.",
     "(B) The amount of manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for which the purchaser certifies that he or she is entitled to either a direct refund or credit against his or her income tax for the federal excise tax paid or for which the purchaser issues a certificate pursuant to Section 6245.5.",
     "(5) The amount of any tax imposed by any city, county, city and county, or rapid transit district within the State of California upon or with respect to retail sales of tangible personal property measured by a stated percentage of sales price or gross receipts whether imposed upon the retailer or the consumer.",
     "(6) The amount of any tax imposed by any city, county, city and county, or rapid transit district within the State of California with respect to the storage, use or other consumption in that city, county, city and county, or rapid transit district of tangible personal property measured by a stated percentage of sales price or purchase price, whether the tax is imposed upon the retailer or the consumer.",
     "(7) Separately stated charges for transportation from the retailer’s place of business or other point from which shipment is made directly to the purchaser, but the exclusion shall not exceed a reasonable charge for transportation by facilities of the retailer or the cost to the retailer of transportation by other than facilities of the retailer. However, if the transportation is by facilities of the retailer, or the property is sold for a delivered price, this exclusion shall be applicable solely with respect to transportation which occurs after the sale of the property is made to the purchaser.",
     "(8) Charges for transporting landfill from an excavation site to a site specified by the purchaser, either if the charge is separately stated and does not exceed a reasonable charge or if the entire consideration consists of payment for transportation.",
     "(9) The amount of any motor vehicle, mobilehome, or commercial coach fee or tax imposed by and paid to the State of California that has been added to or is measured by a stated percentage of the sales or purchase price of a motor vehicle, mobilehome, or commercial coach.",
     "(10) (A) The amount charged for intangible personal property transferred with tangible personal property in any technology transfer agreement, if the technology transfer agreement separately states a reasonable price for the tangible personal property.",
     "(B) If the technology transfer agreement does not separately state a price for the tangible personal property, and the tangible personal property or like tangible personal property has been previously sold or leased, or offered for sale or lease, to third parties at a separate price, the price at which the tangible personal property was sold, leased, or offered to third parties shall be used to establish the retail fair market value of the tangible personal property subject to tax. The remaining amount charged under the technology transfer agreement is for the intangible personal property transferred.",
     "(C) If the technology transfer agreement does not separately state a price for the tangible personal property, and the tangible personal property or like tangible personal property has not been previously sold or leased, or offered for sale or lease, to third parties at a separate price, the retail fair market value shall be equal to 200 percent of the cost of materials and labor used to produce the tangible personal property subject to tax. The remaining amount charged under the technology transfer agreement is for the intangible personal property transferred.",
     "(D) For purposes of this paragraph, “technology transfer agreement” means any agreement under which a person who holds a patent or copyright interest assigns or licenses to another person the right to make and sell a product or to use a process that is subject to the patent or copyright interest.",
     "(11) The amount of any tax imposed upon diesel fuel pursuant to Part 31 (commencing with Section 60001).",
     "(12) (A) The amount of tax imposed by any Indian tribe within the State of California with respect to a retail sale of tangible personal property measured by a stated percentage of the sales or purchase price, whether the tax is imposed upon the retailer or the consumer.",
     "(B) The exclusion authorized by subparagraph (A) shall only apply to those retailers who are in substantial compliance with this part.",
     "For purposes of the sales tax, if the retailers establish to the satisfaction of the board that the sales tax has been added to the total amount of the sale price and has not been absorbed by them, the total amount of the sale price shall be deemed to be the amount received exclusive of the tax imposed. Section 1656.1 of the Civil Code shall apply in determining whether or not the retailers have absorbed the sales tax."]
  -- CA:6012.1@RTC6012.1.19824061.5
  | .membershipSale => 
    ["(a) Notwithstanding Section 6012, “gross receipts” from the sale of tangible personal property by consumer cooperatives, as defined in subdivision (b), shall not include the value of initial or periodic membership fees and the value of labor performed in lieu of, or as part of, monthly membership fees; provided, the exclusion authorized by this section shall not be interpreted to permit consumer cooperatives to exclude from “gross receipts” the cost of the property sold.",
     "(b) As used in this section, consumer cooperative means a corporation or group of persons composed of ultimate producers or consumers, or both, organized for the purpose of conducting any lawful business primarily for the mutual benefit of its shareholders who may be natural or legal persons, and the earnings, savings, or benefits of which are used for the general welfare of the shareholders or patrons or are distributed in the form of cash, stock, evidences of indebtedness, goods, or services, proportionately and equitably among the persons for which it does business upon the basis of the amount of their transactions or participation in production, or both. However, any such corporation may pay out of its net surplus earnings, savings, or benefits, not to exceed 5 percent interest upon its capital stock."]
  -- CA:6012.2@RTC6012.2.198515392
  | .valuation => 
    ["(a) For purposes of this part, “gross receipts” from the sale of a used mobilehome, as defined in Section 18014 of the Health and Safety Code, and the “sales price” of a used mobilehome, sold or stored, used, or otherwise consumed in this state shall be based on the current value of the used mobilehome as specified by a recognized value guide, whenever a registered or legal owner sells a used mobilehome through a person licensed under the Health and Safety Code as a dealer and not on the dealer’s own account or through a licensed real estate broker acting pursuant to Section 10131.6 of the Business and Professions Code, or whenever a purchaser of a used mobilehome is required to pay the use tax to the Department of Housing and Community Development. If the value guide does not specify the model or manufacturer of a used mobilehome, the value of the used mobilehome shall be established by reference to the highest value in the value guide according to age and size or the actual sales price, whichever is less. If the actual sales price of a used mobilehome is less than the current value specified in the value guide, the “sales price” and “gross receipts” shall be based on the actual sales price of the mobilehome as evidenced by purchase documents. The State Board of Equalization shall approve the value guides for use within this state through regulation.",
     "(b) For the purposes of this part, “gross receipts” from the sale of a mobilehome, whether new or used, shall exclude the amount of separately stated escrow fees on the sale of such mobilehome.",
     "(c) For the purposes of this section, the “actual sales price” means the total contract price, including, but not limited to, the value of the mobilehome, in place location, awning, skirting, carport, patio, landscaping, shrubs, unattached furnishings, or other items not part of the mobilehome, and documentation fees."]
  -- CA:6012.3@RTC6012.3.20253546
  | .cancellationOption => 
    ["(a) For purposes of this part, “gross receipts” and “sales price” do not include that portion of the sales price returned to the purchaser of a used motor vehicle or the purchase price for the purchase of a contract cancellation option pursuant to Section 11713.21 of the Vehicle Code.",
     "(b) This section shall remain in effect only until October 1, 2026, and as of that date is repealed."]
  -- CA:6012.3@RTC6012.3.20253547
  | .restocking => 
    ["(a) For purposes of this part, “gross receipts” and “sales price” do not include that portion of the sales price returned to the purchaser of a used motor vehicle or any restocking fees pursuant to Section 1784.43 of the Civil Code.",
     "(b) This section shall become operative October 1, 2026."]
  -- CA:6012.5@RTC6012.5.19623
  | .savedCarriage => 
    ["Nothing in Sections 6011 and 6012 shall affect the exemption afforded under Section 6385 to sales of tangible personal property to a common carrier under the circumstances set forth in Section 6385."]
  -- CA:6012.6@RTC6012.6.19907631
  | .school => 
    ["(a) For the purposes of this part, “gross receipts” from the sale of a factory-built school building, and the “sales price” of a factory-built school building, sold or stored, used, or otherwise consumed in this state shall be 40 percent of the sales price of the factory-built school building to the consumer.",
     "(b) For purposes of this section, “factory-built school building” means any building designed in compliance with state laws for school construction and approved by the structural safety section in the office of the State Architect, which is either wholly manufactured or is in substantial part manufactured at an offsite location, to be assembled, erected, or installed on a site owned or leased by a school district or a community college district.",
     "(c) For purposes of this section, the place of sale or purchase of a factory-built school building is the place of business of the retailer of the factory-built school building as provided in Section 7205, regardless of whether sale of the building includes installation or whether the building is placed upon a permanent foundation."]
  -- CA:6012.7@RTC6012.7.198012462
  | .factory => 
    ["(a) For the purposes of this part, “gross receipts” from the sale of factory-built housing, and the “sales price” of factory-built housing, sold or stored, used, or otherwise consumed in this state shall be 40 percent of the sales price of the factory-built housing to the consumer.",
     "(b) For purposes of this section, “factory-built housing” includes:",
     "(1) A residential building, dwelling unit or an individual dwelling room or combination of rooms thereof, or building component, assembly, or system manufactured in such a manner that all concealed parts or processes of manufacture cannot be inspected before installation at the building site without disassembly, damage, or destruction of the part, including units designed for use as part of an institution for resident or patient care, which is either wholly manufactured or is in substantial part manufactured at an offsite location to be wholly or partially assembled onsite in accordance with regulations adopted by the Commission of Housing and Community Development of the State of California pursuant to Section 19990 of the Health and Safety Code or in accordance with applicable local building requirements if such factory-built housing is inspected and approved by the local enforcement agency at the place of, and during the time of, manufacture.",
     "(2) “Modular housing,” which is a three-dimensional box or cube-shaped structure or structures making up one or more rooms of a residential building.",
     "(3) “Sectionalized housing,” which generally consists of two modules which form a total living unit.",
     "(4) “Modular,” “utility,” or “wet cores,” which are three-dimensional habitable rooms or modules and which are generally comprised of a kitchen or a bathroom or bathrooms.",
     "(c) For purposes of this section, “factory-built housing” does not include:",
     "(1) A “mobilehome,” as defined in Section 18008 of the Health and Safety Code.",
     "(2) “Precut housing packages” where more than 50 percent of the package consists of precut lumber only.",
     "(3) “Panelized construction,” such as walls or components that may become one or more rooms of a building, unless a complete housing package is provided by the builder or manufacturer, such as by providing wall panels, floors, and a roof which will form a complete housing structure.",
     "(4) “Porches” or “awnings” which are not purchased as a part of the original housing package.",
     "(d) If a purchaser certifies in writing to a retailer that the factory-built housing purchased will be consumed in a manner or for a purpose entitling the retailer to exclude 60 percent of the gross receipts or sales price from the measure of tax, and uses the property in some other manner or for some other purpose, the purchaser shall be liable for payment of tax measured by 60 percent of the sales price."]
  -- CA:6012.8@RTC6012.8.198660816
  | .foundation => 
    ["(a) For the purposes of this part, “gross receipts” from the sale of a new mobilehome, and the “sales price” of a new mobilehome sold or stored, used, or otherwise consumed in this state shall be 75 percent of the sales price of the mobilehome to the retailer, if the mobilehome is sold by the retailer to the purchaser for installation on a foundation system pursuant to Section 18551 of the Health and Safety Code for occupancy as a residence, and is thereafter subject to property taxation. The retailer shall be considered to be the consumer for purposes of this part if the sale by the retailer would otherwise have been subject to sales tax and if the retailer is not also the manufacturer of the mobilehome. If the retailer of the mobilehome is the manufacturer, tax shall be measured by an amount equal to 75 percent of the sales price at which a similar mobilehome ready for installation would be sold by the manufacturer to a retailer-consumer in this state.",
     "Notwithstanding any other provision of this part, a retailer may give a resale certificate for the purchase by the retailer of such a mobilehome and shall report the gross receipts or sales price from the purchase with the return for the period during which the mobilehome is sold to the purchaser for installation for occupancy as a residence.",
     "Notwithstanding any other provision of this part, any retailer who is a licensed mobilehome dealer under Section 18002.6 of the Health and Safety Code is a retailer-consumer regardless of whether or not it installs the mobilehome on a foundation system as an improvement to realty. The licensed dealer may give a resale certificate for the purchase of such a mobilehome, and shall report the gross receipts or sales price from the purchase with the return for the period during which the mobilehome is installed by the licensed dealer for occupancy as a residence.",
     "(b) For purposes of this section, a “mobilehome” is defined in Sections 18008 and 18211 of the Health and Safety Code.",
     "(c) If a purchaser certifies in writing to a retailer that the mobilehome purchased will be consumed in a manner or for a purpose entitling the retailer to exclude 25 percent of the gross receipts or sales price to the retailer from the measure of tax, and uses the property in some other manner or for some other purpose which would not be subject to any other exclusion or exemption under this part, the purchaser shall be liable for payment of tax measured by the amount of the sales price to the purchaser less an amount equal to 75 percent of the gross receipts or sales price of the mobilehome to the retailer.",
     "(d) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state of any used mobilehome, the initial retail sale of which qualified for the partial exemption from tax provided for by this section."]
  -- CA:6012.9@RTC6012.9.1980114946
  | .occupancy => 
    ["(a) For the purposes of this part, “gross receipts” from the sale of a new mobilehome, and the “sales price” of a new mobilehome sold or stored, used or otherwise consumed in this state shall be 75 percent of the sales price of the mobilehome to the retailer, if such mobilehome is sold by the retailer to the purchaser for installation for occupancy as a residence pursuant to the requirements of Section 18613 of the Health and Safety Code, and is thereafter subject to property taxation. The retailer shall be considered to be the consumer for purposes of this part if the sale by the retailer would otherwise have been subject to sales tax and if the retailer is not also the manufacturer of the mobilehome. If the retailer of the mobilehome is the manufacturer, tax shall be measured by an amount equal to 75 percent of the sales price at which a similar mobilehome ready for installation would be sold by the manufacturer to a retailer-consumer in this state.",
     "Notwithstanding any other provision of this part, a retailer may give a resale certificate for the purchase by the retailer of such a mobilehome and shall report the gross receipts or sales price from such purchase with the return for the period during which the mobilehome is sold to the purchaser for installation for occupancy as a residence.",
     "(b) For the purpose of this section, a “mobilehome” is defined in Sections 18008 and 18211 of the Health and Safety Code.",
     "(c) If a purchaser certifies in writing to a retailer that the mobilehome purchased will be consumed in a manner or for a purpose entitling the retailer to exclude 25 percent of the gross receipts or sales price to the retailer from the measure of tax, and uses the property in some other manner or for some other purpose which would not be subject to any other exclusion or exemption under this part, the purchaser shall be liable for payment of tax measured by the amount of the sales price to the purchaser less an amount equal to 75 percent of the gross receipts or sales price of the mobilehome to the retailer.",
     "(d) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state of any used mobilehome, the initial retail sale of which qualified for the partial exemption from tax provided for by this section."]
  -- CA:6013@RTC6013.194136
  | .benefit => 
    ["“Business” includes any activity engaged in by any person or caused to be engaged in by him with the object of gain, benefit, or advantage, either direct or indirect."]
  -- CA:6014@RTC6014.19831841
  | .seller => 
    ["“Seller” includes every person engaged in the business of selling tangible personal property of a kind the gross receipts from the retail sale of which are required to be included in the measure of the sales tax.",
     "For the purposes of this section, the phrase “tangible personal property of a kind the gross receipts from the retail sale of which are required to be included in the measure of the sales tax” includes all tangible personal property of a kind the gross receipts from the retail sale of which is, or would be, required to be included in the measure of the sales tax if sold at retail, whether or not the tangible personal property is ever sold at retail or is suitable for sale at retail."]
  -- CA:6015@RTC6015.1991851
  | .merchant => 
    ["(a) “Retailer” includes:",
     "(1) Every seller who makes any retail sale or sales of tangible personal property, and every person engaged in the business of making retail sales at auction of tangible personal property owned by the person or others.",
     "(2) Every person engaged in the business of making sales for storage, use, or other consumption or in the business of making sales at auction of tangible personal property owned by the person or others for storage, use, or other consumption.",
     "(3) Any person conducting a race meeting under Chapter 4 of Division 8 of the Business and Professions Code, with respect to horses which are claimed during such meeting.",
     "(b) When the board determines that it is necessary for the efficient administration of this part to regard any salesmen, representatives, peddlers, or canvassers as the agents of the dealers, distributors, supervisors, or employers under whom they operate or from whom they obtain the tangible personal property sold by them, irrespective of whether they are making sales on their own behalf or on behalf of the dealers, distributors, supervisors, or employers the board may so regard them and may regard the dealers, distributors, supervisors, or employers as retailers for purposes of this part.",
     "(c) Notwithstanding subdivision (b), a newspaper carrier is not a retailer and the retailer is the publisher or distributor for whom the carrier delivers the newspapers. The publisher or distributor is responsible for the tax measured by the price charged to the customer by the carrier."]
  -- CA:6016@RTC6016.194136
  | .tangibleGoods => 
    ["“Tangible personal property” means personal property which may be seen, weighed, measured, felt, or touched, or which is in any other manner perceptible to the senses."]
  -- CA:6016@RTC6016.2026239
  | .electronicGoods => 
    ["(a) “Tangible personal property” means either of the following:",
     "(1) Personal property that can be seen, weighed, measured, felt, touched, or is in any other manner perceptible to the senses.",
     "(2) A digital product and any copyright or patent interests associated therewith.",
     "(b) The amendments made this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6016.1@RTC6016.1.20262310
  | .digital => 
    ["(a) “Digital product” means prewritten computer software transferred on tangible storage media, transferred electronically, or accessed remotely.",
     "(b) “Digital product” does not include any of the following:",
     "(1) A digital asset.",
     "(2) A digital audio work.",
     "(3) A digital audiovisual work.",
     "(4) A digital book.",
     "(5) Digital infrastructure.",
     "(6) A digital video game product.",
     "(7) A digital visual work.",
     "(c) As used in this section:",
     "(1) “Computer” has the meaning defined in Section 6010.9.",
     "(2) “Computer software” has the meaning defined in Section 6010.9.",
     "(3) “Custom computer software” has the meaning defined in Section 6010.9.",
     "(4) “Digital asset” means a digital representation of value that is recorded on a cryptographically secured distributed ledger or any similar technology, as specified by the Secretary of the Treasury of the United States.",
     "(5) “Digital audio work” means a work that results from the fixation of a series of musical, spoken, or other sounds, including a ringtone or music, that is transferred electronically or accessed remotely.",
     "(6) “Digital audiovisual work” means a series of related images that when shown in succession impart an impression of motion, together with accompanying sounds, if any, that is transferred electronically or accessed remotely.",
     "(7) “Digital book” means a work that is generally recognized in the ordinary and usual sense as a book that is transferred electronically or accessed remotely.",
     "(8) “Digital infrastructure” means a cloud-based service provided remotely that allows a user to create, deploy, scale, or run the user’s own computer software on the service provider’s digital platform without managing, operating, or maintaining the user’s own infrastructure, including any hardware, software, networks, and facilities that are required to allow the user to create, deploy, scale, or run the user’s own computer software, required to complete the task.",
     "(9) “Digital video game product” means an electronic, interactive game played for entertainment purposes by manipulating an input device to produce visual feedback on a screen that is transferred electronically or accessed remotely.",
     "(10) “Digital visual work” means artwork created by using computer hardware and software processes which results in artwork in a digital format that is transferred electronically or accessed remotely.",
     "(11) “Prewritten computer software” means computer software that is held or existing for general or repeated sale or lease, even if the prewritten software was initially developed on a custom basis or for in-house use, including the combination of two or more prewritten programs.",
     "(d) This section shall become operative on January 1, 2027."]
  -- CA:6016.2@RTC6016.2.20262311
  | .meansChannel => 
    ["(a) “Accessed remotely” means to have accessed for consideration by use of a digital code, password, or other means prewritten computer software that resides on the vendor’s server or the server of a third party.",
     "(b) “Tangible storage media” means any tangible device or material capable of storing a digital product, including, but not limited to, any internal or external drive, disk, memory card, or other item capable of storing a digital product.",
     "(c) “Transferred electronically” means obtained by the purchaser, by means other than tangible storage media, in a manner that allows the purchaser to open, view, access, download, copy, possess, store, manipulate, update, or otherwise use the digital product.",
     "(d) This section shall become operative on January 1, 2027."]
  -- CA:6016.3@RTC6016.3.19711777
  | .fixtures => 
    ["“Tangible personal property,” for the purpose of this part, includes any leased fixtures if the lessor has the right to remove the fixtures upon breach or termination of the lease, unless the lessor is also the lessor of the realty."]
  -- CA:6016.5@RTC6016.5.19651960
  | .lines => 
    ["Notwithstanding any other provision of law, “tangible personal property,” for purposes of this part, does not include telephone and telegraph lines, electrical transmission and distribution lines, and the poles, towers, or conduit by which they are supported or in which they are contained."]
  -- CA:6017@RTC6017.194136
  | .inState => 
    ["“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:6018@RTC6018.19971841
  | .eye => 
    ["A licensed optometrist, physician and surgeon, pharmacist, or registered dispensing optician is a consumer of and shall not be considered a retailer within the provisions of this part as follows:",
     "(a) In the case of a licensed optometrist or physician and surgeon with respect to the ophthalmic materials used or furnished by him or her, in the performance of his or her professional services in the diagnosis, treatment or correction of conditions of the human eye, including the adaptation of lenses or frames for the aid thereof.",
     "(b) In the case of a licensed pharmacist only with respect to replacement contact lenses dispensed pursuant to Section 4124 of the Business and Professions Code.",
     "(c) In the case of a registered dispensing optician with respect to the dispensing of ophthalmic materials."]
  -- CA:6018.1@RTC6018.1.198515852
  | .vet => 
    ["A licensed veterinarian is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, drugs and medicines used or furnished by him or her in the performance of his or her professional services.",
     "For the purposes of this section, “drugs and medicines” includes substances or preparations intended for use in the diagnosis, cure, mitigation, treatment, or prevention of disease in animals and which is commonly recognized as a substance or preparation intended for this use. The term includes legend drugs, pills and capsules (other than vitamins), liquid medications, injected drugs, ointments, vaccines, intravenous fluids, and medicated soaps if those soaps are available only to veterinarians. The term does not include vitamins, shampoos, pet foods, prescription diet foods, artificial diets, flea powders, and flea sprays."]
  -- CA:6018.2@RTC6018.2.20146432
  | .repayment => 
    ["(a) A qualified veteran may receive from the state a qualified repayment if all provisions of this section are satisfied.",
     "(b) The procedures set forth in this section shall be the procedure and remedy for the claims for a repayment of taxes, interest, or penalties paid by a qualified veteran under the Sales and Use Tax Law (Part 1 (commencing with Section 6001)), Section 35 of Article XIII of the California Constitution, local sales tax imposed in accordance with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), and local transactions and use taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) during the eight-year period beginning on and after April 1, 2002, and before April 1, 2010.",
     "(c) (1) For purposes of this section, a “qualified veteran” means a person who meets all of the following requirements:",
     "(A) The person met the requirements of a qualified itinerant vendor as set forth in Section 6018.3 during the period in which the sales were made.",
     "(B) The person paid to the board taxes imposed under the Sales and Use Tax Law (Part 1 (commencing with Section 6001)), Section 35 of Article XIII of the California Constitution, taxes imposed in accordance with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), and transactions and use taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) during the period beginning April 1, 2002, and before April 1, 2010, for which no sales tax reimbursement was collected from customers, and also paid any interest or penalties associated with those tax liabilities.",
     "(2) “Qualified repayment” means an amount equal to the amount described in subparagraph (B) of paragraph (1), less any amounts previously refunded, credited, or paid to a qualified veteran through any means whatsoever.",
     "(d) (1) Before January 1, 2016, a qualified veteran may file a claim for a qualified repayment with the board.",
     "(2) The claim shall be in writing, and shall be completed in accordance with any instructions or regulations as the board may prescribe, including, but not limited to, proof of payment of the tax, interest, or penalties described in subparagraph (B) of paragraph (1) of subdivision (c).",
     "(3) On or before March 1, 2016, the board shall certify to the Controller the amount of qualified repayments to be made to each qualified veteran pursuant to this section. The total amount of money available to make qualified repayments shall not exceed fifty thousand dollars ($50,000). If the total amount of claims filed exceeds fifty thousand dollars ($50,000), the board shall determine the pro rata share due to each qualified veteran based on the proportion each claim bears to the total amount of claims and shall report that amount for certification.",
     "(4) There is hereby appropriated fifty thousand dollars ($50,000) from the General Fund to the board to make the payments of qualified repayments to qualified veterans.",
     "(5) No interest shall be paid on any qualified repayment made pursuant to this section.",
     "(6) (A) On or before May 1, 2016, the board shall report to the Joint Legislative Budget Committee, the Assembly Committee on Revenue and Taxation, and the Senate Committee on Governance and Finance, the name of each qualified veteran who was issued a qualified repayment pursuant to this section and the amount of the qualified repayment.",
     "(B) The requirement for submitting a report imposed under subparagraph (A) is inoperative on May 1, 2020, pursuant to Section 10231.5 of the Government Code, and the report shall be submitted in compliance with Section 9795 of the Government Code.",
     "(7) Upon notification by the board, the Controller shall transfer any balance remaining from the amount appropriated in paragraph (4) back to the General Fund."]
  -- CA:6018.4@RTC6018.4.19781182
  | .chiropractic => 
    ["A licensed chiropractor is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, vitamins, minerals, dietary supplements, and orthotic devices used or furnished by him in the performance of his professional services."]
  -- CA:6018.5@RTC6018.5.196117
  | .foot => 
    ["A licensed podiatrist is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, the prosthetic materials and inlays used or furnished by him in the performance of his professional services in the diagnosis, treatment, or correction of conditions of the human foot, including the adaptation of arch supports or special footgear for the aid thereof."]
  -- CA:6018.6@RTC6018.6.2010328212
  | .tailoring => 
    ["(a) Any person who received no more than 20 percent of his or her total gross receipts from the alteration of garments during the preceding calendar year is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, property used or furnished by that person in altering new or used clothing, provided that both of the following apply:",
     "(1) That person operates a location or locations as a pickup and delivery point for garment cleaning, or provides spotting and pressing services on the premises but not garment cleaning, or operates a garment cleaning or dyeing plant on the premises.",
     "(2) Seventy-five percent or more of that person’s total gross receipts represent charges for garment cleaning or dyeing services.",
     "(b) Sales tax shall not apply to the charges for alterations specified in subdivision (a). However, that person is a retailer of any other tangible personal property sold to consumers in the regular course of business and sales tax shall apply to the gross receipts from those sales.",
     "(c) For the purpose of this section:",
     "(1) “Cleaning” means wet cleaning and drycleaning.",
     "(2) “Wet cleaning” means the process of cleaning a garment by immersion in water, or by applying manually or by any mechanical device, water, or any detergent and water, or by spraying or brushing the garment with water or water and any detergent, or water vapor, or steam, and includes self-service or coin-operated equipment in whole or in part.",
     "(3) “Drycleaning” means the process of cleaning or renovating wearing apparel, feathers, furs, hats, fabrics, household items, or textiles by immersion and agitation, spraying, vaporization, or immersion only, in a volatile, commercially moisture-free solvent or by the use of a volatile or inflammable product, applied either manually or by means of a mechanical appliance and including self-service or coin-operated equipment in whole or in part.",
     "(4) “Dyeing” means the process of coloring wearing apparel, feathers, furs, hats, fabrics, or textiles by the use of aniline dyes, mordants, or acids, with or without steam, excluding, however, the use of any dye or combination of dyes which is directly soluble or dispersible in water and which does not require chemical alteration of its structure for application, where that dye or combination of dyes is applied to cotton, viscose rayon, or cuprammonium rayon other than wearing apparel.",
     "(5) “Spotting” means the process of removing spots or stains or localized areas of soil from a garment, either before or after, and with or without drycleaning or wet cleaning, by brushing, spraying, or other means of manual or mechanical application, other than immersion, with water, detergents, and volatile or inflammable solvents, chemicals, or any, or all of them.",
     "(6) “Pressing” means the process of restoring the garment to the original shape, dimensions, or contour thereof, or to those in which the same was received from the customer, or as directed by the customer, and the removal of wrinkles, stresses, bulges, and impressions, imprint marks and shine, from a garment by the application of pressure, heat, moisture, water vapor, or steam, or all of them, whether applied manually, or by any mechanical means."]
  -- CA:6018.7@RTC6018.7.198415761
  | .hearing => 
    ["A licensed hearing aid dispenser is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to hearing aids sold or furnished by him or her."]
  -- CA:6018.8@RTC6018.8.198415102
  | .transit => 
    ["The Department of Transportation is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, passenger transportation vehicles, including, but not limited to, rail passenger cars, locomotives, other rail vehicles, bus and van fleets, and ferryboats, which it sells to and leases back from any person pursuant to Article 4 (commencing with Section 14060) of Chapter 1 of Part 5 of Division 3 of Title 2 of the Government Code."]
  -- CA:6018.10@RTC6018.10.20252121
  | .volunteer => 
    ["(a) An all-volunteer fire department is a consumer, and shall not be considered a retailer within this part, of all tangible personal property sold by it, including, but not limited to, hot prepared food products and clothing, if the profits are used solely and exclusively in furtherance of the purposes of the all-volunteer fire department.",
     "(b) For purposes of this section, an “all-volunteer fire department” means an organization that meets all of the following requirements:",
     "(1) A member shall not be paid a regular salary, but a member may be compensated on an hourly or per incident basis.",
     "(2) The purpose of the organization is to protect the lives, property, and environment within a designated geographical area from fires, disasters, and emergency incidents through education, prevention, training, and emergency response.",
     "(3) The organization is regularly organized for volunteer fire department purposes and qualifies as an exempt organization, either under Section 23701d or 23701f of this code or under Section 501(c)(3) or 501(c)(4) of the Internal Revenue Code, having official recognition and full or partial support of the government of the county, city, or district in which the volunteer fire department is located, and that has functions having an exclusive connection with the prevention and extinguishing of fires within the area of the county, city, or district extending official recognition for the benefit of the public generally and to lessen the burdens of the entity of government that would otherwise be obligated to furnish that fire protection.",
     "(c) This section shall not apply if an all-volunteer fire department, in each of the two preceding calendar years, has gross receipts from the sale of tangible personal property of one hundred thousand dollars ($100,000) or more.",
     "(d) For the purpose of complying with Section 41, with respect to the tax expenditure authorized by this section, the Legislature finds and declares all of the following:",
     "(1) The specific purposes of this tax expenditure are all of the following:",
     "(A) To ensure that the entire gross amount of fundraisers continues to stay with all-volunteer fire departments and helps provide critically needed equipment and services.",
     "(B) To help all-volunteer fire departments through this critical time.",
     "(C) To ensure all-volunteer fire departments can afford necessary equipment during fire season.",
     "(2) For the purpose of aiding the Legislature in determining whether this section accomplishes the purposes described in paragraph (1), the California Department of Tax and Fee Administration shall annually estimate the revenue loss associated with the tax expenditure created by this section.",
     "(3) The California Department of Tax and Fee Administration shall report, pursuant to Section 9795 of the Government Code, the information described in paragraph (2) to the Legislature before each year beginning on or after January 1, 2026.",
     "(e) This section shall remain in effect only until January 1, 2031, and as of that date is repealed."]
  -- CA:6019@RTC6019.1951870
  | .frequency => 
    ["Every individual, firm, copartnership, joint venture, trust, business trust, syndicate, association or corporation making more than two retail sales of tangible personal property during any 12-month period, including sales made in the capacity of assignee for the benefit of creditors, or receiver or trustee in bankruptcy, shall be considered a retailer within the provisions of this part in his or its individual, firm, copartnership, joint venture, trust, business trust, syndicate, associate or corporate capacity."]
  -- CA:6020@RTC6020.19823011
  | .diagnostic => 
    ["Producers of X-ray films or photographs for the purpose of diagnosing medical or dental conditions of human beings, excluding use of those products for purely cosmetic purposes, are the consumers of materials and supplies used in the production thereof."]
  -- CA:6021@RTC6021.1959416
  | .vending => 
    ["Notwithstanding any other provision of law, the sales tax applies to the receipts of operators of vending machines located on Army, Navy or Air Force installations and dispensing tangible personal property of a kind the gross receipts from the retail sale of which are subject to tax. This section shall not be deemed to require payment of sales tax measured by receipts of such operators who lease the machines to exchanges of the Army, Air Force, Navy or Marine Corps which acquire title to and sell the merchandise through the machines to authorized purchasers from such exchanges.",
     "The term “operator,” as used herein, means any person who owns or possesses vending machines and who controls the operations of the machines, as by placing the merchandise therein or removing the coins therefrom, and who has access thereto for any purpose connected with the sale of merchandise through the machines, and whose compensation is based, in whole or in part, upon receipts from sales made through such machines."]
  -- CA:6022@RTC6022.19631858
  | .vehicle => 
    ["“Vehicle” and “motor vehicle,” as used in this part, shall have the meanings ascribed to them in Sections 415 and 670 of the Vehicle Code."]
  -- CA:6023@RTC6023.19711777
  | .transport => 
    ["“Mobile transportation equipment” includes equipment such as railroad cars and locomotives, buses, trucks (except “one-way rental trucks”), truck tractors, truck trailers, dollies, bogies, chassis, reusable cargo shipping containers, aircraft and ships, and tangible personal property which is or becomes a component part of such equipment. “Mobile transportation equipment” does not include passenger vehicles as defined in Section 465 of the Vehicle Code, trailers and baggage containers designed for hauling by passenger vehicles, or “one-way rental trucks” as defined and identified pursuant to Section 6024."]
  -- CA:6024@RTC6024.19711777
  | .trucks => 
    ["“One-way rental trucks” are motortrucks of a kind required to be registered under the Vehicle Code, not exceeding the manufacturer’s gross vehicle weight rating of 24,000 pounds, which are principally employed by a person in the rental business in being leased out for short-term periods of not more than 31 days to individual customers for one-way or local hauling of personal property of the customers, and which upon acquisition or being employed in this state by the person are identified to the board, in such manner as the board may prescribe, for employment in such one-way or local hauling. Upon the leasing of such a truck to a customer, the person shall make known to the customer the fact that the vehicle is designated as a one-way rental truck and any taxes imposed by this part which are payable measured by the rentals."]
  -- CA:6051@RTC6051.19911172
  | .baseSale => 
    ["For the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 21/2 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on or after August 1, 1933, and to and including June 30, 1935, and at the rate of 3 percent thereafter, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter."]
  -- CA:6051.1@RTC6051.1.1989142
  | .temporarySale => 
    ["(a) Notwithstanding Section 6051, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 5 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on and after the operative date of this subdivision.",
     "(b) Subdivision (a) shall become operative on December 1, 1989, and shall cease to be operative on January 1, 1991.",
     "(c) The rate prescribed by Section 6051 shall be applicable on and after the first day following the date subdivision (a) ceases to be operative pursuant to subdivision (b)."]
  -- CA:6051.15@RTC6051.15.2017255
  | .earmarkSale => 
    ["(a) Notwithstanding Section 7101 or any other law, the amount of revenues, net of refunds, collected pursuant to Section 6051 and attributable to a rate of 1.0625 percent shall, subject to subdivision (b), be deposited in the State Treasury to the credit of the Local Revenue Fund 2011, as established pursuant to Section 30025 of the Government Code, and shall be used exclusively for the public safety purposes for which that fund is created.",
     "(b) The amount of revenues derived from any tax or tax increase enacted after July 1, 2011, that is deposited in the Local Revenue Fund 2011 shall be applied to reduce the amount otherwise required to be deposited in that fund pursuant to subdivision (a).",
     "(c) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund 2011 than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund 2011 for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6051.2@RTC6051.2.2017256
  | .localSale => 
    ["(a) In addition to the taxes imposed by Section 6051 and any other provision of this part, for the privilege of selling tangible personal property at retail, a tax is hereby imposed upon all retailers at the rate of 1/2 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on and after July 15, 1991.",
     "(b) All revenues received pursuant to this section shall be deposited in the State Treasury to the credit of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code.",
     "(c) This section shall cease to be operative on the first day of the first month of the calendar quarter following notification to the board by the Department of Finance of a final judicial determination by the California Supreme Court or any California court of appeal that the revenues collected pursuant to this section and Section 6201.2 that are deposited in the Local Revenue Fund are either of the following:",
     "(1) “General Fund proceeds of taxes appropriated pursuant to Article XIIIB of the California Constitution,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
     "(2) “Allocated local proceeds of taxes,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
     "(d) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6051.3@RTC6051.3.19911173
  | .additionalSale => 
    ["In addition to the taxes imposed by Sections 6051, 6051.2, 6051.5, and any other provision of this part, for the privilege of selling tangible personal property at retail, a tax is hereby imposed upon all retailers at the rate of 1/4 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on and after July 15, 1991, and during any period in which this section is operative pursuant to Section 6051.4."]
  -- CA:6051.4@RTC6051.4.19911174
  | .quarterSale => 
    ["(a) Section 6051.3 shall be operative with respect to the sale of all tangible personal property sold at retail in this state on or after July 15, 1991, but shall cease to be operative during any period described in subdivision (c) or (d).",
     "(b) On or before November 1, 1993, and on or before every November 1 thereafter, the Director of Finance shall determine and certify to the Governor, the Legislature, and the board both of the following:",
     "(1) Whether the amount in the Special Fund for Economic Uncertainties, as established pursuant to Section 16418 of the Government Code, as of June 30 of the prior fiscal year exceeded 4 percent of General Fund revenues for that prior fiscal year.",
     "(2) Whether the estimated amount in the Special Fund for Economic Uncertainties as of June 30 of the current fiscal year (without inclusion of any revenue derived pursuant to Section 6051.3 on and after January 1 of the current fiscal year) exceeds 4 percent of General Fund revenues for the current fiscal year.",
     "(c) Section 6051.3 shall cease to be operative on and after January 1, 1994, if on or before November 1, 1993, the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
     "(d) Section 6051.3 shall cease to be operative on and after January 1 following any November 1 in which Section 6051.3 is operative and the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
     "(e) Section 6051.3 shall become operative on and after January 1 following any November 1 in which Section 6051.3 is inoperative and the Director of Finance certifies pursuant to paragraph (2) of subdivision (b) that the estimated amount does not exceed 4 percent of the General Fund revenues as of June 30 of the current fiscal year."]
  -- CA:6051.45@RTC6051.45.20011561
  | .overrideSale => 
    ["Notwithstanding 6051.4 or any other provision of law, the state sales tax rate in Section 6051.3 shall not be operative in any calendar year beginning on or after January 1, 2002, if the Director of Finance determines both of the following:",
     "(a) The General Fund reserve is 3 percent of revenues excluding the revenues derived from the 1/4 cent sales and use tax rate.",
     "(b) Actual General Fund revenues for the period May 1 through September 30 equal or exceed the May Revision forecast, prior to the November 1 determination.",
     "The Director of Finance shall make the determination on or before November 1 of each year.",
     "The 1/4 cent reduction shall be operative for each calendar year commencing on the next January 1 after the determination is made."]
  -- CA:6051.5@RTC6051.5.200324.12
  | .fiscalSale => 
    ["(a) In addition to the taxes imposed by Section 6051 and any other provision of this part, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of one-quarter of 1 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state.",
     "(b) All revenues, net of refunds, received pursuant to this section shall be deposited in the State Treasury to the credit of the Fiscal Recovery Fund, as established pursuant to Section 99008 of the Government Code.",
     "(c) Revenues received pursuant to this section accruing to the Fiscal Recovery Fund shall not be considered to be “State General Fund proceeds of taxes appropriated pursuant to Article XIIIB” within the meaning of either Section 8 of Article XVI of the California Constitution or Section 41202 of the Education Code.",
     "(d) This section shall become operative on July 1, 2004, and shall cease to be operative on the first day of the first calendar quarter commencing more than 90 days following a notification to the board by the Director of Finance pursuant to subdivision (b) of Section 99006 of the Government Code."]
  -- CA:6051.6@RTC6051.6.2003134
  | .airSale => 
    ["There are exempted from the taxes imposed by Section 6051.5 the gross receipts derived from the sale of tangible personal property, other than fuel or petroleum products, to operators of aircraft to be used or consumed principally outside the county in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government."]
  -- CA:6052@RTC6052.20262312
  | .softwareSale => 
    ["(a) Notwithstanding Section 6010.5, and except as provided in subdivision (c), a retailer is relieved from liability to pay sales tax on the sale or purchase of a digital product that is transferred electronically or accessed remotely if the following applies, unless the purchaser is an insurer, as defined in Section 28 of Article XIII of the California Constitution:",
     "(1) (A) The gross receipts from the sale of digital products by a retailer to a purchaser that are transferred electronically or accessed remotely exceed five million dollars ($5,000,000) in the aggregate in the current calendar year, or, beginning January 1, 2028, in the current or the preceding calendar year.",
     "(B) The purchaser shall become liable for the use tax pursuant to subdivision (b) on the transaction that caused the retailer to exceed the threshold specified in subparagraph (A) and any adjustments made pursuant to paragraph (2).",
     "(2) (A) On or before October 1, 2031, and every five years thereafter, the department shall multiply the amount specified in subparagraph (A) of paragraph (1) by the percentage increase in the California Consumer Price Index for All Urban Consumers between October 1, 2026, and the date of the calculation required by this subparagraph, and the result shall be rounded to the nearest one million dollars ($1,000,000) and shall be the applicable amount for the succeeding calendar year.",
     "(B) The applicable amount computed pursuant to subparagraph (A) shall be operative beginning January 1 of the succeeding calendar year, and four years thereafter, as an adjustment of the amount specified in subparagraph (A) of paragraph (1).",
     "(b) If a retailer is relieved from liability to pay sales tax pursuant to subdivision (a), the purchaser is liable for the use tax and shall self-assess and pay directly to the department taxes due under this part, Part 1.5 (commencing with Section 7200), and, if otherwise applicable, Part 1.6 (commencing with Section 7251) and Part 1.7 (commencing with Section 7280) on the transaction that caused the retailer to exceed the threshold specified in subparagraph (A) of paragraph (1) of subdivision (a) and any adjustments made pursuant to paragraph (2) of subdivision (a).",
     "(c) (1) If the department determines that it is necessary for the efficient administration of this part, the department may waive the requirement for the purchaser to self-assess and pay taxes due directly to the department under subdivision (b), and the retailer shall be liable to pay the sales tax if the purchaser submits to the department a request for waiver in a form and manner prescribed by the department that includes all the places of business where the applicant expects to be a place of first use for purchases of digital products subject to subdivision (a).",
     "(2) A purchaser that submits a request for waiver to the department under paragraph (1) shall also submit to the retailer all places of business where the purchaser expects to be a place of first use, which shall be considered the place of sale for purposes of the sales tax.",
     "(d) A purchaser that is required to pay use taxes to the department under subdivision (b) shall obtain a use tax direct payment permit pursuant to the procedures provided in Section 7051.3.",
     "(e) This section shall become operative on January 1, 2027."]
  -- CA:6054@RTC6054.20262313
  | .effort => 
    ["(a) A retailer is relieved from liability to pay sales tax or collect use tax on the sale or purchase of a digital product transferred electronically or accessed remotely if the place of the sale or purchase of the digital product was deemed to be outside of this state pursuant to Section 6010.5, and the retailer demonstrates to the satisfaction of the department that the retailer made a reasonable effort to obtain accurate and complete address information from the purchaser.",
     "(b) This section shall become operative on January 1, 2027."]
  -- CA:6055@RTC6055.2024349
  | .badSale => 
    ["(a) (1) A retailer is relieved from liability for sales tax that became due and payable, insofar as the measure of the tax is represented by accounts that have been found to be worthless and charged off for income tax purposes by the retailer or, if the retailer is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A retailer that has previously paid the tax may, under rules and regulations prescribed by the department, take as a deduction the amount found worthless and charged off by the retailer. If these accounts are thereafter in whole or in part collected by the retailer, the amount collected shall be included in the first return filed after the collection and the tax shall be paid with the return.",
     "(2) (A) Before January 1, 2025, for purposes of this subdivision, the term “retailer” shall include any entity affiliated with the retailer under Section 1504 of Title 26 of the United States Code.",
     "(B) An entity that is a retailer under this paragraph shall not be entitled to a deduction under paragraph (1) on or after January 1, 2025.",
     "(b) (1) In the case of accounts held by a lender, a retailer or lender that makes a proper election under paragraph (4) shall be entitled to a deduction or refund of the tax that the retailer has previously reported and paid if all of the following conditions are met:",
     "(A) A deduction was not previously claimed or allowed on any portion of the accounts.",
     "(B) The accounts have been found worthless and written off by the lender in accordance with the requirements of subdivision (a) before January 1, 2025.",
     "(C) The contract between the retailer and the lender contains an irrevocable relinquishment of all rights to the account from the retailer to the lender.",
     "(D) The retailer remitted the tax on or after January 1, 2000.",
     "(E) The party electing to claim the deduction or refund under paragraph (4) files a claim in a manner prescribed by the department.",
     "(2) If the retailer or the lender thereafter collects in whole or in part any accounts, one of the following shall apply:",
     "(A) If the retailer is entitled to the deduction or refund under the election specified in paragraph (4), the retailer shall include the amount collected in its first return filed after the collection and pay tax on that amount with the return.",
     "(B) If the lender is entitled to the deduction or refund under the election specified in paragraph (4), the lender shall pay the tax to the department in accordance with Section 6451.",
     "(3) For purposes of this subdivision, the term “lender” means any of the following:",
     "(A) Any person that holds a retail account which that person purchased directly from a retailer who reported the tax.",
     "(B) Any person that holds a retail account pursuant to that person’s contract directly with the retailer that reported the tax.",
     "(C) Any person that is either an affiliated entity, under Section 1504 of Title 26 of the United States Code, of a person described in subparagraph (A) or (B), or an assignee of a person described in subparagraph (A) or (B).",
     "(4) For purposes of this section, a “proper election” shall be established when the retailer that reported the tax and the lender prepare and retain an election form, signed by both parties, designating which party is entitled to claim the deduction or refund. This election may not be amended or revoked unless a new election, signed by both parties, is prepared and retained by the retailer and the lender.",
     "(c) This section shall remain operative until January 1, 2028, and as of that date is repealed."]
  -- CA:6055@RTC6055.20243410
  | .badLaterSale => 
    ["(a) A retailer is relieved from liability for sales tax that became due and payable, insofar as the measure of the tax is represented by accounts that have been found to be worthless and charged off for income tax purposes by the retailer or, if the retailer is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A retailer that has previously paid the tax may, under rules and regulations prescribed by the department, take as a deduction the amount found worthless and charged off by the retailer. If these accounts are thereafter in whole or in part collected by the retailer, the amount collected shall be included in the first return filed after the collection and the tax shall be paid with the return.",
     "(b) This section shall become operative on January 1, 2028."]
  -- CA:6094.1@RTC6094.1.19667
  | .costInstead => 
    ["If a purchaser acquires property in a transaction described in subdivision (a) of Section 6006.5 and leases such property, the purchaser may elect at the time the property is first leased by him, after the effective date of this section, to pay use tax measured by the purchase price of the property. Purchaser shall include a transferee who acquires property in a transaction which qualifies under the provisions of subdivision (b) of Section 6006.5 and, for purposes hereof, the purchase price of the transferee shall be the same as that paid by the original purchaser."]
  -- CA:6201@RTC6201.19911175
  | .baseUse => 
    ["An excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on or after July 1, 1935, for storage, use, or other consumption in this state at the rate of 3 percent of the sales price of the property, and at the rate of 21/2 percent on and after July 1, 1943, and to and including June 30, 1949, and at the rate of 3 percent on and after July 1, 1949, and to and including July 31, 1967, and at the rate of 4 percent on and after August 1, 1967, and to and including June 30, 1972, and at the rate of 33/4 percent on and after July 1, 1972, and to and including June 30, 1973, and at the rate of 43/4 percent on and after July 1, 1973, and to and including September 30, 1973, and at the rate of 33/4 percent on and after October 1, 1973, and to and including March 31, 1974, and at the rate of 43/4 percent thereafter."]
  -- CA:6201.1@RTC6201.1.1989143
  | .temporaryUse => 
    ["(a) Notwithstanding Section 6201, an excise tax is hereby imposed on the storage, use, or other consumption in the state of tangible personal property purchased from any retailer on or after the operative date of this subdivision, for storage, use, or other consumption in this state at the rate of 5 percent of the sales price of the property on and after the operative date of this subdivision.",
     "(b) Subdivision (a) shall become operative on December 1, 1989, and shall cease to be operative on January 1, 1991.",
     "(c) The rate prescribed by Section 6201 shall be applicable on and after the first day following the date subdivision (a) ceases to be operative pursuant to subdivision (b)."]
  -- CA:6201.15@RTC6201.15.2017257
  | .earmarkUse => 
    ["(a) Notwithstanding Section 7101 or any other law, the amount of revenues, net of refunds, collected pursuant to Section 6201 and attributable to a rate of 1.0625 percent shall, subject to subdivision (b), be deposited in the State Treasury to the credit of the Local Revenue Fund 2011, as established pursuant to Section 30025 of the Government Code, and shall be used exclusively for the public safety purposes for which that fund is created.",
     "(b) The amount of revenues derived from any tax or tax increase enacted after July 1, 2011, that is deposited in the Local Revenue Fund 2011 shall be applied to reduce the amount otherwise required to be deposited in that fund pursuant to subdivision (a).",
     "(c) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund 2011 than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund 2011 for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6201.2@RTC6201.2.2017258
  | .localUse => 
    ["(a) In addition to the taxes imposed by Section 6201 and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on or after July 15, 1991, for storage, use, or other consumption in this state at the rate of 1/2 percent of the sales price of the property.",
     "(b) All revenues received pursuant to this section shall be deposited in the State Treasury to the credit of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code.",
     "(c) This section shall cease to be operative on the first day of the first month of the calendar quarter following notification to the board by the Department of Finance of a final judicial determination by the California Supreme Court or any California court of appeal that the revenues collected pursuant to this section and Section 6051.2 and deposited in the Local Revenue Fund are either of the following:",
     "(1) “General Fund proceeds of taxes appropriated pursuant to Article XIIIB of the California Constitution,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
     "(2) “Allocated local proceeds of taxes,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
     "(d) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6201.3@RTC6201.3.1993589140
  | .additionalUse => 
    ["In addition to the taxes imposed by Sections 6201, 6201.2, 6201.5, and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on and after July 15, 1991, and purchased during any period in which this section is operative pursuant to Section 6201.4 at the rate of 1/4 percent of the sales price of the property."]
  -- CA:6201.4@RTC6201.4.19911177
  | .quarterUse => 
    ["(a) Section 6201.3 shall be operative with respect to the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on and after July 15, 1991, but shall cease to be operative during any period described in subdivision (c) or (d).",
     "(b) On or before November 1, 1993, and on or before every November 1 thereafter, the Director of Finance shall determine and certify to the Governor, the Legislature, and the board both of the following:",
     "(1) Whether the amount in the Special Fund for Economic Uncertainties, as established pursuant to Section 16418 of the Government Code, as of June 30 of the prior fiscal year exceeded 4 percent of General Fund revenues for that prior fiscal year.",
     "(2) Whether the estimated amount in the Special Fund for Economic Uncertainties as of June 30 of the current fiscal year (without inclusion of any revenue derived pursuant to Section 6201.3 on and after January 1 of the current fiscal year) exceeds 4 percent of General Fund revenues for the current fiscal year.",
     "(c) Section 6201.3 shall cease to be operative on and after January 1, 1994, if on or before November 1, 1993, the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
     "(d) Section 6201.3 shall cease to be operative on and after January 1 following any November 1 in which Section 6201.3 is operative and the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
     "(e) Section 6201.3 shall become operative on and after January 1 following any November 1 in which Section 6201.3 is inoperative and the Director of Finance certifies pursuant to paragraph (2) of subdivision (b) that the estimated amount does not exceed 4 percent of the General Fund revenues as of June 30 of the current fiscal year."]
  -- CA:6201.45@RTC6201.45.20011562
  | .overrideUse => 
    ["Notwithstanding 6201.4 or any other provision of law, the state use tax rate in Section 6201.3 shall not be operative in any calendar year beginning on or after January 1, 2002, if the Director of Finance determines both of the following:",
     "(a) The General Fund reserve is 3 percent of revenues excluding the revenues derived from the 1/4 cent sales and use tax rate.",
     "(b) Actual General Fund revenues for the period May 1 through September 30 equal or exceed the May Revision forecast, prior to the November 1 determination.",
     "The Director of Finance shall make the determination on or before November 1 of each year.",
     "The 1/4 cent reduction shall be operative for each calendar year commencing on the next January 1 after the determination is made."]
  -- CA:6201.5@RTC6201.5.200324.14
  | .fiscalUse => 
    ["(a) In addition to the taxes imposed by Section 6201 and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer at the rate of one-quarter of 1 percent of the sales price of the property.",
     "(b) All revenues, net of refunds, received pursuant to this section shall be deposited in the State Treasury to the credit of the Fiscal Recovery Fund, as established pursuant to Section 99008 of the Government Code.",
     "(c) Revenues received pursuant to this section accruing to the Fiscal Recovery Fund shall not be considered to be “State General Fund proceeds of taxes appropriated pursuant to Article XIIIB” within the meaning of either Section 8 of Article XVI of the California Constitution or Section 41202 of the Education Code.",
     "(d) This section shall become operative on July 1, 2004, and shall cease to be operative on the first day of the first calendar quarter commencing more than 90 days following a notification to the board by the Director of Finance pursuant to subdivision (b) of Section 99006 of the Government Code."]
  -- CA:6201.55@RTC6201.55.20262314
  | .softwareUse => 
    ["(a) Notwithstanding Section 6010.5 and except as provided in subdivision (c), a retailer is relieved of the obligation to collect use tax on the sale or purchase of a digital product that is transferred electronically or accessed remotely if the following applies:",
     "(1) (A) The sales price of digital products purchased by a purchaser from a retailer that are transferred electronically or accessed remotely exceeds five million dollars ($5,000,000) in the aggregate in the current calendar year, or beginning January 1, 2028, in the current or the preceding calendar year.",
     "(B) The purchaser shall be responsible for reporting and paying the use tax to the department pursuant to subdivision (b) on the transaction that caused the purchaser to exceed the threshold specified in subparagraph (A) and any adjustments made pursuant to paragraph (2).",
     "(2) (A) On or before October 1, 2031, and every five years thereafter, the department shall multiply the amount specified in subparagraph (A) of paragraph (1) by the percentage increase in the California Consumer Price Index for All Urban Consumers between October 1, 2026, and the date of the calculation required by this subparagraph, and the result shall be rounded to the nearest one million dollars ($1,000,000) and shall be the applicable amount for the succeeding calendar year.",
     "(B) The applicable amount computed pursuant to subparagraph (A) shall be operative beginning January 1 of the succeeding calendar year, and four years thereafter, as an adjustment of the amount specified in subparagraph (A) of paragraph (1).",
     "(b) If a retailer is relieved from the obligation to collect use tax pursuant to subdivision (a), the purchaser shall self-assess and pay directly to the department taxes due under this part, Part 1.5 (commencing with Section 7200), and, if otherwise applicable, Part 1.6 (commencing with Section 7251) and Part 1.7 (commencing with Section 7280) on the transaction that caused the purchaser to exceed the threshold specified in subparagraph (A) of paragraph (1) of subdivision (a) and any adjustments made pursuant to paragraph (2) of subdivision (a).",
     "(c) (1) If the department determines that it is necessary for the efficient administration of this part, the department may waive the requirement for the purchaser to self-assess and pay taxes due directly to the department under subdivision (b), and the retailer shall have an obligation to collect the use tax if the purchaser submits to the department a request for waiver in a form and manner prescribed by the department that includes all the places of business where the applicant expects to be a place of first use for purchases of digital products subject to subdivision (a).",
     "(2) A purchaser that submits a request for waiver to the department under paragraph (1) shall also submit to the retailer all places of business where the purchaser expects to be a place of first use, which shall be considered the place of use for purposes of the use tax.",
     "(d) A purchaser that is required to pay taxes to the department under subdivision (b) shall obtain a use tax direct payment permit pursuant to the procedures provided in Section 7051.3.",
     "(e) This section shall become operative on January 1, 2027."]
  -- CA:6201.6@RTC6201.6.2003136
  | .airUse => 
    ["There are exempted from the taxes imposed by Section 6201.5 the storage, use, or other consumption in this state of tangible personal property, other than fuel or petroleum products, by operators of aircraft to be used or consumed principally outside the county in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government."]
  -- CA:6201.7@RTC6201.7.2009183
  | .addedUse => 
    ["(a) In addition to the taxes imposed by Section 6201 and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer for storage, use, or other consumption in this state, at the rate of 1 percent of the sales price of the property, on and after April 1, 2009.",
     "(b) This section shall cease to be operative on July 1, 2011, unless the Director of Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this section shall cease to be operative on July 1, 2012."]
  -- CA:6202@RTC6202.19955556.5
  | .unpaid => 
    ["(a) Every person storing, using, or otherwise consuming in this state tangible personal property purchased from a retailer is liable for the tax. His or her liability is not extinguished until the tax has been paid to this state except that a receipt from a retailer engaged in business in this state or from a retailer who is authorized by the board, under the rules and regulations as it may prescribe, to collect the tax and who is, for the purposes of this part relating to the use tax, regarded as a retailer engaged in business in this state, given to the purchaser pursuant to Section 6203, is sufficient to relieve the purchaser from further liability for the tax to which the receipt refers.",
     "(b) Notwithstanding any other provision, when a person purchases a vessel or aircraft from another person through a broker, the purchaser’s liability for use tax is relieved if the purchaser has paid an amount as sales or use tax to the broker, and the purchaser obtains and retains a receipt from the broker showing the payment of that tax to the broker.",
     "(c) Notwithstanding any other provision, when a person purchases a vessel or aircraft from another person through a broker, if the broker collects from the purchaser an amount as sales or use tax, the broker shall be liable for that amount under Section 6204 as if the broker were a retailer engaged in business in this state required to collect that amount as use tax from the purchaser, and that amount constitutes a debt owed by the broker to this state."]
  -- CA:6202.5@RTC6202.5.199612499
  | .zooRetail => 
    ["Any retailer, other than a nonprofit zoological society as defined in subdivision (c) of Section 6010.50, that stores, uses, or otherwise consumes in this state endangered or threatened animal or plant species, as defined in subdivision (b) of Section 6010.50, acquired through a trade or exchange with a nonprofit zoological society, shall be liable for the use tax."]
  -- CA:6202.7@RTC6202.7.19963661
  | .university => 
    ["Any retailer who loans any motor vehicle to any employee of the University of California or the California State University shall be liable for the use tax on the loan of that vehicle equal to the amount of tax that would have applied if the vehicle had been leased at fair rental value for a time period equal to the period the vehicle is loaned to the university or state university employee, provided that all of the following conditions are met:",
     "(a) The vehicle is for the employee’s exclusive use.",
     "(b) The loan of the vehicle has been approved by the chancellor of the university or the president of the state university.",
     "(c) It is demonstrated that the loan of the vehicle is not dependent upon the retailer receiving any automotive-related business from the university or the state university."]
  -- CA:6203@RTC6203.2019345
  | .collecting => 
    ["(a) Except as provided by Sections 6292 and 6293, every retailer engaged in business in this state and making sales of tangible personal property for storage, use, or other consumption in this state, not exempted under Chapter 3.5 (commencing with Section 6271) or Chapter 4 (commencing with Section 6351), shall, at the time of making the sales or, if the storage, use, or other consumption of the tangible personal property is not then taxable hereunder, at the time the storage, use, or other consumption becomes taxable, collect the tax from the purchaser and give to the purchaser a receipt therefor in the manner and form prescribed by the department.",
     "(b) As respects leases constituting sales of tangible personal property, the tax shall be collected from the lessee at the time amounts are paid by the lessee under the lease.",
     "(c) “Retailer engaged in business in this state” as used in this section and Section 6202 means any retailer that has substantial nexus with this state for purposes of the commerce clause of the United States Constitution and any retailer upon whom federal law permits this state to impose a use tax collection duty. “Retailer engaged in business in this state” specifically includes, but is not limited to, any of the following:",
     "(1) Any retailer maintaining, occupying, or using, permanently or temporarily, directly or indirectly, or through a subsidiary, or agent, by whatever name called, an office, place of distribution, sales or sample room or place, warehouse or storage place, or other place of business.",
     "(2) Any retailer having any representative, agent, salesperson, canvasser, independent contractor, or solicitor operating in this state under the authority of the retailer or its subsidiary for the purpose of selling, delivering, installing, assembling, or the taking of orders for any tangible personal property.",
     "(3) As respects a lease, any retailer deriving rentals from a lease of tangible personal property situated in this state.",
     "(4) (A) Any retailer that, in the preceding calendar year or the current calendar year, has total combined sales of tangible personal property for delivery in this state by the retailer and all persons related to the retailer that exceed five hundred thousand dollars ($500,000).",
     "(B) For purposes of this section, a person is related to another person if both persons are related to each other pursuant to Section 267(b) of the Internal Revenue Code and the regulations thereunder.",
     "(d) Except as provided in this subdivision, a retailer is not a “retailer engaged in business in this state” under paragraph (2) of subdivision (c) if that retailer’s sole physical presence in this state is to engage in convention and trade show activities as described in Section 513(d)(3)(A) of the Internal Revenue Code, and if the retailer, including any of the retailer’s representatives, agents, salespersons, canvassers, independent contractors, or solicitors, does not engage in those convention and trade show activities for more than 15 days, in whole or in part, in this state during any 12-month period and did not derive more than one hundred thousand dollars ($100,000) of net income from those activities in this state during the prior calendar year. Notwithstanding the preceding sentence, a retailer engaging in convention and trade show activities, as described in Section 513(d)(3)(A) of the Internal Revenue Code, is a “retailer engaged in business in this state,” and is liable for collection of the applicable use tax, with respect to any sale of tangible personal property occurring at the convention and trade show activities and with respect to any sale of tangible personal property made pursuant to an order taken at or during those convention and trade show activities.",
     "(e) Any limitations created by this section upon the definition of “retailer engaged in business in this state” shall only apply for purposes of tax liability under this code. Nothing in this section is intended to affect or limit, in any way, civil liability or jurisdiction under Section 410.10 of the Code of Civil Procedure.",
     "(f) (1) The amendments made to this section by Chapter 5 of the Statutes of 2019 shall become operative on April 1, 2019.",
     "(2) If the amendments made to this section by Chapter 5 of the Statutes of 2019 are held in a final decision of a court of competent jurisdiction to violate the substantial nexus standard of the commerce clause of the United States Constitution, this section shall become inoperative and shall be repealed on the date of that final decision."]
  -- CA:6203@RTC6203.20113132
  | .mail => 
    ["(a) Except as provided by Sections 6292 and 6293, every retailer engaged in business in this state and making sales of tangible personal property for storage, use, or other consumption in this state, not exempted under Chapter 3.5 (commencing with Section 6271) or Chapter 4 (commencing with Section 6351), shall, at the time of making the sales or, if the storage, use, or other consumption of the tangible personal property is not then taxable hereunder, at the time the storage, use, or other consumption becomes taxable, collect the tax from the purchaser and give to the purchaser a receipt therefor in the manner and form prescribed by the board.",
     "(b) As respects leases constituting sales of tangible personal property, the tax shall be collected from the lessee at the time amounts are paid by the lessee under the lease.",
     "(c) “Retailer engaged in business in this state” as used in this section and Section 6202 means and includes any of the following:",
     "(1) Any retailer maintaining, occupying, or using, permanently or temporarily, directly or indirectly, or through a subsidiary, or agent, by whatever name called, an office, place of distribution, sales or sample room or place, warehouse or storage place, or other place of business.",
     "(2) Any retailer having any representative, agent, salesperson, canvasser, independent contractor, or solicitor operating in this state under the authority of the retailer or its subsidiary for the purpose of selling, delivering, installing, assembling, or the taking of orders for any tangible personal property.",
     "(3) As respects a lease, any retailer deriving rentals from a lease of tangible personal property situated in this state.",
     "(4) (A) Any retailer soliciting orders for tangible personal property by mail if the solicitations are substantial and recurring and if the retailer benefits from any banking, financing, debt collection, telecommunication, or marketing activities occurring in this state or benefits from the location in this state of authorized installation, servicing, or repair facilities.",
     "(B) This paragraph shall become operative upon the enactment of any congressional act that authorizes states to compel the collection of state sales and use taxes by out-of-state retailers.",
     "(5) Notwithstanding Section 7262, a retailer specified in paragraph (4), and not specified in paragraph (1), (2), or (3), is a “retailer engaged in business in this state” for the purposes of this part and Part 1.5 (commencing with Section 7200) only.",
     "(d) (1) For purposes of this section, “engaged in business in this state” does not include the taking of orders from customers in this state through a computer telecommunications network located in this state which is not directly or indirectly owned by the retailer when the orders result from the electronic display of products on that same network. The exclusion provided by this subdivision shall apply only to a computer telecommunications network that consists substantially of online communications services other than the displaying and taking of orders for products.",
     "(2) This subdivision shall become inoperative upon the operative date of provisions of a congressional act that authorize states to compel the collection of state sales and use taxes by out-of-state retailers.",
     "(e) Except as provided in this subdivision, a retailer is not a “retailer engaged in business in this state” under paragraph (2) of subdivision (c) if that retailer’s sole physical presence in this state is to engage in convention and trade show activities as described in Section 513(d)(3)(A) of the Internal Revenue Code, and if the retailer, including any of its representatives, agents, salespersons, canvassers, independent contractors, or solicitors, does not engage in those convention and trade show activities for more than 15 days, in whole or in part, in this state during any 12-month period and did not derive more than one hundred thousand dollars ($100,000) of net income from those activities in this state during the prior calendar year. Notwithstanding the preceding sentence, a retailer engaging in convention and trade show activities, as described in Section 513(d)(3)(A) of the Internal Revenue Code, is a “retailer engaged in business in this state,” and is liable for collection of the applicable use tax, with respect to any sale of tangible personal property occurring at the convention and trade show activities and with respect to any sale of tangible personal property made pursuant to an order taken at or during those convention and trade show activities.",
     "(f) Any limitations created by this section upon the definition of “retailer engaged in business in this state” shall apply only for purposes of tax liability under this code. Nothing in this section is intended to affect or limit, in any way, civil liability or jurisdiction under Section 410.10 of the Code of Civil Procedure."]
  -- CA:6203@RTC6203.201954
  | .judicial => 
    ["(a) Except as provided by Sections 6292 and 6293, every retailer engaged in business in this state and making sales of tangible personal property for storage, use, or other consumption in this state, not exempted under Chapter 3.5 (commencing with Section 6271) or Chapter 4 (commencing with Section 6351), shall, at the time of making the sales or, if the storage, use, or other consumption of the tangible personal property is not then taxable hereunder, at the time the storage, use, or other consumption becomes taxable, collect the tax from the purchaser and give to the purchaser a receipt therefor in the manner and form prescribed by the department.",
     "(b) As respects leases constituting sales of tangible personal property, the tax shall be collected from the lessee at the time amounts are paid by the lessee under the lease.",
     "(c) “Retailer engaged in business in this state” as used in this section and Section 6202 means any retailer that has substantial nexus with this state for purposes of the commerce clause of the United States Constitution and any retailer upon whom federal law permits this state to impose a use tax collection duty. “Retailer engaged in business in this state” specifically includes, but is not limited to, any of the following:",
     "(1) Any retailer maintaining, occupying, or using, permanently or temporarily, directly or indirectly, or through a subsidiary, or agent, by whatever name called, an office, place of distribution, sales or sample room or place, warehouse or storage place, or other place of business.",
     "(2) Any retailer having any representative, agent, salesperson, canvasser, independent contractor, or solicitor operating in this state under the authority of the retailer or its subsidiary for the purpose of selling, delivering, installing, assembling, or the taking of orders for any tangible personal property.",
     "(3) As respects a lease, any retailer deriving rentals from a lease of tangible personal property situated in this state.",
     "(4) Any retailer that is a member of a commonly controlled group, as defined in Section 25105, and is a member of a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations, that includes another member of the retailer’s commonly controlled group that, pursuant to an agreement with or in cooperation with the retailer, performs services in this state in connection with tangible personal property to be sold by the retailer, including, but not limited to, design and development of tangible personal property sold by the retailer, or the solicitation of sales of tangible personal property on behalf of the retailer.",
     "(5) (A) Any retailer entering into an agreement or agreements under which a person or persons in this state, for a commission or other consideration, directly or indirectly refer potential purchasers of tangible personal property to the retailer, whether by an internet-based link or an internet website, or otherwise, provided that both of the following conditions are met:",
     "(i) The total cumulative sales price from all of the retailer’s sales, within the preceding 12 months, of tangible personal property to purchasers in this state that are referred pursuant to all of those agreements with a person or persons in this state, is in excess of ten thousand dollars ($10,000).",
     "(ii) The retailer, within the preceding 12 months, has total cumulative sales of tangible personal property to purchasers in this state in excess of one million dollars ($1,000,000).",
     "(B) An agreement under which a retailer purchases advertisements from a person or persons in this state, to be delivered on television, radio, in print, on the internet, or by any other medium, is not an agreement described in subparagraph (A), unless the advertisement revenue paid to the person or persons in this state consists of commissions or other consideration that is based upon sales of tangible personal property.",
     "(C) Notwithstanding subparagraph (B), an agreement under which a retailer engages a person in this state to place an advertisement on an internet website operated by that person, or operated by another person in this state, is not an agreement described in subparagraph (A), unless the person entering the agreement with the retailer also directly or indirectly solicits potential customers in this state through use of flyers, newsletters, telephone calls, electronic mail, blogs, microblogs, social networking sites, or other means of direct or indirect solicitation specifically targeted at potential customers in this state.",
     "(D) For purposes of this paragraph, “retailer” includes an entity affiliated with a retailer within the meaning of Section 1504 of the Internal Revenue Code.",
     "(E) This paragraph shall not apply if the retailer can demonstrate that the person in this state with whom the retailer has an agreement did not engage in referrals in the state on behalf of the retailer that would satisfy the requirements of the commerce clause of the United States Constitution.",
     "(d) Except as provided in this subdivision, a retailer is not a “retailer engaged in business in this state” under paragraph (2) of subdivision (c) if that retailer’s sole physical presence in this state is to engage in convention and trade show activities as described in Section 513(d)(3)(A) of the Internal Revenue Code, and if the retailer, including any of the retailer’s representatives, agents, salespersons, canvassers, independent contractors, or solicitors, does not engage in those convention and trade show activities for more than 15 days, in whole or in part, in this state during any 12-month period and did not derive more than one hundred thousand dollars ($100,000) of net income from those activities in this state during the prior calendar year. Notwithstanding the preceding sentence, a retailer engaging in convention and trade show activities, as described in Section 513(d)(3)(A) of the Internal Revenue Code, is a “retailer engaged in business in this state,” and is liable for collection of the applicable use tax, with respect to any sale of tangible personal property occurring at the convention and trade show activities and with respect to any sale of tangible personal property made pursuant to an order taken at or during those convention and trade show activities.",
     "(e) Any limitations created by this section upon the definition of “retailer engaged in business in this state” shall only apply for purposes of tax liability under this code. Nothing in this section is intended to affect or limit, in any way, civil liability or jurisdiction under Section 410.10 of the Code of Civil Procedure.",
     "(f) If the amendments to Section 6203, as added by Section 3 of Chapter 313 of the Statutes of 2011, made by the act adding this section are held in a final decision of a court of competent jurisdiction to violate the substantial nexus standard of the commerce clause of the United States Constitution, this section shall become operative on the date of that final decision."]
  -- CA:6203.1@RTC6203.1.2019346
  | .errors => 
    ["(a) The department, in its discretion, may relieve a retailer engaged in business in this state that meets the requirements of subdivision (b) of the following:",
     "(1) The penalties provided by Sections 6484, 6511, and 6591.",
     "(2) All or any part of the interest imposed on the person by this part.",
     "(b) This section shall apply to any retailer engaged in business in this state that meets all of the following conditions:",
     "(1) The retailer registered under Article 2 (commencing with Section 6225) on or after April 1, 2019, as a retailer engaged in business pursuant to paragraph (4) of subdivision (c) of Section 6203.",
     "(2) The total combined sales from the retailer and all persons related to the retailer, within the preceding 12 months, of tangible personal property in this state or for delivery in this state does not exceed one million dollars ($1,000,000).",
     "(3) The retailer was not previously registered, or required to be registered, with the department under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201).",
     "(4) The retailer’s failure to collect and remit use tax was due to a good faith error and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect.",
     "(5) The retailer is not a marketplace facilitator as defined in Section 6041.",
     "(6) Any other factors as deemed necessary by the department.",
     "(c) For purposes of this section, a person is related to another person if both persons are related to each other pursuant to Section 267(b) of the Internal Revenue Code and the regulations thereunder.",
     "(d) The department may grant relief only for interest or penalties imposed on use tax liabilities due and payable for tax reporting periods beginning April 1, 2019, and ending December 31, 2022."]
  -- CA:6203.5@RTC6203.5.20243411
  | .badUse => 
    ["(a) (1) A retailer is relieved from liability to collect use tax that became due and payable, insofar as the measure of the tax is represented by accounts that have been found to be worthless and charged off for income tax purposes by the retailer or, if the retailer is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A retailer that has previously paid the amount of the tax may, under rules and regulations prescribed by the department, take as a deduction the amount found worthless and charged off by the retailer. If these accounts are thereafter in whole or in part collected by the retailer, the amount collected shall be included in the first return filed after the collection and the amount of the tax shall be paid with the return.",
     "(2) (A) Before January 1, 2025, for purposes of this subdivision, the term “retailer” shall include any entity affiliated with the retailer under Section 1504 of Title 26 of the United States Code.",
     "(B) An entity that is a retailer under this paragraph shall not be entitled to a deduction under paragraph (1) on or after January 1, 2025.",
     "(b) (1) In the case of accounts held by a lender, a retailer or lender that makes a proper election under paragraph (4) shall be entitled to a deduction or refund of the tax that the retailer has previously reported and paid if all of the following conditions are met:",
     "(A) A deduction was not previously claimed or allowed on any portion of the accounts.",
     "(B) The accounts have been found worthless and written off by the lender in accordance with the requirements of subdivision (a) before January 1, 2025.",
     "(C) The contract between the retailer and the lender contains an irrevocable relinquishment of all rights to the account from the retailer to the lender.",
     "(D) The retailer remitted the tax on or after January 1, 2000.",
     "(E) The party electing to claim the deduction or refund under paragraph (4) files a claim in a manner prescribed by the department.",
     "(2) If the retailer or the lender thereafter collects in whole or in part any accounts, one of the following shall apply:",
     "(A) If the retailer is entitled to the deduction or refund under the election specified in paragraph (4), the retailer shall include the amount collected in its first return filed after the collection and pay tax on that amount with the return.",
     "(B) If the lender is entitled to the deduction or refund under the election specified in paragraph (4), the lender shall pay the tax to the department in accordance with Section 6451.",
     "(3) For purposes of this subdivision, the term “lender” means any of the following:",
     "(A) Any person that holds a retail account which that person purchased directly from a retailer who reported the tax.",
     "(B) Any person that holds a retail account pursuant to that person’s contract directly with the retailer that reported the tax.",
     "(C) Any person that is either an affiliated entity, under Section 1504 of Title 26 of the United States Code, of a person described in subparagraph (A) or (B), or an assignee of a person described in subparagraph (A) or (B).",
     "(4) For purposes of this section, a “proper election” shall be established when the retailer that reported the tax and the lender prepare and retain an election form, signed by both parties, designating which party is entitled to claim the deduction or refund. This election may not be amended or revoked unless a new election, signed by both parties, is prepared and retained by the retailer and the lender.",
     "(c) This section shall remain operative until January 1, 2028, and as of that date is repealed."]
  -- CA:6203.5@RTC6203.5.20243412
  | .badLaterUse => 
    ["(a) A retailer is relieved from liability to collect use tax that became due and payable, insofar as the measure of the tax is represented by accounts that have been found to be worthless and charged off for income tax purposes by the retailer or, if the retailer is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A retailer that has previously paid the amount of the tax may, under rules and regulations prescribed by the department, take as a deduction the amount found worthless and charged off by the retailer. If these accounts are thereafter in whole or in part collected by the retailer, the amount collected shall be included in the first return filed after the collection and the amount of the tax shall be paid with the return.",
     "(b) This section shall become operative on January 1, 2028."]
  -- CA:6204@RTC6204.1968501
  | .retailerDebt => 
    ["The tax required to be collected by the retailer and any amount unreturned to the customer which is not tax but was collected from the customer under the representation by the retailer that it was tax constitutes debts owed by the retailer to this state."]
  -- CA:6205@RTC6205.194136
  | .advertising => 
    ["It is unlawful for any retailer to advertise or hold out or state to the public or to any customer, directly or indirectly, that the tax or any part thereof will be assumed or absorbed by the retailer or that it will not be added to the selling price of the property sold or that if added it or any part thereof will be refunded."]
  -- CA:6206@RTC6206.194136
  | .display => 
    ["The tax required to be collected by the retailer from the purchaser shall be displayed separately from the list price, the price advertised in the premises, the marked price, or other price on the sales check or other proof of sales."]
  -- CA:6207@RTC6207.194136
  | .criminal => 
    ["Any person violating Sections 6203, 6205, or 6206 is guilty of a misdemeanor."]
  -- CA:6225@RTC6225.20233551
  | .purchases => 
    ["(a) In order to facilitate the collection of use tax imposed by this part, a qualified purchaser shall register with the department on a form prescribed by the department and shall set forth the name under which the qualified purchaser transacts or intends to transact business, the location of the qualified purchaser’s place or places of business, and other information as the department may require.",
     "(b) Article 1 (commencing with Section 6451) of Chapter 5 shall apply to a qualified purchaser, except that a return showing the total sales price of the tangible personal property purchased by the qualified purchaser, the storage, use, or other consumption of which became subject to the use tax during the preceding calendar year, and which was not paid to a retailer required to collect the tax or which was not paid to a retailer the qualified purchaser reasonably believed was required to collect the tax, shall be filed, together with a remittance of the amount of the tax due, with the department on or before April 15.",
     "(c) A “qualified purchaser” means a person that meets all of the following conditions:",
     "(1) The person is not required to hold a seller’s permit pursuant to this part.",
     "(2) The person is not required to be registered pursuant to Section 6226.",
     "(3) The person is not a holder of a use tax direct payment permit as described in Section 7051.3.",
     "(4) The person makes more than ten thousand dollars ($10,000) in purchases subject to use tax per calendar year and that tax has not otherwise been paid on those purchases to a retailer engaged in business in this state or to a retailer who is authorized by the department, under the rules and regulations as it may prescribe, to collect the tax.",
     "(5) The person is not otherwise registered with the department to report use tax.",
     "(d) This section shall not apply to the purchase of a vehicle, vessel, or aircraft as defined in Article 1 (commencing with Section 6271) of Chapter 3.5.",
     "(e) This section shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:6225@RTC6225.20233552
  | .receipts => 
    ["(a) In order to facilitate the collection of use tax imposed by this part, a qualified purchaser shall register with the board on a form prescribed by the board and shall set forth the name under which the qualified purchaser transacts or intends to transact business, the location of the qualified purchaser’s place or places of business, and other information as the board may require.",
     "(b) Article 1 (commencing with Section 6451) of Chapter 5 shall apply to a qualified purchaser, except that a return showing the total sales price of the tangible personal property purchased by the qualified purchaser, the storage, use, or other consumption of which became subject to the use tax during the preceding calendar year, and which was not paid to a retailer required to collect the tax or which was not paid to a retailer the qualified purchaser reasonably believed was required to collect the tax, shall be filed, together with a remittance of the amount of the tax due, with the board on or before April 15.",
     "(c) A “qualified purchaser” means a person that meets all of the following conditions:",
     "(1) The person is not required to hold a seller’s permit pursuant to this part.",
     "(2) The person is not required to be registered pursuant to Section 6226.",
     "(3) The person is not a holder of a use tax direct payment permit as described in Section 7051.3.",
     "(4) The person receives at least one hundred thousand dollars ($100,000) in gross receipts from business operations per calendar year.",
     "(5) The person is not otherwise registered with the board to report use tax.",
     "(d) This section shall not apply to the purchase of a vehicle, vessel, or aircraft as defined in Article 1 (commencing with Section 6271) of Chapter 3.5.",
     "(e) This section shall become operative on January 1, 2029."]
  -- CA:6226@RTC6226.194136
  | .register => 
    ["Every retailer selling tangible personal property for storage, use, or other consumption in this State shall register with the board and give the name and address of all agents operating in this State, the location of all distribution or sales houses or offices or other places of business in this State, and such other information as the board may require."]
  -- CA:6281@RTC6281.198197527
  | .continuity => 
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, a mobilehome or commercial coach required to be annually registered under the Health and Safety Code, or a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vessel or aircraft, when such property is included in any transfer of all or substantially all the property held or used in the course of business activities of the person selling the property and when after such transfer the real or ultimate ownership of such property is substantially similar to that which existed before such transfer. For the purposes of this section, stockholders, bondholders, partners, or other persons holding an interest in a corporation or other entity are regarded as having the “real or ultimate ownership” of the property of that corporation or other entity."]
  -- CA:6366.5@RTC6366.5.19947713
  | .bothParks => 
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, endangered or threatened animal or plant species, as defined in subdivision (b) of Section 6010.50 if both the seller and the purchaser are nonprofit zoological societies as defined in subdivision (c) of Section 6010.50."]
  -- CA:6367@RTC6367.20008616.4
  | .otherOccasional => 
    ["There are exempted from the taxes imposed by this part the gross receipts from occasional sales of tangible personal property and the storage, use, or other consumption in this state of tangible personal property, the transfer of which to the purchaser is an occasional sale. This exemption does not apply to the gross receipts from the sale of, or to the storage, use, or other consumption in this state of, a mobilehome or commercial coach required to be annually registered under the Health and Safety Code, a vessel or aircraft, as defined in Article 1 (commencing with Section 6271) of Chapter 3.5 of this part, or a vehicle required to be registered under the Vehicle Code or a vehicle required to be identified under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code. This section shall not preclude the exemption afforded under Section 6281."]
  -- CA:6385@RTC6385.20234421
  | .freight => 
    ["(a) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property, other than fuel and petroleum products, to a common carrier, shipped by the seller via the purchasing carrier’s facilities under a bill of lading whether the freight is paid in advance, or the shipment is made freight charges collect, to a point outside this state and the property is actually transported to the out-of-state destination for use by the carrier in the conduct of its business as a common carrier.",
     "(b) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property, other than aircraft fuel and petroleum products, purchased by a foreign air carrier and transported by the foreign air carrier’s facilities to a foreign destination for use by the air carrier in the conduct of its business as a common carrier by air of persons or property. To qualify for this exemption, the foreign air carrier shall furnish to the seller a certificate in writing that the property shall be transported and used in the manner required in this subdivision. The certificate shall be substantially in the form prescribed by the department. A seller is not liable for the sales tax if the seller accepts the certificate in good faith. If the seller does not have the certificate at the time the department requests the seller to submit the certificate to the department, the seller shall be given a reasonable time to request the foreign air carrier to provide the seller with the certificate. The foreign air carrier shall maintain records in this state, such as a copy of a bill of lading, an air waybill, or cargo manifest, documenting its transportation of the tangible personal property to a foreign destination.",
     "(c) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of fuel and petroleum products to a water common carrier for immediate shipment outside this state for consumption in the conduct of its business as a common carrier after the first out-of-state destination. To qualify for the exemption the common carrier shall furnish to the seller an exemption certificate in writing stating the quantity of fuel and petroleum products claimed as exempt which is to be consumed after reaching the first out-of-state destination. That certificate shall bear the purchaser’s valid seller’s permit number or valid fuel exemption registration number and shall be substantially in the form prescribed by the department. Acceptance in good faith of that certificate shall relieve the seller from liability for the sales tax.",
     "(d) “First out-of-state destination,” as used in this section, means the first point reached outside this state by a common carrier in the conduct of its business as a common carrier at which cargo or passengers are loaded or discharged, cargo containers are added or removed, fuel is transferred, or docking fees are charged. “First out-of-state destination,” as used in this section, also includes the entry point of the Panama Canal when the carrier is only transiting the canal in the conduct of its business as a common carrier.",
     "(e) “Common carrier,” as used in this section, with respect to water transportation, shall be deemed to include any vessel engaged, for compensation, in transporting persons or property in interstate or foreign commerce.",
     "(f) “Foreign air carrier,” as used in this section, means a foreign air carrier as defined in Section 40102 of Title 49 of the United States Code.",
     "(g) “Immediate shipment,” as used in this section, means that the delivery of the fuel and petroleum products by the seller is directly into a ship for transportation outside this state and not for storage by the purchaser or any third party.",
     "(h) A common carrier claiming exemption under subdivision (c) who is not required to hold a valid seller’s permit shall be required to register with the department and obtain a fuel exemption registration number and shall be required to file returns as the department may prescribe if either the department notifies the carrier that returns must be filed or the carrier is liable for taxes based upon consumption of fuel erroneously claimed as exempt under this section. A common carrier required to hold a fuel exemption registration number shall be subject to all applicable provisions of this part, Part 1.5 (commencing with Section 7200), and Part 1.6 (commencing with Section 7251).",
     "(i) A common carrier claiming an exemption under subdivision (c), upon request, shall make available to the department records, including, but not limited to, a copy of a log abstract or a cargo manifest, documenting its transportation of the fuel or petroleum product to an out-of-state destination and the amount claimed as exempt. If the carrier fails to provide these records upon request, the department may revoke the carrier’s fuel exemption registration number.",
     "(j) The department may require any carrier claiming an exemption under this section and required to obtain a fuel exemption registration number to place with it that security as the department may determine pursuant to Section 6701.",
     "(k) Pursuant to subdivisions (a), (b), and (c), any use of the property by the purchasing carrier, other than that incident to the delivery of the property to the carrier and the transportation of the property by the carrier to the first out-of-state destination and subsequent use in the conduct of its business as a common carrier, or a failure of the carrier to document its transporting the property to the first out-of-state destination, shall subject the carrier to liability for payment of sales tax as if it were a retailer making a retail sale of the property at the time of that use or failure, and the sales price of the property to it shall be deemed to be the gross receipts from the retail sale.",
     "(l) For the purpose of complying with Section 41, the Legislature finds and declares all of the following with respect to the exemption extended by the act adding this subdivision:",
     "(1) The specific goal that the exemption will continue to achieve is to ensure fueling will continue to be a robust economic activity in the state and adhere to tax policy and rationale of first substantial use occurring out of state.",
     "(2) Detailed performance indicators measuring whether the exemption meets the goal described in paragraph (1) are the following:",
     "(A) The average monthly maritime fuel price at all domestic and international Pacific seaports.",
     "(B) The average monthly maritime fuel price at California seaports.",
     "(C) Maritime fuel deliveries at California seaports.",
     "(3) On or before January 1, 2026, the Legislative Analyst’s Office shall analyze the performance indicators described in paragraph (2) and shall report its findings, pursuant to Section 9795 of the Government Code, to the Legislature.",
     "(m) This section shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:6385@RTC6385.20234422
  | .freightLater => 
    ["(a) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property, other than fuel and petroleum products, to a common carrier, shipped by the seller via the purchasing carrier’s facilities under a bill of lading whether the freight is paid in advance, or the shipment is made freight charges collect, to a point outside this state and the property is actually transported to the out-of-state destination for use by the carrier in the conduct of its business as a common carrier.",
     "(b) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property, other than aircraft fuel and petroleum products, purchased by a foreign air carrier and transported by the foreign air carrier’s facilities to a foreign destination for use by the air carrier in the conduct of its business as a common carrier by air of persons or property. To qualify for this exemption, the foreign air carrier shall furnish to the seller a certificate in writing that the property shall be transported and used in the manner required in this subdivision. The certificate shall be substantially in the form prescribed by the department. A seller is not liable for the sales tax if the seller accepts the certificate in good faith. If the seller does not have the certificate at the time the department requests the seller to submit the certificate to the department, the seller shall be given a reasonable time to request the foreign air carrier to provide the seller with the certificate. The foreign air carrier shall maintain records in this state, such as a copy of a bill of lading, an air waybill, or cargo manifest, documenting its transportation of the tangible personal property to a foreign destination.",
     "(c) “Common carrier,” as used in this section, with respect to water transportation, shall be deemed to include any vessel engaged, for compensation, in transporting persons or property in interstate or foreign commerce.",
     "(d) “Foreign air carrier,” as used in this section, means a foreign air carrier as defined in Section 40102 of Title 49 of the United States Code.",
     "(e) Pursuant to subdivisions (a) and (b), any use of the property by the purchasing carrier, other than that incident to the delivery of the property to the carrier and the transportation of the property by the carrier to an out-of-state destination and subsequent use in the conduct of its business as a common carrier, or a failure of the carrier to document its transporting the property to an out-of-state destination, shall subject the carrier to liability for payment of sales tax as if it were a retailer making a retail sale of the property at the time of that use or failure, and the sales price of the property to it shall be deemed to be the gross receipts from the retail sale.",
     "(f) This section shall become operative on January 1, 2029."]
  -- CA:6390@RTC6390.19652
  | .rentSales => 
    ["There are exempted from the computation of the amount of the sales tax the rentals payable under a lease of tangible personal property (a) when such rentals are required to be included in the measure of the use tax or (b) when such property is situated outside this state."]
  -- CA:6401@RTC6401.19781211
  | .saleTaxed => 
    ["The storage, use, or other consumption in this state of property, the gross receipts from the sale of which the purchaser establishes to the satisfaction of the board were included in the measure of the sales tax, is exempted from the use tax; provided, however, that this exemption does not extend to the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease."]
  -- CA:6406@RTC6406.196924
  | .priorCredit => 
    ["A credit shall be allowed against, but shall not exceed, the taxes imposed on any person by Chapter 3 (commencing with Section 6201) of this part, by any ordinance enacted pursuant to Part 1.5 (commencing with Section 7200), by any ordinance enacted pursuant to Part 1.6 (commencing with Section 7251), and by any ordinance enacted pursuant to Article 2 (commencing with Section 37021) of Part 17 of this division by reason of the storage, use, or other consumption of tangible personal property in this state to the extent that the person has paid a retail sales or use tax, or reimbursement therefor, imposed with respect to that property by any other state, political subdivision thereof, or the District of Columbia prior to the storage, use, or other consumption of that property in this state. The credit shall be apportioned to the taxes against which it is allowed in proportion to the amounts of those taxes.",
     "A credit, otherwise permitted by the foregoing provisions of this section, shall not be allowed against taxes which are measured by periodic payments made under a lease, to the extent that the taxes imposed by any other state, political subdivision thereof, or the District of Columbia were also measured by periodic payments made under a lease for a period prior to the storage, use, or other consumption of the property in this state."]
  -- CA:6406@RTC6406.20262318
  | .futureCredit => 
    ["(a) A credit shall be allowed against, but shall not exceed, the taxes imposed on any person by Chapter 3 (commencing with Section 6201) of this part, by any ordinance enacted pursuant to Part 1.5 (commencing with Section 7200), and by any ordinance enacted pursuant to Part 1.6 (commencing with Section 7251) by reason of the storage, use, or other consumption of tangible personal property in this state to the extent that the person has paid a retail sales or use tax, or reimbursement therefor, imposed with respect to that property by any other state, political subdivision thereof, or the District of Columbia prior to the storage, use, or other consumption of that property in this state. The credit shall be apportioned to the taxes against which it is allowed in proportion to the amounts of those taxes.",
     "(b) A credit shall be allowed against, but shall not exceed, the total sales taxes imposed on any retailer by Chapter 2 (commencing with Section 6051) of this part, by any ordinance enacted pursuant to Part 1.5 (commencing with Section 7200), and by any ordinance enacted pursuant to Part 1.6 (commencing with Section 7251) with respect to a retail sale in this state of a digital product transferred electronically or accessed remotely to the extent that the retailer has paid a retail sales tax imposed with respect to that digital product by any other state, political subdivision thereof, or the District of Columbia at the time of sale.",
     "(c) A credit allowed by this section shall not be allowed against taxes that are measured by periodic payments made under a lease, to the extent that the taxes imposed by any other state, political subdivision thereof, or the District of Columbia were also measured by periodic payments made under a lease for a period before the storage, use, or other consumption of the property in this state.",
     "(d) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6452.1@RTC6452.1.20171751
  | .acceptable => 
    ["(a) Notwithstanding Section 6451, every person that purchases tangible personal property, the storage, use, or other consumption of which is subject to qualified use tax, as defined in subdivision (d), that is otherwise required to report and remit that tax pursuant to this part, may elect to report and remit qualified use tax on an acceptable tax return.",
     "(b) (1) A person that reports qualified use tax on an acceptable tax return is deemed to have made the election authorized by this section.",
     "(2) (A) In the case of a married individual filing a separate California personal income tax return, an election may be made to report either one-half of the qualified use tax or the entire qualified use tax on his or her separate California personal income tax return.",
     "(B) If an individual elects to report one-half of the qualified use tax, that election will not be binding with respect to the remaining one-half of the qualified use tax owed by that individual and that individual’s spouse.",
     "(c) An election to report qualified use tax on an acceptable tax return shall be irrevocable. An acceptable tax return that contains use tax shall be considered a tax return for purposes of this part.",
     "(d) For purposes of this section:",
     "(1) “Acceptable tax return” means an original return that is filed pursuant to Article 1 (commencing with Section 18501) and Article 2 (commencing with Section 18601) of Chapter 2 of Part 10.2, Section 18633 or 18633.5, or Article 3 (commencing with Section 23771) of Chapter 4 of Part 11.",
     "(2) (A) Except as provided in subparagraph (B), “qualified use tax” means either of the following:",
     "(i) For one or more single nonbusiness purchases of individual items of tangible personal property each with a sales price of less than one thousand dollars ($1,000), either of the following:",
     "(I) The use tax imposed under this part, Article XIII of the California Constitution, in conformity with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) that has not been paid to a retailer holding a seller’s permit or certificate of registration-use tax.",
     "(II) The estimated amount of use tax as calculated by the board. The board shall annually calculate the estimated amount of use tax due according to a person’s adjusted gross income and by July 30 of each calendar year make available to the Franchise Tax Board those amounts in the form of a use tax table as part of the accompanying instructions of the acceptable tax return.",
     "(ii) For one or more single nonbusiness purchases of individual items of tangible personal property each with a sales price of one thousand dollars ($1,000) or more, or for any tangible personal property purchased for use in a trade or business, the amount of use tax imposed under this part, Article XIII of the California Constitution, the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) that has not been paid to a retailer holding a seller’s permit or certificate of registration-use tax.",
     "(B) “Qualified use tax” does not include:",
     "(i) Use tax imposed on the storage, use, or other consumption of a mobilehome or a commercial coach that is required to be registered annually pursuant to the Health and Safety Code or use tax imposed on the storage, use, or other consumption of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code.",
     "(ii) Use tax imposed on the storage, use, or other consumption of a vehicle, vessel, or aircraft.",
     "(iii) Use tax imposed on a lease of tangible personal property.",
     "(iv) Use tax imposed on the storage, use, or other consumption of cigarettes, tobacco products, or cigarettes and tobacco products for which the purchaser is registered with the board as a cigarette consumer, a tobacco products consumer, or a cigarette and tobacco products consumer.",
     "(e) (1) If a person elects to report qualified use tax on an acceptable tax return, that person shall report and remit the qualified use tax by reporting the amount due based on all taxable purchases of tangible personal property made during the taxable year for which the acceptable tax return is required to be filed. A person that has made one or more single nonbusiness purchases of individual items of tangible personal property each with a sales price of less than one thousand dollars ($1,000) may satisfy his or her tax liability for those purchases by using the use tax table shown in the accompanying instructions of the acceptable tax return.",
     "(2) The qualified use tax shall be reported on and remitted with an acceptable tax return that is required to be filed for the taxable year in which the liability for the qualified use tax was incurred.",
     "(f) (1) The penalties and interest imposed under this part, in conformity with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) shall apply to use tax reported as qualified use tax on an acceptable return.",
     "(2) Any claims for refunds or credits of any use tax reported as qualified use tax on an acceptable tax return shall be made in accordance with Chapter 7 (commencing with Section 6901) of this part.",
     "(3) Qualified use tax shall be considered to be timely reported and remitted for purposes of this part, in conformity with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), and in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), if the qualified use tax is reported on and remitted with an acceptable tax return in accordance with the provisions of this section.",
     "(g) Notwithstanding a person’s payment of qualified use tax on an acceptable tax return, the board is not precluded from making any determinations for understatements of qualified use tax against that person in accordance with this chapter. However, with respect to one or more single nonbusiness purchases of individual items of tangible personal property each with a sales price of less than one thousand dollars ($1,000), the board shall be precluded from making any such determination against any person who uses the use tax table for purposes of satisfying his or her use tax liability when the person uses that table in accordance with the accompanying instructions.",
     "(h) (1) Of payments and credits shown on the return, together with any other credits associated with that person’s tax year, of a person that reports qualified use tax on an acceptable tax return, an amount equal to the qualified use tax liability reported on that acceptable tax return in accordance with this section shall be applied to that liability.",
     "(2) This subdivision shall apply to purchases of tangible personal property made on or after January 1, 2015, in taxable years beginning on or after January 1, 2015.",
     "(i) (1) This section does not apply to a person who is otherwise required to hold a seller’s permit or to register with the State Board of Equalization pursuant to Part 1 (commencing with Section 6001) of this division.",
     "(2) Except as otherwise provided, this section applies to purchases of tangible personal property made on or after January 1, 2010, in taxable years beginning on or after January 1, 2010.",
     "(3) The amendments made by Chapter 14 of the Statutes of 2011 shall apply to purchases of tangible personal property made on or after January 1, 2011, in taxable years beginning on or after January 1, 2011."]
  -- CA:18510@RTC18510.20175631
  | .incomeReturn => 
    ["(a) (1) (A) The Franchise Tax Board shall revise the returns required to be filed pursuant to this article, Article 2 (commencing with Section 18601), Section 18633, Section 18633.5, and Article 3 (commencing with Section 23771) of Chapter 4 of Part 11, and the accompanying instructions for filing those returns, in a form and manner approved by the State Board of Equalization, to allow a person to report and pay qualified use tax in accordance with Section 6452.1 and subparagraph (B).",
     "(B) The returns and instructions shall require the following:",
     "(i) That a taxpayer enter a number on the use tax line of the personal income tax return.",
     "(ii) That a taxpayer who enters the number zero on the use tax line of the personal income tax return check one of two boxes, the first of which shall indicate that the taxpayer owes no use tax, and the second of which shall indicate that the taxpayer has remitted his or her use tax obligation for the taxable year directly to the State Board of Equalization.",
     "(2) Within 10 working days of receiving from the Franchise Tax Board the returns and instructions described in subparagraph (A) of paragraph (1), the State Board of Equalization shall do either of the following:",
     "(A) Approve the form and manner of the returns and instructions and notify the Franchise Tax Board of this approval.",
     "(B) Submit comments to the Franchise Tax Board regarding changes to the returns and instructions that shall be incorporated before the State Board of Equalization approves the form and manner of the returns and instructions.",
     "(b) (1) Of payments and credits shown on the return, together with any other credits associated with that person’s tax year, of a person that reports qualified use tax on an acceptable tax return, an amount equal to the qualified use tax liability reported on that acceptable tax return in accordance with Section 6452.1 shall be applied to that liability.",
     "(2) This subdivision shall apply to returns filed for taxable years beginning on or after January 1, 2015.",
     "(c) The Franchise Tax Board shall transfer the qualified use tax received pursuant to Section 6452.1, and any information the State Board of Equalization deems necessary for its administration of the use tax, to the State Board of Equalization within 60 days from the date the use tax is received or the acceptable tax return is processed, whichever is later.",
     "(d) Except as otherwise provided, this section shall be operative for returns filed for taxable years beginning on and after January 1, 2010.",
     "(e) The amendments made by Chapter 14 of the Statutes of 2011 shall apply to returns filed for taxable years beginning on and after January 1, 2011.",
     "(f) The amendments to this section made by the act adding this subdivision shall apply to returns filed for taxable years beginning on and after January 1, 2017."]
end TaxLaw.GoodsLaw
