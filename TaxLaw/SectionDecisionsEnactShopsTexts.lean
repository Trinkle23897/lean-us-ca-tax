import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactShopsLaw
open Lean

inductive Code where
  | readCA_6001
  | readCA_6003
  | readCA_6004
  | readCA_6005
  | readCA_6006_6
  | readCA_6009_RTC6009_19652
  | readCA_6010_11
  | readCA_6010_40
  | readCA_6010_4
  | readCA_6010_7
  | readCA_6013
  | readCA_6016_3
  | readCA_6016_5
  | readCA_6016_RTC6016_194136
  | readCA_6018_4
  | readCA_6018_5
  | readCA_6018_7
  | readCA_6018_8
  | readCA_6019
  | readCA_6020
  | readCA_6025
  | readCA_6028
  | readCA_6030
  | readCA_6040
  | readCA_6043_1
  | readCA_6045
  | readCA_6263
  | readCA_6384
  | readCA_6386
  | readCA_6387
  | readCA_6405
  | readCA_6410
  | readCA_6422_1
  | readCA_23561
  | readCA_23804
  | readCA_23807
  | readCA_24612
  | readCA_17301_4
  | readCA_17301_5
  | readCA_17301
  | readCA_17304
  | readCA_17306
  | readCA_5301
  | readCA_5391
  | readCA_5392
  | readCA_5451
  | readCA_5452
  | readCA_5453
  | readCA_5456
  | readCA_5720_5
  | readCA_5720
  | readCA_5721
  | readCA_5761
  | readCA_5762
  | readCA_5763
  | readCA_5781
  | readCA_5782
  | readCA_5800
  | readCA_5811
  | readCA_5840
  | readCA_5900
  | readCA_5902
  | readCA_5903
  | readCA_5908
  | readUS_4219
  | readUS_4291
  | readUS_4293
  | readUS_4413
  | readUS_4073
  | readUS_4227
  | readUS_4405
  | readUS_4414
  | readCA_30001
  | readCA_30102_5
  | readCA_30103
  | readCA_30104
  | readCA_30105_5
  | readCA_30105
  | readCA_30106
  | readCA_30107
  | readCA_30131
  | readCA_30166_1
  | readCA_30448
  | readCA_30473
  | readCA_30480
  | readCA_17943
  | readCA_31201
  | readCA_31203
  | readCA_32152
  | readCA_32203
  | readCA_32452_1
  | readCA_32552
  | readUS_2103
  | readUS_2205
  | readUS_2206
  | readUS_2207
  | readCA_75_18
  | readCA_75_2
  | readCA_75_3
  | readCA_75_42
  | readCA_75_4
  | readCA_75_50
  | readCA_75_6
  | readCA_75_80
  | readCA_75_8
  | readCA_75_9
  | readCA_17677
  | readCA_23701y
  | readCA_23704_3
  | readCA_23706
  | readCA_23710
  | readUS_515
  | readUS_526
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_6001 => "6001"
  | .readCA_6003 => "6003"
  | .readCA_6004 => "6004"
  | .readCA_6005 => "6005"
  | .readCA_6006_6 => "6006.6"
  | .readCA_6009_RTC6009_19652 => "CA:6009@RTC6009.19652"
  | .readCA_6010_11 => "6010.11"
  | .readCA_6010_40 => "6010.40"
  | .readCA_6010_4 => "6010.4"
  | .readCA_6010_7 => "6010.7"
  | .readCA_6013 => "6013"
  | .readCA_6016_3 => "6016.3"
  | .readCA_6016_5 => "6016.5"
  | .readCA_6016_RTC6016_194136 => "CA:6016@RTC6016.194136"
  | .readCA_6018_4 => "6018.4"
  | .readCA_6018_5 => "6018.5"
  | .readCA_6018_7 => "6018.7"
  | .readCA_6018_8 => "6018.8"
  | .readCA_6019 => "6019"
  | .readCA_6020 => "6020"
  | .readCA_6025 => "6025"
  | .readCA_6028 => "6028"
  | .readCA_6030 => "6030"
  | .readCA_6040 => "6040"
  | .readCA_6043_1 => "6043.1"
  | .readCA_6045 => "6045"
  | .readCA_6263 => "6263"
  | .readCA_6384 => "6384"
  | .readCA_6386 => "6386"
  | .readCA_6387 => "6387"
  | .readCA_6405 => "6405"
  | .readCA_6410 => "6410"
  | .readCA_6422_1 => "6422.1"
  | .readCA_23561 => "23561"
  | .readCA_23804 => "23804"
  | .readCA_23807 => "23807"
  | .readCA_24612 => "24612"
  | .readCA_17301_4 => "17301.4"
  | .readCA_17301_5 => "17301.5"
  | .readCA_17301 => "17301"
  | .readCA_17304 => "17304"
  | .readCA_17306 => "17306"
  | .readCA_5301 => "5301"
  | .readCA_5391 => "5391"
  | .readCA_5392 => "5392"
  | .readCA_5451 => "5451"
  | .readCA_5452 => "5452"
  | .readCA_5453 => "5453"
  | .readCA_5456 => "5456"
  | .readCA_5720_5 => "5720.5"
  | .readCA_5720 => "5720"
  | .readCA_5721 => "5721"
  | .readCA_5761 => "5761"
  | .readCA_5762 => "5762"
  | .readCA_5763 => "5763"
  | .readCA_5781 => "5781"
  | .readCA_5782 => "5782"
  | .readCA_5800 => "5800"
  | .readCA_5811 => "5811"
  | .readCA_5840 => "5840"
  | .readCA_5900 => "5900"
  | .readCA_5902 => "5902"
  | .readCA_5903 => "5903"
  | .readCA_5908 => "5908"
  | .readUS_4219 => "US:4219"
  | .readUS_4291 => "US:4291"
  | .readUS_4293 => "US:4293"
  | .readUS_4413 => "US:4413"
  | .readUS_4073 => "US:4073"
  | .readUS_4227 => "US:4227"
  | .readUS_4405 => "US:4405"
  | .readUS_4414 => "US:4414"
  | .readCA_30001 => "30001"
  | .readCA_30102_5 => "30102.5"
  | .readCA_30103 => "30103"
  | .readCA_30104 => "30104"
  | .readCA_30105_5 => "30105.5"
  | .readCA_30105 => "30105"
  | .readCA_30106 => "30106"
  | .readCA_30107 => "30107"
  | .readCA_30131 => "30131"
  | .readCA_30166_1 => "30166.1"
  | .readCA_30448 => "30448"
  | .readCA_30473 => "30473"
  | .readCA_30480 => "30480"
  | .readCA_17943 => "17943"
  | .readCA_31201 => "31201"
  | .readCA_31203 => "31203"
  | .readCA_32152 => "32152"
  | .readCA_32203 => "32203"
  | .readCA_32452_1 => "32452.1"
  | .readCA_32552 => "32552"
  | .readUS_2103 => "US:2103"
  | .readUS_2205 => "US:2205"
  | .readUS_2206 => "US:2206"
  | .readUS_2207 => "US:2207"
  | .readCA_75_18 => "75.18"
  | .readCA_75_2 => "75.2"
  | .readCA_75_3 => "75.3"
  | .readCA_75_42 => "75.42"
  | .readCA_75_4 => "75.4"
  | .readCA_75_50 => "75.50"
  | .readCA_75_6 => "75.6"
  | .readCA_75_80 => "75.80"
  | .readCA_75_8 => "75.8"
  | .readCA_75_9 => "75.9"
  | .readCA_17677 => "17677"
  | .readCA_23701y => "23701y"
  | .readCA_23704_3 => "23704.3"
  | .readCA_23706 => "23706"
  | .readCA_23710 => "23710"
  | .readUS_515 => "US:515"
  | .readUS_526 => "US:526"

def Code.words : Code → List String
  -- CA:6001@RTC6001.194136
  | .readCA_6001 =>
    ["This part is known and may be cited as the “Sales and Use Tax Law.”"]
  -- CA:6003@RTC6003.194136
  | .readCA_6003 =>
    ["“Sales tax” means the tax imposed by Chapter 2 of this part."]
  -- CA:6004@RTC6004.194136
  | .readCA_6004 =>
    ["“Use tax” means the tax imposed by Chapter 3 of this part."]
  -- CA:6005@RTC6005.1994120046
  | .readCA_6005 =>
    ["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, assignee for the benefit of creditors, trustee, trustee in bankruptcy, syndicate, the United States, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit."]
  -- CA:6006.6@RTC6006.6.19571482
  | .readCA_6006_6 =>
    ["“Sale” includes any sale at an auction in respect to tangible personal property which is sold to a successful bidder at the auction upon an agreement or understanding at the time of the sale that the property involved either will not be delivered to the successful bidder or that any amount which he may pay for the property pursuant to the sale will be returned to him. The tax shall be computed in such case upon the amount of the successful bid."]
  -- CA:6009@RTC6009.19652
  | .readCA_6009_RTC6009_19652 =>
    ["“Use” includes the exercise of any right or power over tangible personal property incident to the ownership of that property, and also includes the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease, except that it does not include the sale of that property in the regular course of business."]
  -- CA:6010.11@RTC6010.11.198415111
  | .readCA_6010_11 =>
    ["“Sale” and “purchase,” for the purpose of this part, do not include any transfer of a qualified mass commuting vehicle pursuant to a safe harbor lease arrangement described in Section 168(f)(8) of the Internal Revenue Code of 1954, as amended by Section 208 of Public Law 97-248, Section 5 of Public Law 97-354, and Section 102 of Public Law 97-448, or pursuant to a sale-leaseback or lease-leaseback arrangement which includes a safe harbor lease arrangement. For purposes of this section, “qualified mass commuting vehicle” means a qualified mass commuting vehicle as defined in Section 103(b)(9) of the Internal Revenue Code of 1954."]
  -- CA:6010.40@RTC6010.40.19993612
  | .readCA_6010_40 =>
    ["“Sale” and “purchase,” for the purpose of this part, do not include the transfer by a city, city and county, county, or other local government animal shelter or a nonprofit animal welfare organization of any animal to an individual for use as a pet, or any charges made by the government shelter or nonprofit organization for services in connection with the transfer of that animal, including, but not limited to, the spaying or neutering or future spaying or neutering of the animal, or any vaccination, future vaccination, or similar service. For purposes of this section, “nonprofit animal welfare organization” means any organization formed and operated for the primary purpose of prevention of abuse, neglect, or exploitation of animals and that qualifies for the exemption from taxation pursuant to Section 23701d."]
  -- CA:6010.4@RTC6010.4.1972640
  | .readCA_6010_4 =>
    ["If two or more persons engaged in the production and distribution of motion pictures for use in any media form a partnership for the purpose of reducing the cost of producing motion pictures through the sharing of the use of equipment, studio facilities and the services of personnel, the furnishing (without transferring title to tangible personal property) of such equipment, facilities and services by the partnership to its members for the purpose of the production of motion pictures by its members shall not constitute either a “sale” or “purchase.”"]
  -- CA:6010.7@RTC6010.7.19781211
  | .readCA_6010_7 =>
    ["Paragraph (5) of subdivision (g) of Section 6006, paragraph (5) of subdivision (e) of Section 6010, and Section 6094.1 shall have no application to a lease of a chemical toilet unit. Such a lease is a “sale” and “purchase” and the taxes imposed by this part apply measured by the lease or rental price accordingly, regardless of whether the unit is leased in substantially the same form as acquired and regardless of whether sales tax or use tax has been paid with respect to the chemical toilets at the time of their acquisition."]
  -- CA:6013@RTC6013.194136
  | .readCA_6013 =>
    ["“Business” includes any activity engaged in by any person or caused to be engaged in by him with the object of gain, benefit, or advantage, either direct or indirect."]
  -- CA:6016.3@RTC6016.3.19711777
  | .readCA_6016_3 =>
    ["“Tangible personal property,” for the purpose of this part, includes any leased fixtures if the lessor has the right to remove the fixtures upon breach or termination of the lease, unless the lessor is also the lessor of the realty."]
  -- CA:6016.5@RTC6016.5.19651960
  | .readCA_6016_5 =>
    ["Notwithstanding any other provision of law, “tangible personal property,” for purposes of this part, does not include telephone and telegraph lines, electrical transmission and distribution lines, and the poles, towers, or conduit by which they are supported or in which they are contained."]
  -- CA:6016@RTC6016.194136
  | .readCA_6016_RTC6016_194136 =>
    ["“Tangible personal property” means personal property which may be seen, weighed, measured, felt, or touched, or which is in any other manner perceptible to the senses."]
  -- CA:6018.4@RTC6018.4.19781182
  | .readCA_6018_4 =>
    ["A licensed chiropractor is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, vitamins, minerals, dietary supplements, and orthotic devices used or furnished by him in the performance of his professional services."]
  -- CA:6018.5@RTC6018.5.196117
  | .readCA_6018_5 =>
    ["A licensed podiatrist is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, the prosthetic materials and inlays used or furnished by him in the performance of his professional services in the diagnosis, treatment, or correction of conditions of the human foot, including the adaptation of arch supports or special footgear for the aid thereof."]
  -- CA:6018.7@RTC6018.7.198415761
  | .readCA_6018_7 =>
    ["A licensed hearing aid dispenser is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to hearing aids sold or furnished by him or her."]
  -- CA:6018.8@RTC6018.8.198415102
  | .readCA_6018_8 =>
    ["The Department of Transportation is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, passenger transportation vehicles, including, but not limited to, rail passenger cars, locomotives, other rail vehicles, bus and van fleets, and ferryboats, which it sells to and leases back from any person pursuant to Article 4 (commencing with Section 14060) of Chapter 1 of Part 5 of Division 3 of Title 2 of the Government Code."]
  -- CA:6019@RTC6019.1951870
  | .readCA_6019 =>
    ["Every individual, firm, copartnership, joint venture, trust, business trust, syndicate, association or corporation making more than two retail sales of tangible personal property during any 12-month period, including sales made in the capacity of assignee for the benefit of creditors, or receiver or trustee in bankruptcy, shall be considered a retailer within the provisions of this part in his or its individual, firm, copartnership, joint venture, trust, business trust, syndicate, associate or corporate capacity."]
  -- CA:6020@RTC6020.19823011
  | .readCA_6020 =>
    ["Producers of X-ray films or photographs for the purpose of diagnosing medical or dental conditions of human beings, excluding use of those products for purely cosmetic purposes, are the consumers of materials and supplies used in the production thereof."]
  -- CA:6025@RTC6025.20037021
  | .readCA_6025 =>
    ["This chapter shall be known as and referred to as the “Streamlined Sales Tax Project.”"]
  -- CA:6028@RTC6028.20037021
  | .readCA_6028 =>
    ["The state’s decision to join the Streamlined Sales Tax Project shall not invalidate, amend, or otherwise modify, in whole or in part, any provision of the law of this state. Implementation of any provision of the agreement in this state, whether adopted before, at, or after this state’s adoption of the agreement, shall be exclusively done by a separate act or acts of the Legislature."]
  -- CA:6030@RTC6030.20037021
  | .readCA_6030 =>
    ["The agreement is an accord among individual cooperating sovereigns in furtherance of their governmental functions. The agreement provides a mechanism among the member states to establish and maintain a cooperative, simplified system for the application and administration of sales and use taxes under the duly adopted law of each member state."]
  -- CA:6040@RTC6040.201952
  | .readCA_6040 =>
    ["This chapter shall be known as and referred to as the Marketplace Facilitator Act."]
  -- CA:6043.1@RTC6043.1.20214214
  | .readCA_6043_1 =>
    ["A marketplace facilitator that is registered with the department or required to register with the department under any law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001) and that facilitates a retail sale of tangible personal property by a marketplace seller is the retailer or dealer or both for purposes of collecting and remitting any fee imposed on the consumer in regards to that retail sale."]
  -- CA:6045@RTC6045.20214215
  | .readCA_6045 =>
    ["A marketplace seller shall register with the department under Chapter 2 (commencing with Section 6051), Chapter 3 (commencing with Section 6201), or any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001), as required, for retail sales made on its own behalf and not facilitated through a registered marketplace facilitator."]
  -- CA:6263@RTC6263.2000324
  | .readCA_6263 =>
    ["No person, other than the manufacturer who has received authorization to sell the motor vehicle in California or a person authorized by the manufacturer, shall install a vehicle emission control label on any motor vehicle. No person shall remove, alter, deface, obscure, or destroy a vehicle emission control label or any label required to be affixed to any motor vehicle certified pursuant to the National Emissions Standards Act (42 U.S.C. Sec. 7521 et seq., and Subpart A (commencing with Sec. 86.078-3) of Part 86 of Title 40 of the Code of Federal Regulations). Any person who violates any provision of this section is guilty of a misdemeanor and is subject to a fine of not more than five thousand dollars ($5,000) or imprisonment in the county jail for not more than one year, or both that fine and imprisonment."]
  -- CA:6384@RTC6384.1955795
  | .readCA_6384 =>
    ["Notwithstanding any other provision of law the tax imposed under this part shall apply to the gross receipts from the sale of any tangible personal property to contractors purchasing such property either as the agents of the United States or for their own account and subsequent resale to the United States for use in the performance of contracts with the United States for the construction of improvements on or to real property in this State."]
  -- CA:6386@RTC6386.1970547
  | .readCA_6386 =>
    ["There are exempted from the computation of the amount of the sales tax the gross receipts from the sale in this state of tangible personal property to a holder of a valid seller’s permit issued under Section 6067 when the property is used by the purchaser outside of this state in his performance of a contract to improve real property and, as a result of such use, is incorporated into and becomes a part of real property located outside of this state. This exemption shall apply only if the purchaser certifies in writing to the seller, in such form as the board may prescribe, that the property will be used in a manner and for a purpose herein specified."]
  -- CA:6387@RTC6387.19551505
  | .readCA_6387 =>
    ["There are exempted from the computation of the amount of the sales tax the gross receipts from sales of tangible personal property purchased for use solely outside this State and delivered to a forwarding agent, export packer, or other person engaged in the business of preparing goods for export or arranging for their exportation, and actually delivered to a port outside the continental limits of the United States prior to making any use thereof."]
  -- CA:6405@RTC6405.20073421
  | .readCA_6405 =>
    ["Notwithstanding Section 6246, the storage, use, or other consumption in this state of the first eight hundred dollars ($800) of tangible personal property purchased in a foreign country by an individual from a retailer and personally hand-carried into this state from the foreign country within any 30-day period is exempt from the use tax. This section shall not apply to property sent or shipped to this state."]
  -- CA:6410@RTC6410.19867151
  | .readCA_6410 =>
    ["The storage, use, or other consumption in this state of new or used trailers or semitrailers which involves the moving or operation laden of those trailers or semitrailers in accordance with a one-trip permit issued pursuant to Section 4003.5 of the Vehicle Code is exempted from the use tax."]
  -- CA:6422.1@RTC6422.1.1984144190
  | .readCA_6422_1 =>
    ["The board may provide for exemption certificates and other tax clearance certificates to be issued by it or by retailers selling vehicles as defined in Article 1 (commencing with Section 6271) of Chapter 3.5, commercial coaches as defined in Section 18001.8 of the Health and Safety Code or mobilehomes as defined by Section 18008 of the Health and Safety Code. The certificates shall be used to allow a completion of registration of a vehicle by the Department of Motor Vehicles or a commercial coach or mobilehome by the Department of Housing and Community Development. The certificates may indicate that the board finds that no use tax is due or is likely to become due with respect to the storage, use, or other consumption of the vehicle, commercial coach, or mobilehome, or that the tax has been paid or is to be paid in a manner not requiring the withholding of a registration or transfer of registration. The certificates shall be in such form as the board may prescribe and shall be executed, issued and accepted for clearance of registration on such conditions as the board may prescribe. The issuance, alteration, forgery, or use of any such certificate in a manner contrary to the requirements of the board constitutes a misdemeanor."]
  -- CA:23561@RTC23561.200677358
  | .readCA_23561 =>
    ["No decree of dissolution shall be made and entered by any court, nor shall the county clerk of any county or the Secretary of State file any such decree, or file any other document by which the term of existence of any taxpayer shall be reduced or terminated, nor shall the Secretary of State file any certificate of the surrender by a foreign corporation of its right to do intrastate business in this State if the corporate powers, rights, and privileges of the corporation have been suspended or forfeited by the Franchise Tax Board for failure to pay the tax, penalties, or interest due under this part or Part 10.2 (commencing with Section 18401)."]
  -- CA:23804@RTC23804.200326810
  | .readCA_23804 =>
    ["Section 1367(b)(4) of the Internal Revenue Code, relating to adjustments in case of inherited stock, shall apply for decedents dying after December 31, 1996."]
  -- CA:23807@RTC23807.1987113955
  | .readCA_23807 =>
    ["Section 1372 of the Internal Revenue Code shall be modified so that references to partnership treatment shall be to Internal Revenue Code partnership provisions, as modified by Part 10 (commencing with Section 17001)."]
  -- CA:24612@RTC24612.199269822
  | .readCA_24612 =>
    ["Sections 413(b)(6) and 413(c)(5) of the Internal Revenue Code, relating to liability for funding tax, shall not apply."]
  -- CA:17301.4@RTC17301.4.20019207
  | .readCA_17301_4 =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the term “total adjusted gross income” means adjusted gross income for the entire year determined under Section 17072 regardless of source, taking into account paragraph (2) of subdivision (h) of Section 17024.5 and Section 17203."]
  -- CA:17301.5@RTC17301.5.20019208
  | .readCA_17301_5 =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the term “total taxable income” means taxable income for the entire year determined under Section 17073 regardless of source."]
  -- CA:17301@RTC17301.20019205
  | .readCA_17301 =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the proper apportionment and allocation of the deductions in computing “taxable income of a nonresident or part-year resident” computed under paragraph (1) of subdivision (i) of Section 17041 with respect to sources of income within and without the state shall be determined under rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:17304@RTC17304.200192011
  | .readCA_17304 =>
    ["In the case of a nonresident or part-year resident, itemized deductions allowed as a deduction for the taxable year under Section 63 of the Internal Revenue Code, as modified by Section 17073, or the standard deduction (as provided in Section 17073.5), shall be allowed in computing “taxable income of a nonresident or part-year resident” in the ratio (not to exceed 1.00) that California adjusted gross income (as defined in Section 17301.3) bears to total adjusted gross income (as defined in Section 17301.4)."]
  -- CA:17306@RTC17306.200192012
  | .readCA_17306 =>
    ["In the case of a nonresident or part-year resident, in computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, references to “adjusted gross income” for purposes of computing limitations based upon adjusted gross income, shall mean “California adjusted gross income” (as defined in Section 17301.3) for the same taxable year without regard to the limitation used pursuant to paragraph (2) of subdivision (h) of Section 17024.5 in computing “total adjusted gross income” (as defined in Section 17301.4) for that taxable year."]
  -- CA:5301@RTC5301.19611703
  | .readCA_5301 =>
    ["It is the intent of the Legislature in enacting this part to provide for a uniform countywide system of ad valorem taxation of all aircraft in this State, regardless of where the aircraft is based in the State."]
  -- CA:5391@RTC5391.19806103.5
  | .readCA_5391 =>
    ["For the 1980–81 fiscal year and each fiscal year thereafter, aircraft subject to this part shall be taxed at the same rate and in the same manner as all other personal property. Aircraft which are considered business inventories, within the meaning of Section 129 of the Revenue and Taxation Code, shall be included in the inventory exemption."]
  -- CA:5392@RTC5392.19806104
  | .readCA_5392 =>
    ["The tax on aircraft subject to this part shall be collected in the same manner as all other personal property."]
  -- CA:5451@RTC5451.19611703
  | .readCA_5451 =>
    ["The revenue derived from any tax levied pursuant to this part shall be distributed as prescribed in this chapter."]
  -- CA:5452@RTC5452.19611703
  | .readCA_5452 =>
    ["If the aircraft are habitually based in a city and any school districts, the proceeds shall be distributed one-third to the city, one-third to the school districts, and one-third to the county."]
  -- CA:5453@RTC5453.19611703
  | .readCA_5453 =>
    ["If the aircraft are habitually based outside of a city, but in any school districts, the proceeds shall be distributed one-half to the school districts and one-half to the county."]
  -- CA:5456@RTC5456.19802023
  | .readCA_5456 =>
    ["The details of the method of distribution shall be supplied by the county auditor and shall fairly carry out the purpose of this chapter."]
  -- CA:5720.5@RTC5720.5.1972665
  | .readCA_5720_5 =>
    ["“Stud fee classification” will be determined by the highest stud fee charged for the mating of a mare to a stallion during the previous calendar year."]
  -- CA:5720@RTC5720.19711759
  | .readCA_5720 =>
    ["“Stud fee” is the sum of money charged by a stallion owner for the mating of his stallion to a broodmare."]
  -- CA:5721@RTC5721.1972665
  | .readCA_5721 =>
    ["For the 1973 calendar year and each calendar year thereafter, on the privilege of breeding, training, caring for or racing a racehorse in this state, there is hereby imposed an annual tax on owners of racehorses for such racehorses domiciled in this state, which shall be in lieu of any property tax on racehorses subject to taxation pursuant to this part."]
  -- CA:5761@RTC5761.1972665
  | .readCA_5761 =>
    ["The tax imposed pursuant to this part shall be determined as of 12:01 a. m. January 1 of the calendar year for which it is imposed and shall be immediately due and payable to the tax collector of the county in which the racehorse is domiciled."]
  -- CA:5762@RTC5762.1972665
  | .readCA_5762 =>
    ["The tax imposed by this part shall become delinquent at 5 p.m. on the 15th day of February of the calendar year for which it is imposed."]
  -- CA:5763@RTC5763.1972665
  | .readCA_5763 =>
    ["A delinquent penalty of 6 percent shall attach at 5 p.m. on the day any tax imposed by this part becomes delinquent. An additional penalty of 1 percent shall attach to the tax on the first day of the first calendar month commencing after the tax becomes delinquent and on the first day of each calendar month thereafter, until the delinquent tax and penalties have been paid in full."]
  -- CA:5781@RTC5781.19711759
  | .readCA_5781 =>
    ["The State Board of Equalization shall make such reasonable rules and regulations and prepare such forms as are necessary to carry out the intent and purposes of this part."]
  -- CA:5782@RTC5782.1972665
  | .readCA_5782 =>
    ["On forms provided through the office of the assessor, the owner of a racehorse either in person, through his representative or by mail, shall report the tax due. The reports required by this section may be filed with the tax collector of the county in which the racehorse had its domicile. The reports shall be filed on or before 5:00 p.m. on the day the tax due becomes delinquent."]
  -- CA:5800@RTC5800.19917962
  | .readCA_5800 =>
    ["This part shall be known and may be cited as “The Manufactured Home Property Tax Law.”"]
  -- CA:5811@RTC5811.200277538
  | .readCA_5811 =>
    ["The amount of local property tax on a manufactured home shall be determined by applying the appropriate assessment ratio and tax rate to the taxable value of the manufactured home. The “appropriate tax rate” is the rate determined under Section 93 for the tax rate area in which the manufactured home is situated."]
  -- CA:5840@RTC5840.19802857
  | .readCA_5840 =>
    ["The board shall make such rules and regulations and prepare such forms as are necessary for the administration of, and to carry out the intent and purposes of, this part."]
  -- CA:5900@RTC5900.199338710
  | .readCA_5900 =>
    ["This part shall be known and may be cited as “The Morgan Property Taxpayers’ Bill of Rights.”"]
  -- CA:5902@RTC5902.199338710
  | .readCA_5902 =>
    ["This part shall be administered by the board."]
  -- CA:5903@RTC5903.199338710
  | .readCA_5903 =>
    ["“Advocate” as used in this part means the “Property Taxpayers’ Advocate” designated pursuant to Section 5904."]
  -- CA:5908@RTC5908.199338710
  | .readCA_5908 =>
    ["Upon request of a county assessor or assessors, the advocate, in conjunction with any other programs of the board, shall assist assessors in their efforts to provide education and instruction to their staffs and local taxpayers for purposes of promoting taxpayer understanding and compliance with the property tax laws, and, to the extent feasible, statewide uniformity in the application of property tax laws."]
  -- US:4219
  | .readUS_4219 =>
    ["In case any person acquires from the manufacturer, producer, or importer of an article, by operation of law or as a result of any transaction not taxable under this chapter, the right to sell such article, the sale of such article by such person shall be taxable under this chapter as if made by the manufacturer, producer, or importer, and such person shall be liable for the tax."]
  -- US:4291
  | .readUS_4291 =>
    ["Except as otherwise provided in section 4263(a), every person receiving any payment for facilities or services on which a tax is imposed upon the payor thereof under this chapter shall collect the amount of the tax from the person making such payment."]
  -- US:4293
  | .readUS_4293 =>
    ["The Secretary of the Treasury may authorize exemption from the taxes imposed by section 4041, section 4051, chapter 32 (other than the taxes imposed by sections 4064 and 4121) and subchapter B of chapter 33, as to any particular article, or service or class of articles or services, to be purchased for the exclusive use of the United States, if he determines that the imposition of such taxes with respect to such articles or services, or class of articles or services will cause substantial burden or expense which can be avoided by granting tax exemption and that full benefit of such exemption, if granted, will accrue to the United States."]
  -- US:4413
  | .readUS_4413 =>
    ["Sections 4901, 4902, 4904, 4905, and 4906 shall extend to and apply to the special tax imposed by this subchapter and to the persons upon whom it is imposed, and for that purpose any activity which makes a person liable for special tax under this subchapter shall be considered to be a business or occupation referred to in such sections. No other provision of sections 4901 to 4907, inclusive, shall so extend or apply."]
  -- US:4073
  | .readUS_4073 =>
    ["The tax imposed by section 4071 shall not apply to tires sold for the exclusive use of the Department of Defense or the Coast Guard."]
  -- US:4227
  | .readUS_4227 =>
    ["For exception for a sale to an Indian tribal government (or its subdivision) for the exclusive use of an Indian tribal government (or its subdivision), see section 7871."]
  -- US:4405
  | .readUS_4405 =>
    ["For penalties and other administrative provisions applicable to this subchapter, see sections 4421 to 4423, inclusive; and subtitle F."]
  -- US:4414
  | .readUS_4414 =>
    ["For penalties and other general and administrative provisions applicable to this subchapter, see sections 4421 to 4423, inclusive; and subtitle F."]
  -- CA:30001@RTC30001.19896341
  | .readCA_30001 =>
    ["This part is known and may be cited as the “Cigarette and Tobacco Products Tax Law.”"]
  -- CA:30102.5@RTC30102.5.19896349
  | .readCA_30102_5 =>
    ["The taxes imposed by this part shall not apply to the distribution of cigarettes or tobacco products that are non-tax-paid under Chapter 52 of the Internal Revenue Act of 1954 as amended, and the cigarettes or tobacco products are under internal revenue bond or customs control."]
  -- CA:30103@RTC30103.198963410
  | .readCA_30103 =>
    ["The taxes imposed by this part shall not apply to the sale of cigarettes or tobacco products by the manufacturer to a licensed distributor."]
  -- CA:30104@RTC30104.20165.2
  | .readCA_30104 =>
    ["The taxes imposed by this part shall not apply to the sale of cigarettes or tobacco products by a distributor to a common carrier engaged in interstate or foreign passenger service or to a person authorized to sell cigarettes or tobacco products on the facilities of the carrier. Whenever cigarettes or tobacco products are sold by distributors to common carriers engaged in interstate or foreign passenger service for use or sale on facilities of the carriers, or to persons authorized to sell cigarettes or tobacco products on those facilities, the tax imposed under this part shall not be levied with respect to the sales of the cigarettes or tobacco products by the distributors, but a tax is hereby levied upon the carriers or upon the persons authorized to sell cigarettes or tobacco products on the facilities of the carriers, as the case may be, for the privilege of making sales in California at the same rate as set under this part. Those common carriers and authorized persons shall pay the tax imposed by this section and file reports with the board, as provided in Section 30186."]
  -- CA:30105.5@RTC30105.5.198963413
  | .readCA_30105_5 =>
    ["The taxes imposed by this part shall not apply to the sale or gift of federally tax-free cigarettes or tobacco products when the cigarettes or tobacco products are delivered directly from the manufacturer under Internal Revenue bond to a veterans’ home of the State of California or a hospital or domiciliary facility of the United States Veterans’ Administration for gratuitous issue to veterans receiving hospitalization or domiciliary care. The tax shall not be imposed with respect to the use or consumption of such cigarettes or tobacco products by the institution or by the veteran patients or domiciliaries."]
  -- CA:30105@RTC30105.198963412
  | .readCA_30105 =>
    ["The taxes imposed by this part shall not apply to the sale of cigarettes or tobacco products by the original importer to a licensed distributor if the cigarettes or tobacco products are manufactured outside the United States."]
  -- CA:30106@RTC30106.1970547
  | .readCA_30106 =>
    ["The taxes imposed by this part shall not apply to the use or consumption of untaxed cigarettes transported or brought into this state in a single lot or shipment of not more than 400 cigarettes by an individual for his own use or consumption, or of not more than 400 untaxed cigarettes obtained at one time from any of the instrumentalities listed in Section 30102."]
  -- CA:30107@RTC30107.198963414
  | .readCA_30107 =>
    ["The taxes resulting from a distribution of cigarettes or tobacco products within the meaning of subdivision (b) of Section 30008 shall be paid by the user or consumer."]
  -- CA:30131@RTC30131.19991268
  | .readCA_30131 =>
    ["Notwithstanding Section 30122, the California Children and Families Trust Fund is hereby created in the State Treasury for the exclusive purpose of funding those provisions of the California Children and Families Act of 1998 that are set forth in Division 108 (commencing with Section 130100) of the Health and Safety Code."]
  -- CA:30166.1@RTC30166.1.20038908
  | .readCA_30166_1 =>
    ["No later than July 1, 2005, the board shall submit a report to the Legislature that evaluates the average actual costs, including labor for applying indicia or impressions, bonding, warehousing, and leasing stamping equipment, including case cutters and packers, associated with applying stamps or meter impressions to cigarette packages. This report shall be updated every two years."]
  -- CA:30448@RTC30448.1967963
  | .readCA_30448 =>
    ["The court shall determine whether the seizure of the property was in accordance with law and enter an appropriate order for the disposition of the property."]
  -- CA:30473@RTC30473.200650120
  | .readCA_30473 =>
    ["Any person who falsely or fraudulently makes, forges, alters, reuses or counterfeits any stamp or meter impression provided for or authorized under this part, or tampers with any metering machine authorized under this part, or causes or procures to be falsely or fraudulently made, forged, altered, reused, or counterfeited, any such stamp or meter impression or knowingly and willfully utters, publishes, passes, or tenders as genuine any such false, forged, altered, reused, or counterfeited stamp or meter impression, for the purpose of evading the tax imposed by this part, is guilty of a felony and subject to imprisonment for two, three, or four years, or to a fine of not less than one thousand dollars ($1,000) and not more than twenty-five thousand dollars ($25,000), or to both fine and imprisonment."]
  -- CA:30480@RTC30480.199555544
  | .readCA_30480 =>
    ["Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court."]
  -- CA:17943@RTC17943.20013913
  | .readCA_17943 =>
    ["It is the intent of the Legislature that the amount of the annual fee described in Section 17942 shall apply to the taxable year beginning January 1, 2001, and subsequent taxable years, notwithstanding the results of any study prepared by the Franchise Tax Board and submitted to the Joint Legislative Budget Committee pursuant to former Section 17943."]
  -- CA:31201@RTC31201.20175052
  | .readCA_31201 =>
    ["This part shall be known and may be cited as the Property Tax Reimbursement Law."]
  -- CA:31203@RTC31203.20175052
  | .readCA_31203 =>
    ["Any property tax reimbursement collected by a qualified heavy equipment renter shall conform to Section 1656.5 of the Civil Code."]
  -- CA:32152@RTC32152.19551842
  | .readCA_32152 =>
    ["The board shall adopt such rules and regulations as may be necessary to coordinate so far as permitted by the provisions of this part the system of beer and wine taxation imposed by this part with the system of beer and wine taxation imposed by the internal revenue laws of the United States."]
  -- CA:32203@RTC32203.19551842
  | .readCA_32203 =>
    ["The board shall from time to time make examinations to determine the accuracy of the reports of sales submitted by common carriers and by persons licensed to sell distilled spirits on board boats and trains operated by common carriers. The board may make such rules for the enforcement of the provisions of Section 32202 as it deems necessary to adequately insure the collection of the tax."]
  -- CA:32452.1@RTC32452.1.1977921
  | .readCA_32452_1 =>
    ["For all purposes of this part, when records are maintained in liters the equivalent measure in wine gallons shall be determined by multiplying total liters by a conversion factor of 0.26417 for wine, and by a conversion factor of 0.264172 for distilled spirits."]
  -- CA:32552@RTC32552.19551842
  | .readCA_32552 =>
    ["Any person who wilfully evades or attempts in any manner to evade or defeat the payment of the excise tax imposed by this part is guilty of a felony."]
  -- US:2103
  | .readUS_2103 =>
    ["For the purpose of the tax imposed by section 2101, the value of the gross estate of every decedent nonresident not a citizen of the United States shall be that part of his gross estate (determined as provided in section 2031) which at the time of his death is situated in the United States."]
  -- US:2205
  | .readUS_2205 =>
    ["If the tax or any part thereof is paid by, or collected out of, that part of the estate passing to or in the possession of any person other than the executor in his capacity as such, such person shall be entitled to reimbursement out of any part of the estate still undistributed or by a just and equitable contribution by the persons whose interest in the estate of the decedent would have been reduced if the tax had been paid before the distribution of the estate or whose interest is subject to equal or prior liability for the payment of taxes, debts, or other charges against the estate, it being the purpose and intent of this chapter that so far as is practicable and unless otherwise directed by the will of the decedent the tax shall be paid out of the estate before its distribution."]
  -- US:2206
  | .readUS_2206 =>
    ["Unless the decedent directs otherwise in his will, if any part of the gross estate on which tax has been paid consists of proceeds of policies of insurance on the life of the decedent receivable by a beneficiary other than the executor, the executor shall be entitled to recover from such beneficiary such portion of the total tax paid as the proceeds of such policies bear to the taxable estate. If there is more than one such beneficiary, the executor shall be entitled to recover from such beneficiaries in the same ratio. In the case of such proceeds receivable by the surviving spouse of the decedent for which a deduction is allowed under section 2056 (relating to marital deduction), this section shall not apply to such proceeds except as to the amount thereof in excess of the aggregate amount of the marital deductions allowed under such section."]
  -- US:2207
  | .readUS_2207 =>
    ["Unless the decedent directs otherwise in his will, if any part of the gross estate on which the tax has been paid consists of the value of property included in the gross estate under section 2041, the executor shall be entitled to recover from the person receiving such property by reason of the exercise, nonexercise, or release of a power of appointment such portion of the total tax paid as the value of such property bears to the taxable estate. If there is more than one such person, the executor shall be entitled to recover from such persons in the same ratio. In the case of such property received by the surviving spouse of the decedent for which a deduction is allowed under section 2056 (relating to marital deduction), this section shall not apply to such property except as to the value thereof reduced by an amount equal to the excess of the aggregate amount of the marital deductions allowed under section 2056 over the amount of proceeds of insurance upon the life of the decedent receivable by the surviving spouse for which proceeds a marital deduction is allowed under such section."]
  -- CA:75.18@RTC75.18.19954994
  | .readCA_75_18 =>
    ["On and after July 1, 1997, if the actual date of the most recent change in ownership or completion of new construction entered on the supplemental roll occurs between January 1, and June 30, then the new base year value shall be adjusted on the January 1 following the change in ownership or completion of new construction by the inflation factor, which shall be determined as provided in subdivision (a) of Section 51."]
  -- CA:75.2@RTC75.2.1983498133
  | .readCA_75_2 =>
    ["“Current roll” means the roll for the fiscal year during which the change in ownership occurs or the new construction is completed."]
  -- CA:75.3@RTC75.3.1983498133
  | .readCA_75_3 =>
    ["“The roll being prepared” means the roll for the fiscal year following the fiscal year in which the change in ownership occurs or the new construction is completed."]
  -- CA:75.42@RTC75.42.198494613
  | .readCA_75_42 =>
    ["The information transmitted to the auditor by the assessor, together with the extended taxes due, or extension of the refund, shall be enrolled on the supplemental roll."]
  -- CA:75.4@RTC75.4.198311021.5
  | .readCA_75_4 =>
    ["“Current tax rate” means the tax rate applicable to the current roll, including any rate in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the California Constitution."]
  -- CA:75.50@RTC75.50.198494616
  | .readCA_75_50 =>
    ["The auditor shall transmit supplemental assessments entered on the supplemental roll to the tax collector for preparation of supplemental tax bills, and charge the tax collector with the taxes extended thereon."]
  -- CA:75.6@RTC75.6.1983498133
  | .readCA_75_6 =>
    ["“Fiscal year” means a fiscal year beginning July 1 and ending June 30."]
  -- CA:75.80@RTC75.80.1983110217.5
  | .readCA_75_80 =>
    ["This chapter shall apply to changes in ownership occurring, and new construction completed, on or after July 1, 1983."]
  -- CA:75.8@RTC75.8.1983498133
  | .readCA_75_8 =>
    ["“New base year value” means the full cash value of property on the date it changes ownership or of new construction on the date it is completed."]
  -- CA:75.9@RTC75.9.19874981
  | .readCA_75_9 =>
    ["“Taxable value” means the base year full value adjusted for any given lien date as required by law or the full cash value for the same date, whichever is less. In the case of real property which, prior to the date of the change in ownership or completion of new construction, was assessed by the board pursuant to Section 19 of Article XIII of the California Constitution, “taxable value” means that portion of the state-assessed value determined by the board to be properly allocable to the property which is subject to the supplemental assessment."]
  -- CA:17677@RTC17677.198348848
  | .readCA_17677 =>
    ["Every trust company operating a common trust fund shall make a return under penalties of perjury for each taxable year, stating specifically with respect to such fund the items of gross income and the deductions allowed by this article and shall include in the return information sufficient to identify the trusts and estates entitled to share in the taxable income of the common trust fund and the amount of the proportionate share of each such participant."]
  -- CA:23701y@RTC23701y.19996751
  | .readCA_23701y =>
    ["A credit union as defined in Section 14002 of the Financial Code. In addition, those credit unions are exempt from all other taxes and licenses, state, county, and municipal, imposed upon those credit unions, except taxes upon their real property, local utility user taxes, sales and use taxes, state energy resources surcharges, state emergency telephone users surcharges, unrelated business income taxes pursuant to Section 23731, motor vehicle and other vehicle registration license fees, and any other tax or license fee imposed by the state upon vehicles, motor vehicles, or the operation thereof."]
  -- CA:23704.3@RTC23704.3.200025226
  | .readCA_23704_3 =>
    ["Section 501(o) of the Internal Revenue Code, relating to treatment of hospitals participating in provider-sponsored organizations, shall apply, except that the reference to Section 501(c)(3) of the Internal Revenue Code, relating to charitable organizations, shall be modified to refer to Section 23701d."]
  -- CA:23706@RTC23706.1985146187
  | .readCA_23706 =>
    ["Any exemption from the bank and corporation franchise tax under Chapter 2 (commencing with Section 23101) or the corporation income tax under Chapter 3 (commencing with Section 23501), granted by any California statute on or after January 1, 1985, for an organization which is an instrumentality of this state, shall be provided for in this part of the code."]
  -- CA:23710@RTC23710.19881158
  | .readCA_23710 =>
    ["Any organization exempted from taxes imposed under this part pursuant to the provisions of this article shall not be disqualified for such exemption on the basis that it conducts bingo games pursuant to Section 326.5 of the Penal Code, provided that the proceeds from those games are used exclusively for charitable purposes."]
  -- US:515
  | .readUS_515 =>
    ["The amount of taxes imposed by foreign countries and possessions of the United States shall be allowed as a credit against the tax of an organization subject to the tax imposed by section 511 to the extent provided in section 901; and in the case of the tax imposed by section 511, the term “taxable income” as used in section 901 shall be read as “unrelated business taxable income”."]
  -- US:526
  | .readUS_526 =>
    ["There shall not be included in gross income the receipts of shipowners’ mutual protection and indemnity associations not organized for profit, and no part of the net earnings of which inures to the benefit of any private shareholder; but such corporations shall be subject as other persons to the tax on their taxable income from interest, dividends, and rents."]
end TaxLaw.SectionDecisionsEnactShopsLaw
