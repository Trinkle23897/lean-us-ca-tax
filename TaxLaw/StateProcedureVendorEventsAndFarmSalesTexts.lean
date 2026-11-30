import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureVendorEventsAndFarmSalesLaw
open Lean

inductive Code where
  | ca6073
  | ca6073x2
  | ca6074
  | ca6075
  | ca6077
  | ca6358
  | ca6358x1
  | ca6358x5
  | ca6094
  | ca6094x5
  | ca6243x1
  | ca6244
  | ca6247
  | ca6248
  | ca6055v2024349
  | ca6055v20243410
  | ca6203x5v20243411
  | ca6203x5v20243412
  | ca6150
  | ca6151
  | ca6170
  | ca6359
  | ca6363
  | ca6363x5
  | ca6363x6
  | ca6359x8
  | ca6364
  | ca6373
  | ca6361
  | ca6361x1
  | ca6370
  | ca6370x5
  | ca6359x2
  | ca6359x4
  | ca6359x45
  | ca6363x3
  | ca6363x4
  | ca6375x5
  | ca6365
  | ca6366x3
  | ca6366x4
  | ca6404
  | ca6362x4
  | ca6362x5
  | ca6362x7
  | ca6362x8
  | ca6372
  | ca6372x1
  | ca6379x8
  | ca6406v196924
  | ca6406v20262318
  | ca6363x10
  | ca6364x5
  | ca6369
  | ca6369x4
  | ca6369x6
  | ca6370x2
  | ca6371
  | ca6414
  | ca6369x7
  | ca6421
  | ca6423
  | ca6366
  | ca6366x1
  | ca6368
  | ca6368x1
  | ca6368x2
  | ca6366x2
  | ca6380
  | ca6381
  | ca6388
  | ca6388x5v20234271
  | ca6388x5v20234272
  | ca6396
  | ca6402
  | ca6411
  | ca6357x5
  | ca6385v20234421
  | ca6385v20234422
  | ca411
  | ca6353
  | ca6355
  | ca6356x5
  | ca6356x6
  | ca6357x7
  | ca6368x9
  | ca6376
  | ca6376x1
  | ca6376x2
  | ca6377x1
  | ca6378
  | ca6452
  | ca6452x05
  | ca6453
  | ca6455
  | ca6591x3
  | ca6452x1
  | ca6452x2
  | ca6487x3
  | ca6487x05
  | ca6487x06
  | ca6487x07
  | ca6487x2
  | ca6480
  | ca6480x1
  | ca6480x2
  | ca6480x4
  | ca6480x6
  | ca6480x9
  | ca7081
  | ca7083
  | ca7084
  | ca7085
  | ca7087
  | ca7088
  | ca7090
  | ca7091
  | ca7092
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca6073 => "6073"
  | .ca6073x2 => "6073.2"
  | .ca6074 => "6074"
  | .ca6075 => "6075"
  | .ca6077 => "6077"
  | .ca6358 => "6358"
  | .ca6358x1 => "6358.1"
  | .ca6358x5 => "6358.5"
  | .ca6094 => "6094"
  | .ca6094x5 => "6094.5"
  | .ca6243x1 => "6243.1"
  | .ca6244 => "6244"
  | .ca6247 => "6247"
  | .ca6248 => "6248"
  | .ca6055v2024349 => "CA:6055@RTC6055.2024349"
  | .ca6055v20243410 => "CA:6055@RTC6055.20243410"
  | .ca6203x5v20243411 => "CA:6203.5@RTC6203.5.20243411"
  | .ca6203x5v20243412 => "CA:6203.5@RTC6203.5.20243412"
  | .ca6150 => "6150"
  | .ca6151 => "6151"
  | .ca6170 => "6170"
  | .ca6359 => "6359"
  | .ca6363 => "6363"
  | .ca6363x5 => "6363.5"
  | .ca6363x6 => "6363.6"
  | .ca6359x8 => "6359.8"
  | .ca6364 => "6364"
  | .ca6373 => "6373"
  | .ca6361 => "6361"
  | .ca6361x1 => "6361.1"
  | .ca6370 => "6370"
  | .ca6370x5 => "6370.5"
  | .ca6359x2 => "6359.2"
  | .ca6359x4 => "6359.4"
  | .ca6359x45 => "6359.45"
  | .ca6363x3 => "6363.3"
  | .ca6363x4 => "6363.4"
  | .ca6375x5 => "6375.5"
  | .ca6365 => "6365"
  | .ca6366x3 => "6366.3"
  | .ca6366x4 => "6366.4"
  | .ca6404 => "6404"
  | .ca6362x4 => "6362.4"
  | .ca6362x5 => "6362.5"
  | .ca6362x7 => "6362.7"
  | .ca6362x8 => "6362.8"
  | .ca6372 => "6372"
  | .ca6372x1 => "6372.1"
  | .ca6379x8 => "6379.8"
  | .ca6406v196924 => "CA:6406@RTC6406.196924"
  | .ca6406v20262318 => "CA:6406@RTC6406.20262318"
  | .ca6363x10 => "6363.10"
  | .ca6364x5 => "6364.5"
  | .ca6369 => "6369"
  | .ca6369x4 => "6369.4"
  | .ca6369x6 => "6369.6"
  | .ca6370x2 => "6370.2"
  | .ca6371 => "6371"
  | .ca6414 => "6414"
  | .ca6369x7 => "6369.7"
  | .ca6421 => "6421"
  | .ca6423 => "6423"
  | .ca6366 => "6366"
  | .ca6366x1 => "6366.1"
  | .ca6368 => "6368"
  | .ca6368x1 => "6368.1"
  | .ca6368x2 => "6368.2"
  | .ca6366x2 => "6366.2"
  | .ca6380 => "6380"
  | .ca6381 => "6381"
  | .ca6388 => "6388"
  | .ca6388x5v20234271 => "CA:6388.5@RTC6388.5.20234271"
  | .ca6388x5v20234272 => "CA:6388.5@RTC6388.5.20234272"
  | .ca6396 => "6396"
  | .ca6402 => "6402"
  | .ca6411 => "6411"
  | .ca6357x5 => "6357.5"
  | .ca6385v20234421 => "CA:6385@RTC6385.20234421"
  | .ca6385v20234422 => "CA:6385@RTC6385.20234422"
  | .ca411 => "411"
  | .ca6353 => "6353"
  | .ca6355 => "6355"
  | .ca6356x5 => "6356.5"
  | .ca6356x6 => "6356.6"
  | .ca6357x7 => "6357.7"
  | .ca6368x9 => "6368.9"
  | .ca6376 => "6376"
  | .ca6376x1 => "6376.1"
  | .ca6376x2 => "6376.2"
  | .ca6377x1 => "6377.1"
  | .ca6378 => "6378"
  | .ca6452 => "6452"
  | .ca6452x05 => "6452.05"
  | .ca6453 => "6453"
  | .ca6455 => "6455"
  | .ca6591x3 => "6591.3"
  | .ca6452x1 => "6452.1"
  | .ca6452x2 => "6452.2"
  | .ca6487x3 => "6487.3"
  | .ca6487x05 => "6487.05"
  | .ca6487x06 => "6487.06"
  | .ca6487x07 => "6487.07"
  | .ca6487x2 => "6487.2"
  | .ca6480 => "6480"
  | .ca6480x1 => "6480.1"
  | .ca6480x2 => "6480.2"
  | .ca6480x4 => "6480.4"
  | .ca6480x6 => "6480.6"
  | .ca6480x9 => "6480.9"
  | .ca7081 => "7081"
  | .ca7083 => "7083"
  | .ca7084 => "7084"
  | .ca7085 => "7085"
  | .ca7087 => "7087"
  | .ca7088 => "7088"
  | .ca7090 => "7090"
  | .ca7091 => "7091"
  | .ca7092 => "7092"

def Code.words : Code → List String
  -- CA:6073@RTC6073.19949032
  | .ca6073 =>
    ["(a) (1) When the board determines it is necessary for the efficient administration of this part, the board may require the operator of a swap meet, flea market, or special event as a prerequisite to renting or leasing space on the premises owned or controlled by that operator to a person desiring to engage in or conduct business as a seller, to obtain written evidence that the seller is the holder of a valid seller’s permit issued pursuant to Section 6067, or a written statement from the seller that he or she is not offering for sale any item that is taxable under this part or is otherwise not required to hold a valid seller’s permit.",
    "(2) In providing the board with documentation required by the board pursuant to paragraph (1), an operator of a swap meet, flea market, or special event may require each person desiring to engage in or conduct business as a seller at that swap meet, flea market, or special event to provide his or her driver’s license number to the operator on a form authorized by the board or under Section 6073.1.",
    "(b) At any time as the board may specify in a written notice, but in no case more than three times in a calendar year, the board may require an operator to submit to the board a list of vendors conducting business on their premises as a seller. Each listing shall be provided to the board within 30 days after the date of the board’s notice. The list shall contain the name and seller’s permit number for permitholders and the name, address, and driver’s license number for vendors who do not have seller’s permits. Records shall be retained to the same extent as all transactions involving sales or use tax liability as provided in Section 7053.",
    "(c) “Swap meet, flea market, or special event,” as used in this section, means an activity involving a series of sales sufficient in number, scope, and character to constitute a regular course of business, or any event at which two or more persons offer tangible personal property for sale or exchange and at which a fee is charged for the privilege of displaying the property for sale or exchange or at which a fee is charged to prospective buyers for admission to the area where the property is offered or displayed for sale or exchange.",
    "(d) Any operator of a swap meet, flea market, or special event who fails or refuses to comply with this section is subject to a penalty not exceeding one thousand dollars ($1,000) for each offense."]
  -- CA:6073.2@RTC6073.2.19943931
  | .ca6073x2 =>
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
  -- CA:6074@RTC6074.19961023413
  | .ca6074 =>
    ["(a) When the board determines it is necessary for the efficient administration of this part, the board may, by written notice, require any person making sales to operators of catering trucks, operated out of that person’s facility pursuant to Section 114295 of the Health and Safety Code, who resell the property in the regular course of his or her business, to obtain evidence that the operator is the holder of a valid seller’s permit issued pursuant to Section 6067.",
    "At any time as the board may specify in a written notice, but in no case more than three times in a calendar year, the board may require a person making sales to operators of catering trucks to submit to the board a listing of operators of catering trucks who purchase goods from that person. Each listing shall be provided to the board within 30 days after the date of the board’s notice, and shall include the name and seller’s permit number on file of each operator, or, for those operators who do not provide evidence of a valid seller’s permit, the operator’s name, address, and telephone number.",
    "The board may also, by written notice, require a person making sales to operators of catering trucks to promptly notify the board if a newly purchasing operator does not provide to the person, within 30 days of the date of the first purchase, evidence of a valid seller’s permit.",
    "Persons required by written notice of the board to obtain evidence, or provide a listing or notification, who fail to comply, may be subject to a penalty not to exceed five hundred dollars ($500) for each failure.",
    "(b) Persons making sales to operators of catering trucks who do not have valid seller’s permits or whose permits have been revoked shall report and pay the tax on property as if the property were sold at retail at the time of the sale. Nothing in this section shall relieve any operator of a catering truck of his or her obligations as a seller under this part.",
    "(c) If the board finds that a person’s failure to comply with this section is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty imposed by this section.",
    "Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:6075@RTC6075.19956961
  | .ca6075 =>
    ["(a) No permit shall be required of any person who engages in business in this state as a seller of feed, for any form of animal life, that is exempt from taxation pursuant to subdivision (b) of Section 6358 and who engages in no other taxable sales of tangible personal property at retail.",
    "(b) In the case of any seller of hay who is also a grower of hay, the exemption provided in subdivision (a) shall apply only to growers who are either of the following:",
    "(1) A grower who produces hay for sale only to beef cattle feedlots or dairies.",
    "(2) A grower who sells exclusively through a farmer-owned cooperative.",
    "(c) Nothing in this section shall relieve any grower of hay that is not exempt pursuant to subdivision (b) of Section 6358 from obtaining a permit."]
  -- CA:6077@RTC6077.2004183322
  | .ca6077 =>
    ["(a) Any retail florist who fails to obtain a permit before engaging in or conducting business as a seller shall, in addition to any other applicable penalty, pay a penalty of five hundred dollars ($500).",
    "(b) Every mobile retail florist shall have a copy of the permit at each sales location which shall be in the possession of a person operating at that location.",
    "(c) For purposes of this section, the following terms have the following meanings:",
    "(1) “Retail florist” means any person selling any flowers, potted ornamental plants, floral arrangements, floral bouquets, wreaths, or any similar products at retail. “Retail florist” does not include any flower or ornamental plant grower who sells his or her own products.",
    "(2) “Mobile retail florist” means any retail florist who does not sell from a structure or retail shop, including, but not limited to, a florist who sells from a vehicle, pushcart, wagon, or other portable method, or who sells at a swap meet, flea market, or similar transient location."]
  -- CA:6358@RTC6358.19992891
  | .ca6358 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of:",
    "(a) Any form of animal life the products of which ordinarily constitute food for human consumption.",
    "(b) Feed for any form of animal life the products of which ordinarily constitute food for human consumption or are to be sold in the regular course of business.",
    "(c) Seeds and plants the products of which ordinarily constitute food for human consumption or are to be sold in the regular course of business.",
    "(d) Fertilizer to be applied to land the products of which are to be used as food for human consumption or are to be sold in the regular course of business.",
    "(e) On or after January 1, 1997, drugs or medicines, including oxygen, the primary purpose of which is the prevention or control of disease, that are administered to animal life the products of which ordinarily constitute food for human consumption."]
  -- CA:6358.1@RTC6358.1.19862541
  | .ca6358x1 =>
    ["(a) There are exempted from taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of either of the following:",
    "(1) Organic products grown expressly for fuel purposes.",
    "(2) Waste byproducts from agricultural or forest products operations, municipal refuse, or manufacturing which are used in an industrial facility as a fuel source in lieu of the use of either oil, natural gas, or coal.",
    "(b) In addition to subdivision (a), the exemption under this section shall include the use of still gas produced in the refining process from purchased crude oil."]
  -- CA:6358.5@RTC6358.5.20117279
  | .ca6358x5 =>
    ["(a) (1) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, any racehorse breeding stock.",
    "(2) For purposes of this section “racehorse breeding stock” means a horse that is capable of reproduction and for which the purchaser states that it is the purchaser’s sole intent to use the horse for breeding purposes.",
    "(b) (1) Notwithstanding any provision of the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by this section does not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of those laws.",
    "(2) The exemption established by this section does not apply with respect to any tax levied pursuant to either Section 6051.2 or 6201.2, or pursuant to Section 35 of Article XIII of the California Constitution.",
    "(c) The exemption provided by this section shall be effective starting September 1, 2001."]
  -- CA:6094@RTC6094.198013521
  | .ca6094 =>
    ["(a) If a purchaser who gives a resale certificate makes any use of the property other than retention, demonstration, or display while holding it for sale in the regular course of business, the use shall be taxable to the purchaser under Chapter 3 (commencing with Section 6201) of this part as of the time the property is first used by him, and, except as provided in subdivisions (b), (c), and (d) of this section, the sales price of the property to him shall be the measure of the tax.",
    "(b) If such use is limited to the loan of the property to customers as an accommodation while awaiting delivery of property purchased or leased from the lender or while property is being repaired for customers by the lender, the measure of the tax is the fair rental value of the property for the duration of each loan so made.",
    "(c) If the property is used frequently for purposes of demonstration or display while holding it for sale in the regular course of business and is used partly for other purposes, the measure of the tax is the fair rental value of the property for the period of such other use or uses.",
    "(d) If the property is mobile transportation equipment as defined in Section 6023, and the use is limited to leasing the equipment, the purchaser may elect to pay his use tax measured by the fair rental value, if the election is made on or before the due date of a return for the period in which the equipment is first leased. The election must be made by reporting tax measured by the fair rental value on the return for that period, or in such other manner as the board may prescribe. Tax must thereafter be paid with the return for each reporting period, measured by the fair rental value, whether the equipment is within or without the state. The election may not be revoked with respect to the equipment as to which it is made.",
    "(e) As used in subdivision (d), the term “fair rental value” means the rentals required by the purchaser under the lease except where the board determines that such rentals are nominal. The term shall not include any reimbursement payments made by the lessee to the purchaser for such use tax."]
  -- CA:6094.5@RTC6094.5.198414905
  | .ca6094x5 =>
    ["Except as provided in Sections 6012.8 and 6012.9:",
    "(a) Any person, including any officer or employee of a corporation, who gives a resale certificate for property which he or she knows at the time of purchase is not to be resold by him or her or the corporation in the regular course of business for the purpose of evading payment to the seller of the amount of the tax applicable to the transaction is guilty of a misdemeanor punishable as provided in Section 7153.",
    "(b) Any person, including any officer or employee of a corporation, who gives a resale certificate for property which he or she knows at the time of purchase is not to be resold by him or her or the corporation in the regular course of business is liable to the state for the amount of tax that would be due if he or she had not given such resale certificate. In addition to the tax, the person shall be liable to the state for a penalty of 10 percent of the tax or five hundred dollars ($500) whichever is greater, for each purchase made for personal gain or to evade the payment of taxes."]
  -- CA:6243.1@RTC6243.1.19791161
  | .ca6243x1 =>
    ["Notwithstanding any other provision of law, any person, other than a person exempt from payment of use tax in accordance with Section 6352, who leases mobile transportation equipment and who cannot otherwise properly issue a resale certificate may issue such a certificate for the limited purpose of reporting his use tax liability based on fair rental value as provided in subdivision (d) of Section 6094 and subdivision (d) of Section 6244.",
    "With respect to matters arising out of mergers or acquisitions, the provisions of this section shall apply to any matters pending before the board on the effective date of this section."]
  -- CA:6244@RTC6244.198013522
  | .ca6244 =>
    ["(a) If a purchaser who gives a resale certificate or purchases property for the purpose of reselling it makes any storage or use of the property other than retention, demonstration, or display while holding it for sale in the regular course of business, the storage or use is taxable as of the time the property is first so stored or used.",
    "(b) If such use is limited to the loan of the property to customers as an accommodation while awaiting delivery of property purchased or leased from the lender or while property is being repaired for customers by the lender, the measure of the tax is the fair rental value of the property for the duration of each loan so made.",
    "(c) If the property is used frequently for purposes of demonstration or display while holding it for sale in the regular course of business and is used partly for other purposes, the measure of the tax is the fair rental value of the property for the period of such other use or uses.",
    "(d) If the property is mobile transportation equipment as defined in Section 6023, and the use is limited to leasing the equipment, the purchaser may elect to pay his use tax measured by the fair rental value, if the election is made on or before the due date of a return for the period in which the equipment is first leased. The election must be made by reporting tax measured by the fair rental value on the return for that period, or in such other manner as the board may prescribe. Tax must thereafter be paid with the return for each reporting period, measured by the fair rental value, whether the equipment is within or without the state. The election may not be revoked with respect to the equipment as to which it is made.",
    "(e) As used in subdivision (d), the term “fair rental value” means the rentals required by the purchaser under the lease except where the board determines that such rentals are nominal. The term shall not include any reimbursement payments made by the lessee to the purchaser for such use tax."]
  -- CA:6247@RTC6247.202610361
  | .ca6247 =>
    ["(a) On and after the effective date of this section, it shall be presumed that tangible personal property delivered outside this state to a purchaser known by the retailer to be a resident of this state, as defined in Section 6248, was purchased from a retailer for storage, use, or other consumption in this state and stored, used, or otherwise consumed in this state.",
    "(b) This presumption may be controverted by a written statement, signed by the purchaser or their authorized representative, and retained by the vendor, that the property was purchased for use at a designated point or points outside this state. This presumption may also be controverted by other evidence satisfactory to the California Department of Tax and Fee Administration that the property was not purchased for storage, use, or other consumption in this state."]
  -- CA:6248@RTC6248.202610362
  | .ca6248 =>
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
  -- CA:6055@RTC6055.2024349
  | .ca6055v2024349 =>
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
  | .ca6055v20243410 =>
    ["(a) A retailer is relieved from liability for sales tax that became due and payable, insofar as the measure of the tax is represented by accounts that have been found to be worthless and charged off for income tax purposes by the retailer or, if the retailer is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A retailer that has previously paid the tax may, under rules and regulations prescribed by the department, take as a deduction the amount found worthless and charged off by the retailer. If these accounts are thereafter in whole or in part collected by the retailer, the amount collected shall be included in the first return filed after the collection and the tax shall be paid with the return.",
    "(b) This section shall become operative on January 1, 2028."]
  -- CA:6203.5@RTC6203.5.20243411
  | .ca6203x5v20243411 =>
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
  | .ca6203x5v20243412 =>
    ["(a) A retailer is relieved from liability to collect use tax that became due and payable, insofar as the measure of the tax is represented by accounts that have been found to be worthless and charged off for income tax purposes by the retailer or, if the retailer is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A retailer that has previously paid the amount of the tax may, under rules and regulations prescribed by the department, take as a deduction the amount found worthless and charged off by the retailer. If these accounts are thereafter in whole or in part collected by the retailer, the amount collected shall be included in the first return filed after the collection and the amount of the tax shall be paid with the return.",
    "(b) This section shall become operative on January 1, 2028."]
  -- CA:6150@RTC6150.20107257
  | .ca6150 =>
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
  | .ca6151 =>
    ["(a) Beginning on the date for which the federal Centers for Medicare and Medicaid Services approves implementation of the state plan amendment described in subdivision (c) of Section 12306.6 of the Welfare and Institutions Code, but no earlier than January 1, 2012, for the privilege of selling support services at retail, the sales tax is hereby extended to all providers at the rate, as described in subdivision (b), of the gross receipts of any provider from the sale of all support services sold at retail in this state.",
    "(b) The rate extended by subdivision (a) is the rate, as may be amended from time to time, imposed by Article 1 (commencing with Section 6051) plus the rate imposed by Section 35 of Article XIII of the California Constitution for the privilege of selling tangible personal property at retail in this state.",
    "(c) Notwithstanding the implementation date of this article as provided for in subdivision (a), no tax shall be collected pursuant to this article prior to the receipt of approval by the federal Centers for Medicare and Medicaid Services of the implementation of Section 12306.6 of the Welfare and Institutions Code."]
  -- CA:6170@RTC6170.20107257
  | .ca6170 =>
    ["(a) (1) This article shall become operative only if federal Medicaid approval sought by the Director of Health Care Services pursuant to paragraph (1) of subdivision (c) of Section 12306.6 of the Welfare and Institutions Code is granted.",
    "(2) If approval is granted as described in paragraph (1), within 10 days of that approval the Director of Health Care Services shall notify the State Board of Equalization, and the fiscal and appropriate policy committees of the Legislature, of the approval pursuant to paragraph (3) of subdivision (c) of Section 12306.6 of the Welfare and Institutions Code.",
    "(b) The Department of Finance shall notify the board, within 10 days of the final decision, of a final decision by the California Supreme Court or any California Court of Appeal that the revenues collected pursuant to this article that are deposited in the Personal Care IHSS Quality Assurance Revenue Fund are “General Fund revenues which may be appropriated pursuant to Article XIII B” or “General Fund proceeds of taxes appropriated pursuant to Article XIII B” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution, without regard to the validity of this section. This article shall become inoperative on the first day of the next calendar quarter following 30 days after the date of that final decision."]
  -- CA:6359@RTC6359.20266801
  | .ca6359 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, food products for human consumption.",
    "(b) For the purposes of this section, “food products” includes all of the following:",
    "(1) Cereals and cereal products, oleomargarine, meat and meat products, fish and fish products, eggs and egg products, vegetables and vegetable products, fruit and fruit products, spices and salt, sugar and sugar products, candy, gum, confectionery, coffee and coffee substitutes, tea, and cocoa and cocoa products.",
    "(2) Milk and milk products, milkshakes, malted milks, and any other similar type beverages that are composed at least in part of milk or a milk product and that require the use of milk or a milk product in their preparation.",
    "(3) All fruit juices, vegetable juices, and other beverages, whether liquid or frozen, including bottled water, but excluding spirituous, malt, or vinous liquors or carbonated beverages.",
    "(4) (A) Infant formula, as defined in Section 114094.5 of the Health and Safety Code.",
    "(B) This paragraph does not constitute a change in, but is declaratory of, existing law.",
    "(c) For purposes of this section, “food products” does not include any of the following:",
    "(1) Medicines, including medicinal cannabis or medicinal cannabis products, as defined in Division 10 (commencing with Section 26000) of the Business and Professions Code, and preparations in liquid, powdered, granular, tablet, capsule, lozenge, and pill form sold as dietary supplements or adjuncts.",
    "(2) Cannabis, as defined in Section 11018 of the Health and Safety Code, and cannabis products, as defined in Section 11018.1 of the Health and Safety Code.",
    "(3) This addition of this subdivision does not constitute a change in, but is declaratory of, existing law.",
    "(d) None of the exemptions in this section apply to any of the following:",
    "(1) When the food products are served as meals on or off the premises of the retailer.",
    "(2) When the food products are furnished, prepared, or served for consumption at tables, chairs, or counters or from trays, glasses, dishes, or other tableware whether provided by the retailer or by a person with whom the retailer contracts to furnish, prepare, or serve food products to others.",
    "(3) When the food products are ordinarily sold for immediate consumption on or near a location at which parking facilities are provided primarily for the use of patrons in consuming the products purchased at the location, even though those products are sold on a “take out” or “to go” order and are actually packaged or wrapped and taken from the premises of the retailer.",
    "(4) When the food products are sold for consumption within a place, the entrance to which is subject to an admission charge, except for national and state parks and monuments, marinas, campgrounds, and recreational vehicle parks.",
    "(5) When the food products are sold through a vending machine.",
    "(6) When the food products sold are furnished in a form suitable for consumption on the seller’s premises, and both of the following apply:",
    "(A) Over 80 percent of the seller’s gross receipts are from the sale of food products.",
    "(B) Over 80 percent of the seller’s retail sales of food products are sales subject to tax pursuant to paragraph (1), (2), (3), or (7).",
    "(7) When the food products are sold as hot prepared food products.",
    "(e) “Hot prepared food products,” for the purposes of paragraph (7) of subdivision (d), include a combination of hot and cold food items or components where a single price has been established for the combination and the food products are sold in combination, such as a hot meal, a hot specialty dish or serving, a hot sandwich, or a hot pizza, including any cold components or side items. Paragraph (7) of subdivision (d) does not apply to a sale for a separate price of bakery goods or beverages (other than bouillon, consommé, or soup), or where the food product is purchased cold or frozen; “hot prepared food products” means those products, items, or components that have been prepared for sale in a heated condition and that are sold at any temperature that is higher than the air temperature of the room or place where they are sold.",
    "(f) Notwithstanding paragraph (6) of subdivision (d), if the seller elects to separately account for sales of food products specified in subdivision (b), then the gross receipts from the sale of those food products shall be exempt under subdivision (a), provided that the separate accounting is fully documented in the seller’s records. However, if the seller’s records do not reflect the separate accounting of the gross receipts from sales of nontaxable food products, the seller’s election under this subdivision shall be revoked."]
  -- CA:6363@RTC6363.197117415
  | .ca6363 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, meals and food products for human consumption furnished or served to the students of a school by public or private schools, school districts, student organizations, parent-teacher associations, and any blind person (as defined in Section 19153 of the Welfare and Institutions Code) operating a restaurant or vending stand in an educational institution under Article 5 (commencing with Section 19625) of Chapter 6 of Part 2 of Division 10 of the Welfare and Institutions Code. The term “food products” as used in this section has the meaning ascribed to it in Section 6359.",
    "The exemption provided by this section shall not apply when the meals or food products are sold for consumption within a place, the entrance to which is subject to an admission charge, except for national and state parks and monuments."]
  -- CA:6363.5@RTC6363.5.19761079
  | .ca6363x5 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use or other consumption in this state of, meals and food products for human consumption furnished or served by any religious organization at a social or other gathering conducted by it or under its auspices, if the purpose in furnishing or serving the meals and food products is to obtain revenue for the functions and activities of the organization and the revenue obtained from furnishing or serving the meals and food products is actually used in carrying on such functions and activities.",
    "For the purposes of this section, “religious organization” means any organization the property of which is exempt from taxation pursuant to subdivision (f) of Section 3 of Article XIII of the State Constitution."]
  -- CA:6363.6@RTC6363.6.199591154
  | .ca6363x6 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, meals and food products for human consumption furnished or served to and consumed by residents or patients of the following:",
    "(a) A health facility, as defined in Section 1250 of the Health and Safety Code, that holds the license required pursuant to Section 1253, or is exempt from the license requirement pursuant to subdivision (a) of Section 1270, or is operated by the United States.",
    "(b) A community care facility, as defined in Section 1502 of the Health and Safety Code, that holds the license required by Section 1508, or is a residential facility selected by a licensee pursuant to Section 1506 and exclusively used for the reception and care of persons placed by the licensee, or is exempt from the license requirement pursuant to subdivision (f) of Section 1505, or is operated by the United States.",
    "(c) A residential care facility for the elderly, as defined in Section 1569.2 of the Health and Safety Code, that holds the license required by Section 1569.10 of the Health and Safety Code or is exempt from the license requirements pursuant to Section 1569.145 of the Health and Safety Code, or is operated by the United States.",
    "(d) Any house or institution supplying board and room for a flat monthly rate and serving as a principal residence exclusively for persons 62 years of age or older, and any housing that primarily serves older persons and that is financed by state or federal programs.",
    "(e) An alcoholism recovery facility, as defined in Section 11834.02 of the Health and Safety Code, that holds the license required by Section 11834.30 of the Health and Safety Code. This subdivision shall apply to meals served by the facility on or after January 1, 1985.",
    "(f) A drug abuse recovery or treatment facility, as defined in Section 11834.02 of the Health and Safety Code, that holds the license required by Section 11834.30 of the Health and Safety Code."]
  -- CA:6359.8@RTC6359.8.19946241
  | .ca6359x8 =>
    ["When fruits or vegetables are shipped or transported in intrastate, interstate, or foreign commerce by common carriers, contract carriers, or proprietary carriers, as an incident to the exemption provided for in Section 6359, there are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state of, all of the following:",
    "(a) Carbon dioxide used or employed in packing and shipping or transporting fruits or vegetables for human consumption, when those fruits or vegetables are not sold to the ultimate consumer in a package that contains the carbon dioxide.",
    "(b) Any nonreturnable materials containing the carbon dioxide atmosphere."]
  -- CA:6364@RTC6364.19997582
  | .ca6364 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of and the storage, use, or other consumption in this state of:",
    "(a) Nonreturnable containers when sold without the contents to persons who place the contents in the container and sell the contents together with the container.",
    "(b) Containers when sold with the contents if the sales price of the contents is not required to be included in the measure of the taxes imposed by this part.",
    "(c) Returnable containers when sold with the contents in connection with a retail sale of the contents or when resold for refilling.",
    "(d) Containers, when sold or leased without the contents to persons who place food products for human consumption in the container for shipment, provided the food products will be sold, whether in the same container or not, and whether the food products are remanufactured or repackaged prior to sale.",
    "(e) For purposes of this section, “returnable containers” means containers of a kind customarily returned by the buyer of the contents for reuse. All other containers are “nonreturnable containers.”"]
  -- CA:6373@RTC6373.201122717
  | .ca6373 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of tangible personal property the gross receipts of which are received in the form of CalFresh benefits acquired by the purchaser pursuant to the federal Food and Nutrition Act of 2008 (Chapter 51 (commencing with Section 2011) of Title 7 of the United States Code), including subsequent amendments thereto.",
    "(b) When the gross receipts from a sale of tangible personal property are received partly in the form of cash and partly in the form of CalFresh benefits, the amount of the CalFresh benefits shall be attributed first to gross receipts which would have been subject to the taxes imposed by this part if payment were not received in the form of CalFresh benefits.",
    "(c) A retailer shall not add to the sale price of tangible personal property any amount designated as sales tax, use tax, or sales tax reimbursement when the sale is exempt pursuant to this section.",
    "(d) In lieu of separately accounting for gross receipts which are exempt pursuant to this section and taking a deduction on sales tax returns for the exact amount of those gross receipts, the board may provide, for the efficient administration of this part, an alternative method that retailers may use to compute the allowable deduction for the total amount of CalFresh benefits redeemed during the period for which the return is filed, provided that method results in a deduction the amount of which is at least equal to 2 percent of the total amount of CalFresh benefits redeemed.",
    "(e) This section is repealed on the first day of the first calendar month immediately following the effective date of any federal act which repeals those provisions which prohibit the state from participating in the federal Supplemental Nutrition Assistance Program if sales taxes are imposed within the state on purchases made with CalFresh benefits."]
  -- CA:6361@RTC6361.19901161
  | .ca6361 =>
    ["(a) Any organization listed or described in subdivision (b) is a consumer and shall not be considered a retailer within the provisions of this part, of food products, nonalcoholic beverages, or other tangible personal property made or produced by members of the organization provided, however, that the organization’s sales are made on an irregular or intermittent basis, and that the organization’s profits from those sales are used exclusively in furtherance of the purposes of the organization.",
    "(b) For purposes of this section, “organization” includes any of the following:",
    "(1) Any nonprofit organization which meets all of the following conditions:",
    "(A) The organization qualifies for tax-exempt status under Section 501(c) of the Internal Revenue Code.",
    "(B) The organization’s primary purpose is to provide a supervised program of competitive sports for youth, or to promote good citizenship in youth.",
    "(C) The organization does not discriminate on the basis of race, sex, nationality, or religion.",
    "(2) (A) Any youth group sponsored by or affiliated with a qualified educational institution, including, but not limited to, any student activity club, athletic group, or musical group.",
    "(B) For purposes of this section, “qualified educational institution” means any of the following:",
    "(i) Any public elementary, secondary, or vocational-technical school providing education for kindergarten, grades 1 to 12, inclusive, and college undergraduate programs, or any part thereof, operated by state or local government.",
    "(ii) Any nonprofit private educational institution providing education for kindergarten, grades 1 to 12, inclusive, and college undergraduate programs, or any part thereof, that meets the requirements of the State Department of Education for a school. “Private educational institution” means any entity providing education which satisfies the requirements of state and local laws pertaining to private educational institutions in effect on January 1, 1990, and which does not discriminate on the basis of race, sex, nationality, or religion.",
    "(3) Little League, Bobby Sox, Boy Scouts, Cub Scouts, Girl Scouts, Campfire, Inc., Young Men’s Christian Association, Young Women’s Christian Association, Future Farmers of America, Future Homemakers of America, 4-H Clubs, Distributive Education Clubs of America, Future Business Leaders of America, Vocational Industrial Clubs of America, Collegiate Young Farmers, Boys’ Clubs, Girls’ Clubs, Special Olympics, Inc., American Youth Soccer Organization, California Youth Soccer Association, North, California Youth Soccer Association, South, and Pop Warner football.",
    "(c) For purposes of this section, “irregular or intermittent” means associated directly with a particular event, such as fairs, galas, parades, scout-a-ramas, games, and similar activities. That term includes refreshment stands or booths that are utilized at scheduled events of organized leagues, but does not include storefront or mobile retail outlets which ordinarily require local business licenses."]
  -- CA:6361.1@RTC6361.1.2004183323
  | .ca6361x1 =>
    ["(a) Any qualified organization is a consumer of, and shall not be considered a retailer of, tangible personal property if all of the following conditions are met:",
    "(1) The tangible personal property is of a handcrafted or artistic nature and is designed, created, or made by either individuals with developmental disabilities or children with severe emotional disturbances who are members of, or receive services from, the qualified organization.",
    "(2) The price of each item of tangible personal property sold does not exceed twenty dollars ($20).",
    "(3) The qualified organization’s sales are made on an irregular or intermittent basis.",
    "(4) The qualified organization’s profits from the sales are used exclusively in furtherance of the purposes of the organization.",
    "(b) For purposes of this section, “qualified organization” means any organization that meets all of the following conditions:",
    "(1) The organization is exempt from taxation pursuant to paragraph (3) of subsection (c) of Section 501 of Title 26 of the United States Code.",
    "(2) The primary purpose of the organization is to provide services to either individuals with developmental disabilities or children with severe emotional disturbances.",
    "(3) The organization does not discriminate on the basis of race, sex, nationality, or religion."]
  -- CA:6370@RTC6370.198712131
  | .ca6370 =>
    ["(a) This section applies to each of the following:",
    "(1) Nonprofit parent-teacher associations chartered by the California Congress of Parents, Teachers, and Students, Incorporated, and equivalent organizations performing the same type of service for public or private schools and authorized to operate within the school by the governing authority of the school.",
    "(2) Nonprofit parent cooperative nursery schools.",
    "(3) Nonprofit associations commonly called The Friends of the Library, and equivalent organizations performing auxiliary services to any library district, municipal library, or county library in the state, which are authorized to operate within the library by the governing authority of the library.",
    "(b) An organization described in subdivision (a) is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, tangible personal property which it sells, if the profits are used exclusively in furtherance of the purposes of the organization.",
    "(c) This section shall not be applicable to the state or any of its political subdivisions."]
  -- CA:6370.5@RTC6370.5.198211681
  | .ca6370x5 =>
    ["(a) This section applies to nonprofit associations and equivalent organizations performing auxiliary services to any city or county museum in the state, which are authorized to operate within the museum by the governing authority of the museum and have held an annual rummage sale for at least five consecutive years immediately preceding the sale referred to in subdivision (b).",
    "(b) An organization described in subdivision (a) is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, tangible personal property which it sells at an annual rummage sale; provided, the profits are used exclusively in furtherance of the purposes of the organization.",
    "(c) This section shall not be applicable to the state or any of its political subdivisions."]
  -- CA:6359.2@RTC6359.2.198810293
  | .ca6359x2 =>
    ["(a) Except as otherwise provided in Sections 6359.4, 6359.45, 6363, and 6370, for the year beginning on January 1, 1988, and ending on December 31, 1988, 77 percent of the gross receipts of any retailer from the sale at retail of food products shall be subject to the tax imposed by Section 6051, when those food products are actually sold through a vending machine.",
    "(b) Except as otherwise provided in Sections 6359.4, 6359.45, 6363, and 6370, for the year beginning on January 1, 1989, and ending on December 31, 1989, 55 percent of the gross receipts of any retailer from the sale at retail of food products shall be subject to the tax imposed by Section 6051, when those food products are actually sold through a vending machine.",
    "(c) Except as otherwise provided in Sections 6359.4, 6359.45, 6363, and 6370, for the year beginning on January 1, 1990, and thereafter, 33 percent of the gross receipts of any retailer from the sale at retail of food products shall be subject to the tax imposed by Section 6051, when those food products are actually sold through a vending machine.",
    "(d) (1) The Legislature finds that 33 percent represents the statewide average of food products sold through vending machines which are subject to the tax imposed under this part. Therefore, the Legislature establishes this average as the measure of the tax with respect to vending machine sales to simplify tax auditing procedures and to provide for uniformity in the taxation of gross receipts derived from the sale of food products through vending machines.",
    "(2) The Legislature also finds that due to fiscal constraints, it is necessary to phase in the partial exemption for sales made through vending machines in the 1988 and 1989 calendar years.",
    "(e) For purposes of this section, “food products” includes hot coffee, hot tea, and hot chocolate, when those hot beverages are actually sold through a vending machine for a separate price. “Food products” does not include other hot prepared food products, as defined in Section 6359."]
  -- CA:6359.4@RTC6359.4.19932572
  | .ca6359x4 =>
    ["(a) Any vending machine operator is a consumer of, and shall not be considered a retailer of, food products which sell at retail for fifteen cents ($0.15) or less and which are actually sold through a vending machine.",
    "(b) Notwithstanding subdivision (a), any vending machine operator is a consumer of, and shall not be considered a retailer of, food products, other than beverages or hot prepared food products, which are sold through a coin-operated bulk vending machine if the amount of each sale is twenty-five cents ($0.25) or less. For purposes of this subdivision, “bulk vending machine” means a vending machine containing unsorted food products, other than beverages or hot prepared food products which, upon insertion of a coin, dispenses those food products, including candy and confectionery, in approximately equal portions, at random, and without selection by the customer."]
  -- CA:6359.45@RTC6359.45.198414681
  | .ca6359x45 =>
    ["(a) Any vending machine operator which is a nonprofit, charitable, or educational organization is a consumer of, and shall not be considered a retailer of, tangible personal property which sells at retail for fifteen cents ($0.15) or less and which is actually sold through a vending machine.",
    "(b) Any library district, municipal library, or county library and any vendor making sales pursuant to a contract with a library district, municipal library, or county library is a consumer of, and shall not be considered a retailer of, photocopies which it sells at retail and which are actually sold through a coin-operated copy machine located at a library facility."]
  -- CA:6363.3@RTC6363.3.20187411
  | .ca6363x3 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, used pieces of clothing, household items, or other retail items sold by thrift stores operated by a nonprofit organization if the purpose of that thrift store is to obtain revenue for the funding of medical, hospice, or social services to chronically ill individuals, and at least 75 percent of the net income derived from operations of the thrift store are actually expended for the purpose of providing medical, hospice, or social services to the chronically ill.",
    "(b) For purposes of this section, “nonprofit organization” means an organization that provides medical, hospice, or social services to individuals with a chronic, life-threatening illness, as defined in subdivision (c) of Section 1568.01 of the Health and Safety Code, and is exempt from taxation under Section 23701d.",
    "(c) This section shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:6363.4@RTC6363.4.20222251
  | .ca6363x4 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, tangible personal property sold by a thrift store located on a military installation and operated by a designated entity that, in partnership with the United States Department of Defense, provides financial, educational, and other assistance to members of the Armed Forces of the United States, eligible family members, and survivors that are in need.",
    "(b) For purposes of this section, “designated entity” means a military welfare society described in Section 1033 of Chapter 53 of Part II of Subtitle A of Title 10 of the United States Code."]
  -- CA:6375.5@RTC6375.5.20073172
  | .ca6375x5 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, new children’s clothing that is sold to a nonprofit organization for its distribution without charge to elementary schoolchildren.",
    "(b) For purposes of this section, “nonprofit organization” means an organization that meets all of the following requirements:",
    "(1) Is organized and operated for charitable purposes.",
    "(2) Has exempt status under Section 23701d.",
    "(3) Is engaged in the relief of poverty and distress.",
    "(4) Distributes new children’s clothing principally as a matter of assistance to recipients in distressed financial conditions.",
    "(c) This section shall become operative on January 1, 2014."]
  -- CA:6365@RTC6365.20062811
  | .ca6365 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use or other consumption in this state of, original works of art, which are:",
    "(1) Purchased by this state or any city, county, city and county, or other local governmental entity;",
    "(2) Purchased by any nonprofit organization operating any public museum for, and pursuant to contract with, any such governmental entity;",
    "(3) Purchased by any nonprofit organization which has qualified for exemption pursuant to Section 23701d for one or more museums regularly open to the public not less than 20 hours per week for not less than 35 weeks of the calendar year and operated by the purchaser of such art or operated by another nonprofit organization which has qualified for exemption pursuant to Section 23701d;",
    "(4) Purchased for donation and actually donated by delivery by the retailer pursuant to the instructions of the buyer to any such governmental entity, or nonprofit organization, and evidenced by a written transfer of title from the buyer to such governmental entity or nonprofitorganization; or",
    "(5) Leased from one nonprofit organization to another nonprofit organization for 35 years or more, if both the lessor and lessee are nonprofit organizations as defined in either paragraph (2) or (3).",
    "(b) The exemption provided by this section shall apply only to works of art purchased to become part of the permanent collection of any of the following:",
    "(1) A museum.",
    "(2) A nonprofit corporation which has qualified for exemption pursuant to Section 23701d; regularly loans not less than 85 percent of the value of its collection of works of art to one or more museums; and is required by its articles of incorporation to loan its works of art and is otherwise prohibited by its articles from making any private use of its works of art; provided, that the work of art for which the exemption is claimed pursuant to this section shall actually be placed on display at one or more museums in California for not less than 24 months during the three-year period commencing from the date of purchase.",
    "(3) Any city, county, city and county, or other local governmental entity and this state which purchases, commissions, or leases from any such governmental entity public art for display to the public in buildings, parks, plazas, or other public places. These areas shall be open to the public not less than 20 hours per week for not less than 35 weeks of the calendar year.",
    "(c) For purposes of this section, “work of art” means a work of visual art, including, but not limited to, a drawing, painting, mural, fresco, sculpture, mosaic, film, or photograph, a work of calligraphy, a work of graphic art (including, but not limited to, an etching, lithograph, offset print, silk screen, or a work of graphic art of like nature), crafts (including, but not limited to, crafts in clay, textile, fiber, wood, metal, plastic, glass, costume, dress, clothing, personal adornment, and like materials), or mixed media (including, but not limited to, a collage, assemblage, or any combination of the foregoing art media).",
    "(d) For purposes of this section, a “museum” shall only include:",
    "(1) A museum which has a significant portion of its space open to the public without charge;",
    "(2) A museum open to the public without charge for not less than six hours during any month the museum is open to the public; or",
    "(3) A museum which is open to a segment of the student or adult population without charge.",
    "(e) For the purposes of this section, “permanent collection” as it applies to leases of original works of art, means a collection with a lease term of 35 years or more.",
    "(f) Any public entity or nonprofit organization claiming an exemption pursuant to this section shall maintain records, in such forms as prescribed by the board, sufficient to substantiate its claim. Such records shall include, but not be limited to, the date of purchase, the purchase price, the date the property was first brought into this state, and the dates and locations the work of art was on display at a museum."]
  -- CA:6366.3@RTC6366.3.198712662
  | .ca6366x3 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use or other consumption in this state of tangible personal property purchased by the state or any local government entity as part of a public art collection which shall be considered a museum pursuant to paragraph (4) of subdivision (d) or a nonprofit museum regularly open to the public which is operated by or for a local or state government entity, or operated by a nonprofit organization which has qualified for exemption pursuant to Section 23701d, provided:",
    "(1) The property is purchased to replace property which has been physically destroyed by fire, flood, earthquake, or other calamity;",
    "(2) The property is purchased and used exclusively for display purposes within such museum; and",
    "(3) The property is purchased within three years from the date the calamity occurred.",
    "(b) The aggregate amount of the exemption provided by this section shall not exceed the value of the property destroyed on the date the calamity occurred.",
    "(c) The exemption provided by this section extends only to items which have value as museum pieces and does not extend to display cases, shelving, lamps, lighting fixtures, or other items of tangible personal property utilized in the operation of a museum.",
    "(d) For purposes of this section, a “museum” shall only include:",
    "(1) A museum which has a significant portion of its space open to the public without charge; or",
    "(2) A museum open to the public without charge for not less than six hours during any month the museum is open to the public; or",
    "(3) A museum which is open to a segment of the student or adult population without charge; or",
    "(4) A public art collection if that art work is on display in a space which is open to the public without charge."]
  -- CA:6366.4@RTC6366.4.2017561226
  | .ca6366x4 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, tangible personal property purchased by a nonprofit museum regularly open to the public that is operated by or for a local or state government entity, or operated by a nonprofit organization which has qualified for exemption pursuant to Section 23701d, provided the property is purchased and used exclusively for display purposes within the museum.",
    "(b) The exemption provided by this section extends only to items that have value as museum pieces and does not extend to display cases, shelving, lamps, lighting fixtures, or other items of tangible personal property utilized in the operation of a museum. However, the exemption does include sprung instant structures used as temporary exhibit housing.",
    "(c) For purposes of this section, a “museum” includes only any of the following:",
    "(1) A museum that has a significant portion of its space open to the public without charge.",
    "(2) A museum open to the public without charge for not less than six hours during any month the museum is open to the public.",
    "(3) A museum that is open to a segment of the student or adult population without charge.",
    "(d) This section applies only to the San Diego Air & Space Museum and the California Science Center."]
  -- CA:6404@RTC6404.1983143215
  | .ca6404 =>
    ["(a) The loan by any retailer of any tangible personal property to any school district for an educational program conducted by the district is exempt from the use tax.",
    "(b) The loan by any retailer of any motor vehicle to the University of California or to the California State University for the exclusive use in an approved driver education teacher preparation certification program conducted by the university or the state university is exempt from the use tax.",
    "(c) The loan by any retailer of a motor vehicle to be used exclusively for driver training in an accredited private or parochial secondary school in a driver education and training program approved by the State Department of Education as a regularly conducted course of study is exempt from the use tax.",
    "(d) The loan by any retailer of any motor vehicle to a veterans hospital or such other nonprofit facility or institution to provide instruction in the operation of specially equipped motor vehicles to disabled veterans is exempt from the use tax.",
    "(e) If the retailer makes any other use of the property except retention, demonstration, or display while holding it for sale in the regular course of business, the use is taxable to the retailer under Chapter 3 (commencing with Section 6201) as of the time the property is first so used, and the sales price of the property to the retailer is the measure of the tax."]
  -- CA:6362.4@RTC6362.4.20262315
  | .ca6362x4 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale or lease of, and the storage, use, or other consumption in this state of, the right to reproduce or copy a digital product in order for copies of the digital product to be distributed for consideration to third parties, even if a copy of the digital product is transferred concurrently with the granting of that right. Any tangible storage media on which the digital product is transferred is merely incidental.",
    "(b) This section shall become operative on January 1, 2027."]
  -- CA:6362.5@RTC6362.5.19829511
  | .ca6362x5 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale or lease of, and the storage, use, or other consumption in this state of, master tapes or master records embodying sound, except amounts subject to the taxes imposed by other provisions of this part paid by a customer in connection with the customer’s production of master tapes or master records to a recording studio for the tangible elements of such master records or master tapes.",
    "(b) For purposes of this section:",
    "(1) “Master tapes or master records embodying sound” means tapes, records, and other devices utilized by the recording industry in making recordings embodying sound.",
    "(2) “Amounts paid for the furnishing of the tangible elements” shall not include any amounts paid for the copyrightable, artistic or intangible elements of such master tapes or master records, whether designated as royalties or otherwise including, but not limited to, services rendered in producing, fabricating, processing, or imprinting tangible personal property or any other services or production expenses in connection therewith which may otherwise be construed as constituting “sale” under Section 6006.",
    "(3) “Recording studio” is a place where, by means of mechanical or electronic devices, voices, music, or other sounds are transmitted to tapes, records, or other devices capable of reproducing sound."]
  -- CA:6362.7@RTC6362.7.19929031
  | .ca6362x7 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state, of tangible personal property which becomes an ingredient or component part of any newspaper or periodical that is distributed without charge and regularly issued at average intervals not exceeding three months, and any such newspaper or periodical.",
    "(b) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state, of tangible personal property which becomes an ingredient or a component part of any periodical regularly issued at average intervals not exceeding three months, and any such periodical, that is sold by subscription and delivered by mail or common carrier.",
    "(c) For purposes of this section, “periodical” means any publication that appears at stated intervals at least four times per year, but not more than 60 times per year, each issue of which contains news or information of general interest to the public, or to some particular organization or group of persons. Each issue must bear a relationship to prior or subsequent issues with respect to continuity of literary character or similarity of subject matter, and there must be some connection between the different issues of the series in the nature of the articles appearing in them. Each issue must be sufficiently similar in style and format to make it evident that it is one of a series. The term does not include printed sales messages, shopping guides, or other publications of which the advertising portion, including product publicity, exceeds 90 percent of the printed area of the entire issue in more than one-half of the issues during any 12-month period."]
  -- CA:6362.8@RTC6362.8.19929033
  | .ca6362x8 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state, of tangible personal property that becomes an ingredient or component part of any newspaper or periodical regularly issued at average intervals not exceeding three months, or any such newspaper or periodical.",
    "(b) This section shall apply only with respect to any of the following:",
    "(1) Any newspaper or periodical that is published or purchased by an organization that qualifies for tax-exempt status under Section 501(c)(3) of the Internal Revenue Code and is distributed to the members of the organization in consideration of payment of the organization’s membership fee, or to the organization’s contributors.",
    "(2) Any newspaper or periodical that is published by an organization that qualifies for tax-exempt status under Section 501(c)(3) of the Internal Revenue Code and does not receive revenue from, or accept, any commercial advertising.",
    "(3) Any newspaper or periodical distributed by a nonprofit organization for which both of the following apply:",
    "(A) Distribution is to any member of the nonprofit organization in consideration, in whole or in part, of payment of the organization’s membership fee.",
    "(B) The amount paid or incurred by the nonprofit organization for the cost of printing the newspaper or periodical is less than 10 percent of the membership fee attributable to the period for which the newspaper or periodical is distributed."]
  -- CA:6372@RTC6372.20262316
  | .ca6372 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption of, a digital product purchased solely for use outside of this state or in interstate or foreign commerce.",
    "(b) (1) The burden of proving that the exemption created by this section applies is on the seller who makes the sale of a digital product, unless the seller takes from the purchaser a certificate to the effect that the property is purchased solely for use outside of this state or in interstate or foreign commerce in the form and manner prescribed by the department.",
    "(2) The certificate described by this subdivision relieves the person selling the digital product from the duty of paying sales tax and collecting the use tax only if taken in good faith.",
    "(c) If a purchaser certifies in writing to a seller that a purchase of a digital product is exempted by this section and uses the digital product in this state, the purchaser shall be liable for payment of sales tax as if the purchaser were a retailer making a retail sale of the property at the time of that use, and the cost of the property to the purchaser shall be deemed the gross receipts from that retail sale.",
    "(d) (1) A purchaser that purchases a digital product for use in this state and a digital product solely for use outside of this state or in interstate or foreign commerce in the same transaction may issue an exemption certificate under this section for the purchase of any of those digital products eligible for the exemption and report and pay use tax on any of those digital products used in this state.",
    "(2) A purchaser that issues an exemption certificate described in paragraph (1) shall report and pay use tax in a manner that reflects the use tax due on any of those digital products used in this state.",
    "(e) (1) The department may set forth, authorize, or require alternative methods to calculate the sales or use tax due in this state that fairly reflects the sales or use tax due on any digital product sold or purchased for use in this state, including on licenses of digital products concurrently available for use in multiple locations.",
    "(2) If an alternative method set forth, authorized, or required by the department pursuant to paragraph (1) is used to calculate the sales or use tax due, Section 6406 shall not apply.",
    "(3) The department may prescribe any forms or exemption certificates, as necessary to administer this subdivision.",
    "(f) The exemption created by this section does not apply to a sale or purchase of a digital product transferred on tangible storage media.",
    "(g) This section shall become operative on January 1, 2027."]
  -- CA:6372.1@RTC6372.1.20262317
  | .ca6372x1 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption of, a digital product that represents a service provided in electronic form in which both of the following apply:",
    "(1) The service primarily involves the application of human effort by the service provider.",
    "(2) The human effort described in paragraph (1) originated after the customer requested the service.",
    "(b) The exemption provided by this section does not apply to the sale or purchase of the right to use the provider’s computer software running on a cloud infrastructure or the right to access that software from various client devices through either a thin client interface, including a web browser, or a program interface.",
    "(c) This section shall become operative on January 1, 2027."]
  -- CA:6379.8@RTC6379.8.19934981
  | .ca6379x8 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, mailing lists, if the contract regarding that mailing list restricts the purchaser to a single use of the mailing list.",
    "(b) For purposes of this section, “mailing list” means a written or printed list, series, set, group, or aggregation of names and addresses of, and occasionally, other information concerning persons, including, but not limited to, potential customers or donors, that is intended for use in circulating material by mail. A mailing list may be in the form of a manuscript list, directory, Cheshire tape, Dick tape, gummed labels, index cards, or other similar means of communication. “Mailing list” also includes a magnetic tape or similar device used to produce written or printed names and addresses by electronic or mechanical means."]
  -- CA:6406@RTC6406.196924
  | .ca6406v196924 =>
    ["A credit shall be allowed against, but shall not exceed, the taxes imposed on any person by Chapter 3 (commencing with Section 6201) of this part, by any ordinance enacted pursuant to Part 1.5 (commencing with Section 7200), by any ordinance enacted pursuant to Part 1.6 (commencing with Section 7251), and by any ordinance enacted pursuant to Article 2 (commencing with Section 37021) of Part 17 of this division by reason of the storage, use, or other consumption of tangible personal property in this state to the extent that the person has paid a retail sales or use tax, or reimbursement therefor, imposed with respect to that property by any other state, political subdivision thereof, or the District of Columbia prior to the storage, use, or other consumption of that property in this state. The credit shall be apportioned to the taxes against which it is allowed in proportion to the amounts of those taxes.",
    "A credit, otherwise permitted by the foregoing provisions of this section, shall not be allowed against taxes which are measured by periodic payments made under a lease, to the extent that the taxes imposed by any other state, political subdivision thereof, or the District of Columbia were also measured by periodic payments made under a lease for a period prior to the storage, use, or other consumption of the property in this state."]
  -- CA:6406@RTC6406.20262318
  | .ca6406v20262318 =>
    ["(a) A credit shall be allowed against, but shall not exceed, the taxes imposed on any person by Chapter 3 (commencing with Section 6201) of this part, by any ordinance enacted pursuant to Part 1.5 (commencing with Section 7200), and by any ordinance enacted pursuant to Part 1.6 (commencing with Section 7251) by reason of the storage, use, or other consumption of tangible personal property in this state to the extent that the person has paid a retail sales or use tax, or reimbursement therefor, imposed with respect to that property by any other state, political subdivision thereof, or the District of Columbia prior to the storage, use, or other consumption of that property in this state. The credit shall be apportioned to the taxes against which it is allowed in proportion to the amounts of those taxes.",
    "(b) A credit shall be allowed against, but shall not exceed, the total sales taxes imposed on any retailer by Chapter 2 (commencing with Section 6051) of this part, by any ordinance enacted pursuant to Part 1.5 (commencing with Section 7200), and by any ordinance enacted pursuant to Part 1.6 (commencing with Section 7251) with respect to a retail sale in this state of a digital product transferred electronically or accessed remotely to the extent that the retailer has paid a retail sales tax imposed with respect to that digital product by any other state, political subdivision thereof, or the District of Columbia at the time of sale.",
    "(c) A credit allowed by this section shall not be allowed against taxes that are measured by periodic payments made under a lease, to the extent that the taxes imposed by any other state, political subdivision thereof, or the District of Columbia were also measured by periodic payments made under a lease for a period before the storage, use, or other consumption of the property in this state.",
    "(d) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6363.10@RTC6363.10.2021823
  | .ca6363x10 =>
    ["(a) On and after January 1, 2020, there are exempted from the taxes imposed by this part the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, menstrual hygiene products.",
    "(b) For purposes of this section, “menstrual hygiene products” shall only include the following:",
    "(1) Tampons.",
    "(2) Sanitary napkins primarily designed and labeled for menstrual hygiene use.",
    "(3) Menstrual sponges.",
    "(4) Menstrual cups."]
  -- CA:6364.5@RTC6364.5.19977731
  | .ca6364x5 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, any container used to collect or store human whole blood, plasma, blood products, or blood derivatives that are exempt from taxation pursuant to Section 33, including, but not limited to, blood collection units and blood pack units.",
    "(b) For purposes of this section, “blood collection units” and “blood pack units” include all items that form an integral, interconnected package that, when sold to plasmapheresis centers and blood banks, are used to collect blood or blood components, which are then sold together with the bags and tubing in which they are contained. Blood pack units consist of a plastic bag or bags, tubing, and a needle. Blood collection units are either a manual system that includes a needle, multiple bags, a bag containing saline solution, tubing, filters, grommets, and a pooling bag or an automated system that consists of a needle, a bag of anticoagulant, tubing, a plastic bowl containing a stainless steel centrifuge and a pooling bag. Blood collection units and blood pack units also include plastic bags and tubing sold to plasmapheresis centers when those centers use them to collect blood plasma or platelets and then sell the plasma or platelets together with the bags and tubing in which they are contained."]
  -- CA:6369@RTC6369.20017061
  | .ca6369 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, medicines:",
    "(1) Prescribed for the treatment of a human being by a person authorized to prescribe the medicines, and dispensed on prescription filled by a registered pharmacist in accordance with law.",
    "(2) Furnished by a licensed physician and surgeon, dentist, or podiatrist to his or her own patient for treatment of the patient.",
    "(3) Furnished by a health facility for treatment of any person pursuant to the order of a licensed physician and surgeon, dentist, or podiatrist.",
    "(4) Sold to a licensed physician and surgeon, podiatrist, dentist, or health facility for the treatment of a human being.",
    "(5) Sold to this state or any political subdivision or municipal corporation thereof, for use in the treatment of a human being; or furnished for the treatment of a human being by a medical facility or clinic maintained by this state or any political subdivision or municipal corporation thereof.",
    "(6) Furnished without charge by a pharmaceutical manufacturer or distributor to a licensed physician, surgeon, dentist, podiatrist, or health facility for the treatment of a human being, or furnished by a pharmaceutical manufacturer or distributor without charge to an institution of higher education for instruction or research, provided that the exemption provided in this paragraph is limited to medicines of a type that can be dispensed only (A) for the treatment of a human being and (B) pursuant to prescriptions issued by persons authorized to prescribe medicines. The exemption provided in this paragraph shall include the materials used to package, and the constituent elements and ingredients used to produce, the medicines described in this paragraph and is intended to preclude any imposition of tax pursuant to Section 6094 or 6095 with respect to those materials, elements, and ingredients.",
    "(b) “Medicines” as used in this section, means any substance or preparation intended for use by external or internal application to the human body in the diagnosis, cure, mitigation, treatment, or prevention of disease and commonly recognized as a substance or preparation intended for that use. However, “medicines” does not include any of the following:",
    "(1) Any auditory, prosthetic, ophthalmic, or ocular device or appliance.",
    "(2) Articles that are in the nature of splints, bandages, pads, compresses, supports, dressings, instruments, apparatus, contrivances, appliances, devices, or other mechanical, electronic, optical, or physical equipment or article or the component parts and accessories thereof.",
    "(3) Any alcoholic beverage the manufacture, sale, purchase, possession, or transportation of which is licensed and regulated by the Alcoholic Beverage Control Act (Division 9 (commencing with Section 23000) of the Business and Professions Code).",
    "(c) Notwithstanding subdivision (b), “medicines” as used in this section means and includes any of the following:",
    "(1) Sutures, whether or not permanently implanted.",
    "(2) Bone screws, bone pins, pacemakers, and other articles, other than dentures, permanently implanted in the human body to assist the functioning of any natural organ, artery, vein, or limb and which remain or dissolve in the body.",
    "(3) (A) Orthotic devices, other than orthodontic devices, designed to be worn on the person of the user as a brace, support, or correction for the body structure, and replacement parts for these devices. However, orthopedic shoes and supportive devices for the foot are not exempt unless they are custom-made biomechanical foot orthoses or are an integral part of a leg brace or artificial leg.",
    "(B) For purposes of this paragraph, “custom-made biomechanical foot orthoses” means an individually prescribed foot orthosis which is custom fabricated over a neutral or near neutral subtalar joint with a pronated midtarsal joint position positive plaster model of the patient’s foot, which model, when the cast is modified to support the osseous position of the forefoot in relationship to the rearfoot, embodies the angular osseous relationships of the anterior and posterior portions of the foot.",
    "(4) Prosthetic devices, and replacement parts for those devices, designed to be worn on or in the person of the user to replace or assist the functioning of a natural part of the human body, other than auditory, ophthalmic, and ocular devices or appliances, and other than dentures, removable or fixed bridges, crowns, caps, inlays, artificial teeth, and other dental prosthetic materials and devices.",
    "(5) Artificial limbs and eyes, or their replacement parts, for human beings.",
    "(6) Programmable drug infusion devices to be worn on or implanted in the human body.",
    "(d) “Health facility” as used in this section has the meaning ascribed to it in Section 1250 of the Health and Safety Code, and also includes any “clinic” as defined in Section 1200 of the Health and Safety Code.",
    "(e) Insulin and insulin syringes furnished by a registered pharmacist to a person for treatment of diabetes as directed by a physician shall be deemed to be dispensed on prescription within the meaning of this section.",
    "(f) Orthotic and prosthetic devices, and replacement parts for these devices, furnished pursuant to the written order of a physician or podiatrist, shall be deemed to be dispensed on prescription within the meaning of paragraph (1) of subdivision (a), whether or not the devices are furnished by a registered pharmacist.",
    "(g) Mammary prostheses, and any appliances and related supplies necessary as the result of any surgical procedure by which an artificial opening is created in the human body for the elimination of natural waste, shall be deemed to be dispensed on prescription within the meaning of this section."]
  -- CA:6369.4@RTC6369.4.20193171
  | .ca6369x4 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale, and the storage, use, or other consumption, in this state of items and materials when used to modify a vehicle for physically handicapped persons.",
    "(b) In the case of the sale of a modified vehicle described in subdivision (a) to a disabled person who is eligible to be issued a distinguishing license plate or placard for parking purposes pursuant to Section 22511.5 of the Vehicle Code, there are exempted from the taxes imposed by this part the gross receipts from the sale, and the storage, use, or other consumption attributable to that portion of the vehicle which has been modified for physically handicapped persons.",
    "(c) For purposes of this section, on and after July 1, 2020, and before July 1, 2030, “physically handicapped persons” shall include eligible persons with a severe burn injury, as those terms are defined in Section 3901(1) of Title 38 of the United States Code."]
  -- CA:6369.6@RTC6369.6.20225612
  | .ca6369x6 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, medicinal cannabis or medicinal cannabis products as those terms are defined in Division 10 (commencing with Section 26000) of the Business and Professions Code when a person with an identification card or primary caregiver furnishes the seller with both their card issued under Section 11362.71 of the Health and Safety Code and a valid government-issued identification card.",
    "(b) For purposes of this section, “person with an identification card” and “primary caregiver” have the same meanings as those terms are defined in Section 11362.7 of the Health and Safety Code."]
  -- CA:6370.2@RTC6370.2.20238331
  | .ca6370x2 =>
    ["(a) On and after April 1, 2024, and before April 1, 2029, there are exempted from the taxes imposed by this part the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, all of the following:",
    "(1) Breast pumps.",
    "(2) Breast pump collection and storage supplies.",
    "(3) Breast pump kits.",
    "(4) Breast pads.",
    "(b) For purposes of this section, all of the following definitions shall apply:",
    "(1) (A) “Breast pump” means an electrically or manually controlled pump device designed and marketed to be used to express milk from a human breast during lactation.",
    "(B) “Breast pump” includes the electrically or manually controlled pump device and any battery, alternating current (AC) adapter, or other power supply unit packaged and sold with the pump device at the time of sale to power the pump device.",
    "(2) (A) “Breast pump collection and storage supplies” means tangible personal property designed or marketed to be used in conjunction with a breast pump to collect milk expressed from a human breast and store collected milk until it is ready for consumption, including, but is not limited to, all of the following:",
    "(i) Breast shields and breast shield connectors.",
    "(ii) Breast pump tubes and tubing adapters.",
    "(iii) Breast pump valves and membranes.",
    "(iv) Backflow protectors and backflow protector adaptors.",
    "(v) Bottle and bottle caps specific to the operation of the breast pump.",
    "(vi) Breast milk storage bags.",
    "(vii) Other items that may be useful to initiate, support, or sustain breastfeeding using a breast pump during lactation, that may be sold separately, but are generally sold as part of a breast pump kit.",
    "(B) “Breast pump collection and storage supplies” does not include the following items if not sold as part of a breast pump kit prepackaged by the breast pump manufacturer or distributor:",
    "(i) Bottles and bottle caps not specific to the operation of the breast pump.",
    "(ii) Breast pump travel bags and other similar carrying accessories, including ice packs, labels, and other similar products.",
    "(iii) Breast pump cleaning supplies.",
    "(iv) Nursing bras, bra pads, breast shells, and other similar products.",
    "(v) Creams, ointments, and other similar products that relieve breastfeeding-related symptoms or conditions of the breasts or nipples.",
    "(3) “Breast pump kit” means a kit that contains a breast pump and one or more of the following items:",
    "(A) Breast pump collection and storage supplies.",
    "(B) Other tangible personal property that may be useful to initiate, support, or sustain breastfeeding using a breast pump during lactation, so long as the other tangible personal property sold with the breast pump kit at the time of the sale are less than 10 percent of the total sales price of the breast pump kit.",
    "(c) For purposes of complying with Section 41, the Legislature finds and declares the following:",
    "(1) The specific goals, purposes, and objectives of this act are:",
    "(A) To promote public health by increasing the affordability of, and expanding access to, breast pumps and related supplies.",
    "(B) To ease the financial burden placed on families who rely on breast pumps to feed their children.",
    "(C) To create parity in taxation between formula and breast pump equipment.",
    "(D) To incentivize optimal breastfeeding for the entirety of time recommended by experts.",
    "(2) (A) To measure the goals set forth in paragraph (1), the Legislative Analyst’s Office shall review the effectiveness of the exemption and may request information for this purpose from the California Department of Tax and Fee Administration and any other relevant state government entity.",
    "(B) On or before July 1, 2027, the Legislative Analyst’s Office shall submit a report, in compliance with Section 9795 of the Government Code, of the review completed pursuant to subparagraph (A) to the Assembly Committee on Revenue and Taxation and the Senate Governance and Finance Committee. The report shall include, but is not limited to, both of the following:",
    "(i) A recommendation on whether the exemption should be modified, extended, or allowed to become inoperative.",
    "(ii) An assessment on whether more targeted approaches to providing families in need with adequate access to breast pumps and related supplies are available.",
    "(d) This section shall remain in effect only until April 1, 2029, and as of that date is repealed."]
  -- CA:6371@RTC6371.1993881
  | .ca6371 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption of, medical identification tags furnished by an organization which is exempted from taxes under Section 23701.",
    "(b) For purposes of this section, “medical identification tags” includes any tag worn by a person for the purpose of alerting other persons that the wearer of the tag has a medical disability or allergic reaction to certain treatments."]
  -- CA:6414@RTC6414.20249201
  | .ca6414 =>
    ["(a) The storage, use, or other consumption in this state of medicinal cannabis or medicinal cannabis product shall be exempt from the use tax in either of the following circumstances:",
    "(1) The medicinal cannabis or medicinal cannabis product is donated by a cannabis retailer licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code to a medicinal cannabis patient.",
    "(2) The medicinal cannabis or medicinal cannabis product is donated by a person licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code to a cannabis retailer for subsequent donation to a medicinal cannabis patient.",
    "(b) (1) The exemption specified in subdivision (a) shall apply only if the cannabis retailer certifies in writing to the licensee that donates the medicinal cannabis or medicinal cannabis product, in such a form as the department may prescribe, that the medicinal cannabis and medicinal cannabis product will be used in a manner and for a purpose specified in subdivision (a). The licensee that donates the medicinal cannabis or medicinal cannabis product shall keep a copy of the certification for no less than seven years. The certification in writing shall relieve the licensee that donates the medicinal cannabis or medicinal cannabis product of liability for use tax only if it is taken in good faith.",
    "(2) If a licensee uses the donated medicinal cannabis or medicinal cannabis product in some manner or for some purpose other than those specified in subdivision (a), the licensee shall be liable for the payment of use tax, the measure of tax to the licensee shall be deemed that licensee’s purchase price for similar product, and the licensee shall be subject to having their license suspended by the Department of Cannabis Control pursuant to Section 26031 of the Business and Professions Code.",
    "(c) “Medicinal cannabis” and “medicinal cannabis product” shall have the same meaning as those terms are defined in Section 26001 of the Business and Professions Code.",
    "(d) “Cannabis retailer” shall have the same meaning as that term is defined in Section 34010.",
    "(e) “Medicinal cannabis patient” shall mean a qualified patient, as defined in Section 11362.7 of the Health and Safety Code, who possesses a physician’s recommendation that complies with Article 25 (commencing with Section 2525) of Chapter 5 of Division 2 of the Business and Professions Code, or a qualified patient or primary caregiver for a qualified patient issued a valid identification card pursuant to Section 11362.71 of the Health and Safety Code.",
    "(f) This section shall remain in effect only until January 1, 2030, and as of that date is repealed."]
  -- CA:6369.7@RTC6369.7.202143213
  | .ca6369x7 =>
    ["(a) On and after January 1, 2019, and before January 1, 2025, there are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, building materials and supplies purchased by a qualified person for use by that qualified person in the construction of a qualified facility.",
    "(b) For the purposes of this section, the following definitions apply:",
    "(1) (A) “Building materials and supplies” includes any machinery, equipment, materials, accessories, appliances, contrivances, furniture, fixtures, and all technical equipment or other tangible personal property of any other nature or description that meet all of the following:",
    "(i) Are necessary to construct and equip a qualified facility.",
    "(ii) Become part of the completed facility.",
    "(iii) Are transferred to the United States Department of Defense or the United States Department of Veterans Affairs as a gift described in paragraph (3).",
    "(B) “Building materials and supplies” shall not include any tools or construction equipment other than those specified in subparagraph (A) that a qualified person uses in construction activities, specifically including construction of a qualified facility.",
    "(2) “Qualified facility” means either of the following:",
    "(A) A medical facility, or a temporary residential facility for families of patients receiving care, including either or both inpatient and outpatient care, at a medical facility, located on a United States military base in California.",
    "(B) A United States Department of Veterans Affairs medical center, or a temporary residential facility for families of patients receiving care at or as part of a United States Department of Veterans Affairs medical center, located in California.",
    "(3) “Qualified nonprofit organization” means an organization exempt from taxation pursuant to Section 501(c)(3) of the Internal Revenue Code that constructs a qualified facility as a gift to the United States Department of Defense pursuant to Section 2601 of Title 10 of the United States Code or the United States Department of Veterans Affairs pursuant to Section 8301 of Title 38 of the United States Code.",
    "(4) “Qualified person” means either or both of the following:",
    "(A) A qualified nonprofit organization.",
    "(B) A contractor, subcontractor, or builder working under contract with a qualified nonprofit organization to construct a qualified facility.",
    "(c) The exemption provided by this section shall only apply to sales and purchases that occur after the date the United States Department of Defense or the United States Department of Veterans Affairs accepts the offer of the qualified nonprofit organization to construct the qualified facility and on or before the date the United States Department of Defense or the United States Department of Veterans Affairs accepts the qualified facility.",
    "(d) (1) An exemption shall not be allowed under this section with respect to sales by, or purchases from, a retailer engaged in business in this state or from a retailer that is authorized by the California Department of Tax and Fee Administration, under the rules and regulations as it may prescribe, to collect the tax and that is, for the purposes of this part relating to the use tax, regarded as a retailer engaged in business in this state, unless the purchaser furnishes the retailer with an exemption certificate completed in accordance with any instructions or regulations as the California Department of Tax and Fee Administration may prescribe and the retailer retains a copy of the exemption certificate in its records and furnishes the copy of the exemption certificate to the California Department of Tax and Fee Administration upon request.",
    "(2) If a purchaser furnishes the retailer with a copy of an exemption certificate pursuant to paragraph (1), but uses building materials and supplies purchased with the exemption certificate in a manner not qualifying for the exemption, the purchaser is liable for payment of sales tax, with applicable interest, as if the purchaser were a retailer making a retail sale of the building materials and supplies at the time the property is so used, and the cost of the building materials and supplies to the purchaser shall be deemed the gross receipts from that retail sale."]
  -- CA:6421@RTC6421.19896544
  | .ca6421 =>
    ["(a) If a purchaser certifies in writing to a seller that the property purchased will be used in a manner or for a purpose entitling the seller to regard the gross receipts from the sale as exempted by this chapter from the computation of the amount of the sales tax, and uses the property in some other manner or for some other purpose, the purchaser shall be liable for payment of sales tax as if he were a retailer making a retail sale of the property at the time of such use, and the cost of the property to him shall be deemed the gross receipts from such retail sale. The certificate shall relieve the seller from liability for the sales tax only if it is taken in good faith.",
    "(b) For purposes of this section, “use” is the same as defined in Section 6009 without the exclusion defined in Section 6009.1."]
  -- CA:6423@RTC6423.19896545
  | .ca6423 =>
    ["(a) A purchaser certifying under subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 that he or she is entitled to either a direct refund or credit against his or her income tax for the federal excise tax paid shall do so in a form prescribed by the board.",
    "(b) If the purchaser provides the certificate referred to in subdivision (a) and uses the fuel in a manner that does not entitle the purchaser to a direct refund or credit against his or her income tax for the federal excise tax paid or if the purchaser does not receive such a refund or credit, the purchaser shall be liable for sales or use tax measured by the amount of federal excise tax paid to the extent the seller has not remitted sales or use tax measured by that amount. The certificate shall relieve the seller from liability for any sales or use tax due only if it is taken in good faith.",
    "(c) Any person, including any officer or employee of a corporation, who certifies under subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 that he or she is entitled to either a direct refund or credit against his or her income tax for the federal excise tax paid on fuel when that person knows at the time of purchase that he or she shall not be entitled to the refund or credit is liable to the state for the amount of sales or use tax that would be due if he or she had not so certified. In addition to the tax, interest, and other penalties, the person shall be liable to the state for a penalty of 10 percent of the tax or five hundred dollars ($500), whichever is greater, for purchases made for personal gain or to evade payment of taxes.",
    "(d) Any person, including any officer or employee of a corporation, who, for the purpose of evading payment to the seller of a portion of the tax applicable to the transaction, certifies under subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 that he or she is entitled to either a direct refund or credit against his or her income tax for the federal excise tax paid on fuel when that person knows at the time of purchase that he or she is not entitled to such a refund or credit is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6366@RTC6366.20009232
  | .ca6366 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, the following:",
    "(1) Aircraft sold to any person using the aircraft as a common carrier of persons or property under authority of the laws of this state, of the United States, or of any foreign government, or sold to any foreign government for use by that government outside of this state, or sold to any person who is not a resident of this state and who will not use that aircraft in this state otherwise than in the removal of the aircraft from this state.",
    "(2) (A) A ground control station sold to any foreign government for use by that government outside of this state or sold to any person who is not a resident of this state and who will not use that ground control station in this state otherwise than in the removal of the ground control station from this state.",
    "(B) A “ground control station” means a portable facility used to operate aircraft in the air without a pilot on board. The term includes controls, video equipment, computers, generators, and communications equipment, sold as an integral part of the station, and antennas used to control the aircraft. The term does not include trucks, tractor-trailers, or other devices solely used to transport the station.",
    "(3) Tangible personal property that is purchased on or after October 1, 1996, and becomes a component part of any aircraft described in paragraph (1), as a result of the maintenance, repair, overhaul, or improvement of that aircraft in compliance with Federal Aviation Administration requirements, and any charges made for labor and services rendered with respect to that maintenance, repair, overhaul, or improvement.",
    "(b) With respect to aircraft sold on or after January 1, 1997, it shall be presumed that a person is not engaged in business as a common carrier if the person’s yearly gross receipts from the use of the aircraft as a common carrier do not exceed 20 percent of the purchase cost of the aircraft to him or her, or fifty thousand dollars ($50,000), whichever is less. This presumption may be rebutted by contrary evidence satisfactory to the board showing that the person is engaged in business as a common carrier.",
    "In no event shall “gross receipts” include compensation by the person or related parties for use of the aircraft as a common carrier."]
  -- CA:6366.1@RTC6366.1.20009233
  | .ca6366x1 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale of and the storage, use, or other consumption in this state of aircraft which are leased, or are sold to persons for the purpose of leasing, to lessees using such aircraft as common carriers of persons or property under authority of the laws of this state, of the United States or any foreign government, or to any foreign government as lessees for use by such government outside the state, or to persons as lessees who are not residents of this state and who will not use such aircraft in this state otherwise than in the removal of such aircraft from this state.",
    "(b) There are exempted from the taxes imposed by this part, the gross receipts from the sale of and the storage, use, or other consumption in this state of tangible personal property sold to an aircraft manufacturer and incorporated into aircraft to be leased by the manufacturer under conditions set forth in subdivision (a) of this section.",
    "(c) With respect to aircraft leased, or sold for the purpose of leasing, on or after January 1, 1997, it shall be presumed that the aircraft is not regularly used in the business of transporting for hire property or persons if the lessor’s yearly gross receipts from the lease of that aircraft to persons using the aircraft as common carriers of property or persons do not exceed 20 percent of the cost of the aircraft to the lessor, or fifty thousand dollars ($50,000), whichever is less. This presumption may be rebutted by contrary evidence satisfactory to the board showing that the aircraft is regularly used as a common carrier of property or persons.",
    "In no event shall “gross receipts” include compensation by the lessor or related parties for use of the aircraft as a common carrier."]
  -- CA:6368@RTC6368.19912363.5
  | .ca6368 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of watercraft and any sales of tangible personal property becoming a component part of that watercraft in the course of constructing, repairing, cleaning, altering, or improving the same, and charges made for labor and services rendered in respect to that constructing, repairing, cleaning, altering, or improving, if any of the following conditions are met:",
    "(1) The watercraft is for use in interstate or foreign commerce involving the transportation of property or persons for hire.",
    "(2) The watercraft is for use in commercial deep sea fishing operations outside the territorial waters of this state by persons who are regularly engaged in commercial deep sea fishing.",
    "(3) The watercraft is functionally used 80 percent or more of the time in the transporting for hire of property or persons to vessels or offshore drilling platforms located outside the territorial waters of this state.",
    "(b) For purposes of this section, it shall be rebuttably presumed that a person is not regularly engaged in the business of commercial deep sea fishing if the person has gross receipts from commercial fishing operations of less than twenty thousand dollars ($20,000) a year.",
    "(c) For purposes of this section, it shall be rebuttably presumed that the watercraft is not regularly used in interstate or foreign commerce involving the transportation for hire of property or persons, if the yearly gross receipts of the person using that watercraft in the transportation of property or persons do not exceed 10 percent of the cost of that watercraft to him or her, or twenty-five thousand dollars ($25,000), whichever is less."]
  -- CA:6368.1@RTC6368.1.19912364
  | .ca6368x1 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale of and the storage, use, or other consumption in this state of watercraft which are leased, or are sold to persons for the purpose of leasing, and any sales of tangible personal property becoming a component part of such watercraft in the course of constructing, repairing, cleaning, altering, or improving the same, and charges made for labor and services rendered in respect to such constructing, repairing, cleaning, altering, or improving, if any of the following conditions are met:",
    "(1) The lessee uses the watercraft in interstate and foreign commerce involving the transportation of property or persons for hire.",
    "(2) The watercraft is for use in commercial deep sea fishing operations outside the territorial waters of this state by persons who are regularly engaged in commercial deep sea fishing.",
    "(3) The lessee functionally uses the watercraft 80 percent or more of the time in the transporting for hire of property or persons to vessels or offshore drilling platforms located outside the territorial waters of this state.",
    "(b) For purposes of this section, it shall be rebuttably presumed that a person is not regularly engaged in the business of commercial deep sea fishing if the person has gross receipts from commercial fishing operations of less than twenty thousand dollars ($20,000) a year.",
    "(c) For purposes of this section, it shall be rebuttably presumed that the watercraft is not regularly used in the business of transporting for hire property or persons, if the yearly gross receipts of the lessor from the lease of that watercraft to persons using that watercraft in the transportation of property or persons do not exceed 10 percent of the cost of that watercraft to the lessor, or twenty-five thousand dollars ($25,000), whichever is less."]
  -- CA:6368.2@RTC6368.2.20223755
  | .ca6368x2 =>
    ["(a) On or after January 1, 2023, there are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, a qualified motor vehicle sold to a qualified buyer.",
    "(b) For purposes of this section, all of the following definitions apply:",
    "(1) “Qualified motor vehicle” means a vehicle for which a grant letter is awarded to the qualified buyer under the Clean Cars 4 All Program established by Section 44124.5 of the Health and Safety Code.",
    "(2) “Qualified buyer” means an individual to whom an award letter or other approval documentation was issued by any entity implementing the Clean Cars 4 All Program indicating that their application was approved for a grant under the Clean Cars 4 All Program.",
    "(c) (1) Notwithstanding any provision of the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by this section does not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of those laws.",
    "(2) Notwithstanding subdivision (a), the exemption established by this section shall not apply with respect to any tax levied pursuant to Section 6051.2 or 6201.2, pursuant to Section 35 of Article XIII of the California Constitution, or any tax levied pursuant to Section 6051 or 6201 that is deposited in the State Treasury to the credit of the Local Revenue Fund 2011 pursuant to Section 6051.15 or 6201.15.",
    "(d) For the purposes of complying with Section 41, the Legislature finds and declares all of the following:",
    "(1) The specific goal, purpose, and objective that the exemption will achieve is to increase the number of low-income California drivers participating in the Clean Cars 4 All Program and to encourage those drivers to scrap their older, high-polluting car and replace it with a zero- or near-zero emission vehicle.",
    "(2) Detailed performance indicators measure whether the exemption meets the goal, purpose, and objective described in paragraph (1) are the following:",
    "(A) The number of taxpayers exempting the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, a qualified motor vehicle sold to a qualified buyer under the Clean Cars 4 All Program pursuant to this section.",
    "(B) The total dollar amount of moneys exempted under this section.",
    "(C) The total number of qualified buyers in each tax bracket for whom a taxpayer claimed an exemption under this section.",
    "(3) On or before March 1, 2024, and annually thereafter, the California Department of Tax and Fee Administration shall analyze the performance indicators in paragraph (2) and shall report its findings, in compliance with Section 9795 of the Government Code, to the Legislature.",
    "(e) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:6366.2@RTC6366.2.19897622
  | .ca6366x2 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of any new motor vehicle sold to a purchaser who is a resident of a foreign country and who arranges for the purchase through an authorized vehicle dealer in the foreign country prior to arriving in the United States, if the following conditions are met:",
    "(1) The purchaser is issued an in-transit permit pursuant to Section 6700.1 of the Vehicle Code.",
    "(2) Prior to the expiration of the in-transit permit issued to the purchaser, the retailer ships or drives the motor vehicle to a point outside the United States by means of facilities operated by the retailer, or by delivery to a carrier, customs broker or forwarding agent for shipment to that point.",
    "(b) For purposes of this section, “carrier” means a person or firm engaged in the business of transporting for compensation tangible personal property owned by other persons, and includes both common and contract carriers. “Forwarding agent” means a person or firm engaged in the business of preparing property for shipment or arranging for its shipment."]
  -- CA:6380@RTC6380.19983237
  | .ca6380 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, qualified property for use in space flight.",
    "(b) For purposes of this section:",
    "(1) “Qualified property” means any of the following:",
    "(A) Tangible personal property that has space flight capability, including, but not limited to, an orbital space facility, space propulsion system, space vehicle, satellite, or space station of any kind, and any component thereof.",
    "(B) Tangible personal property to be placed or used aboard any facility, system, vehicle, satellite, or station described in subparagraph (A), regardless of whether that property is to be ultimately returned to this state for subsequent use, storage, or other consumption.",
    "(C) Fuel of a quality that is not adaptable for use in ordinary motor vehicles, but is produced, sold, and used exclusively for space flight.",
    "(2) “Space flight” means any flight designed for suborbital, orbital, or interplanetary travel by a space vehicle, satellite, space facility, or space station of any kind.",
    "(c) The exemption established by this section shall not be denied by reason of a failure, postponement, or cancellation of a launch of a space vehicle, satellite, space facility, or space station of any kind, or the destruction of any launch vehicle or any component thereof, but the exemption shall not apply to any material that is not intended to be launched into space."]
  -- CA:6381@RTC6381.198630815
  | .ca6381 =>
    ["There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of any tangible personal property to:",
    "(a) The United States, its unincorporated agencies and instrumentalities;",
    "(b) Any incorporated agency or instrumentality of the United States wholly owned by the United States or by a corporation wholly owned by the United States;",
    "(c) The American National Red Cross, its chapters and branches."]
  -- CA:6388@RTC6388.198312865
  | .ca6388 =>
    ["Where a new or remanufactured truck, truck tractor, semitrailer, or trailer, any of which has an unladen weight of 6,000 pounds or more, or a new or remanufactured trailer coach or a new or remanufactured auxiliary dolly, is purchased from a dealer located outside this state for use without this state and is delivered by the manufacturer or remanufacturer to the purchaser within this state, and the purchaser drives or moves the vehicle from the manufacturer’s or remanufacturer’s place of business in this state to any point outside this state within 30 days from and after the date of the delivery, there are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use or other consumption of the vehicle within the state, if the purchaser furnishes the following to the manufacturer or remanufacturer:",
    "(a) Written evidence of an out-of-state registration for the vehicle.",
    "(b) The purchaser’s affidavit attesting that he or she is not a resident of California and that he or she purchased the vehicle from a dealer at a specified location without the state for use outside this state.",
    "(c) The purchaser’s affidavit that the vehicle has been moved or driven to a point outside this state within 30 days of the date of the delivery of the vehicle to him or her."]
  -- CA:6388.5@RTC6388.5.20234271
  | .ca6388x5v20234271 =>
    ["(a) Notwithstanding Section 6388, if a new, used, or remanufactured truck or a new, used, or remanufactured trailer or semitrailer, any of which has an unladen weight of 6,000 pounds or more that has been manufactured or remanufactured outside this state is purchased for use without this state and is delivered by the manufacturer, remanufacturer, or dealer to the purchaser within this state, and the purchaser drives or moves the vehicle to any point outside this state within 30 days from and after the date of delivery, or whenever a new, used, or remanufactured truck or a new, used, or remanufactured trailer or semitrailer, any of which has an unladen weight of 6,000 pounds or more that has been manufactured or remanufactured in this state is purchased for use without this state and is delivered by the manufacturer, remanufacturer, or dealer to the purchaser within this state, and the purchaser drives or moves the vehicle to any point outside this state within 75 days from and after the date of delivery, there are exempted from the taxes imposed by this part, Part 1.5 (commencing with Section 7200), and Part 1.6 (commencing with Section 7251) the gross receipts from the sale of and the storage, use, or other consumption of the vehicle within the state, if the purchaser or the purchaser’s agent furnishes all of the following to the manufacturer, remanufacturer, or dealer:",
    "(1) (A) Written evidence of an out-of-state license and registration for the vehicle.",
    "(B) If the vehicle is subject to the permanent trailer identification plate program under Section 5014.1 of the Vehicle Code and is used exclusively in interstate or foreign commerce, or both, written evidence of the purchaser’s or lessee’s United States Department of Transportation number or Unified Carrier Registration System filing may be substituted for the written evidence described in subparagraph (A).",
    "(C) If the vehicle is registered under the International Registration Plan pursuant to Section 8052 of the Vehicle Code and is used exclusively in interstate or foreign commerce, or both, written evidence of the purchaser’s or lessee’s United States Department of Transportation number or Unified Carrier Registration System filing may be substituted for the written evidence described in subparagraph (A).",
    "(2) The purchaser’s affidavit attesting that the purchaser purchased the vehicle from a dealer at a specified location for use exclusively outside this state, or exclusively in interstate or foreign commerce, or both.",
    "(3) The purchaser’s affidavit that the vehicle has been moved or driven to a point outside this state within the appropriate period of either 30 days or 75 days of the date of the delivery of the vehicle to the purchaser.",
    "(b) For the purpose of complying with Section 41, the Legislature declares the following with respect to the extension of the exemption by this section and the application of this section to the sale of a used trailer or semitrailer:",
    "(1) (A) The goal of this section, as amended by Chapter 226 of the Statutes of 2019 and the act adding this subdivision, is to bring, and continue to bring, parity to the law regulating interstate commerce and to allow commercial trucks to meet the same requirements as commercial trailers that are purchased in the state for use either entirely outside the state or strictly in interstate commerce.",
    "(B) The goal of this section, as amended by the act adding this subdivision, is also to bring parity to the law with respect to used trailers and semitrailers.",
    "(2) The goal of this policy is to increase sales of commercial trucks and used trailers and semitrailers that have an unladen weight of 6,000 pounds or more that will be used in interstate commerce.",
    "(c) This section shall become inoperative on January 1, 2029, and as of that date is repealed."]
  -- CA:6388.5@RTC6388.5.20234272
  | .ca6388x5v20234272 =>
    ["(a) Notwithstanding Section 6388, if a new or remanufactured trailer or semitrailer with an unladen weight of 6,000 pounds or more that has been manufactured or remanufactured outside this state is purchased for use without this state and is delivered by the manufacturer, remanufacturer, or dealer to the purchaser within this state, and the purchaser drives or moves the vehicle to any point outside this state within 30 days from and after the date of delivery, or whenever a new or remanufactured trailer or semitrailer with an unladen weight of 6,000 pounds or more that has been manufactured or remanufactured in this state is purchased for use without this state and is delivered by the manufacturer, remanufacturer, or dealer to the purchaser within this state, and the purchaser drives or moves the vehicle to any point outside this state within 75 days from and after the date of delivery, there are exempted from the taxes imposed by this part, Part 1.5 (commencing with Section 7200), and Part 1.6 (commencing with Section 7251) the gross receipts from the sale of and the storage, use, or other consumption of the vehicle within the state, if the purchaser or the purchaser’s agent furnishes all of the following to the manufacturer, remanufacturer, or dealer:",
    "(1) (A) Written evidence of an out-of-state license and registration for the vehicle.",
    "(B) If the vehicle is subject to the permanent trailer identification plate program under Section 5014.1 of the Vehicle Code and is used exclusively in interstate or foreign commerce, or both, written evidence of the purchaser’s or lessee’s United States Department of Transportation number or Unified Carrier Registration System filing may be substituted for the written evidence described in subparagraph (A).",
    "(2) The purchaser’s affidavit attesting that the purchaser purchased the vehicle from a dealer at a specified location for use exclusively outside this state, or exclusively in interstate or foreign commerce, or both.",
    "(3) The purchaser’s affidavit that the vehicle has been moved or driven to a point outside this state within the appropriate period of either 30 days or 75 days of the date of the delivery of the vehicle to the purchaser.",
    "(b) This section shall become operative on January 1, 2029."]
  -- CA:6396@RTC6396.19701457
  | .ca6396 =>
    ["There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property which, pursuant to the contract of sale, is required to be shipped and is shipped to a point outside this state by the retailer by means of: (a) facilities operated by the retailer, or (b) delivery by the retailer to a carrier, customs broker or forwarding agent, whether hired by the purchaser or not, for shipment to such out-of-state point.",
    "For purposes of this section, the term “carrier” shall mean a person or firm engaged in the business of transporting for compensation tangible personal property owned by other persons, and includes both common and contract carriers. The term “forwarding agent” shall mean a person or firm engaged in the business of preparing property for shipment or arranging for its shipment."]
  -- CA:6402@RTC6402.1947854
  | .ca6402 =>
    ["The storage, use or other consumption in this State of property purchased from any unincorporated agency or instrumentality of the United States, except (a) any property reported to the Surplus Property Board of the United States, or to any agency succeeding to the functions of that board, as surplus property by any owning agency and (b) any property included in any contractor inventory, is exempted from the use tax.",
    "“Surplus property,” “owning agency,” and “contractor inventory” as used in this section have the meanings ascribed to them in that act of the Congress of the United States known as the “Surplus Property Act of 1944.”"]
  -- CA:6411@RTC6411.19965501
  | .ca6411 =>
    ["(a) The storage, use, or other consumption in this state of tangible personal property becoming a component part of any railroad equipment in the course of repairing, cleaning, altering, or improving that railroad equipment outside of this state, and charges made for labor and services rendered with respect to that repairing, cleaning, altering, or improving, are exempt from the use tax.",
    "(b) For purposes of this section, “railroad equipment” includes locomotives, freight and passenger cars, maintenance of way equipment, and any other equipment riding on flanged wheels and owned or used by a common carrier engaged in interstate or foreign commerce, or by any person for the purpose of leasing that equipment to a common carrier engaged in interstate or foreign commerce."]
  -- CA:6357.5@RTC6357.5.19929051
  | .ca6357x5 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption of, fuel and petroleum products sold to an air common carrier for immediate consumption or shipment in the conduct of its business as an air common carrier, on an international flight.",
    "(b) To qualify for the exemption, the air common carrier shall furnish to the seller an exemption certificate in writing stating the quantity of fuel and petroleum products claimed as exempt. That certificate shall bear the purchaser’s valid seller’s permit number or valid fuel exemption registration number and shall be substantially in the form prescribed by the board. Acceptance in good faith of that certificate shall relieve the seller from liability for the sales tax.",
    "(c) “Immediate consumption or shipment,” as used in this section, means that the delivery of the fuel and petroleum products by the seller is directly into an aircraft for consumption or transportation on an international flight and not for storage by the purchaser or any third party.",
    "(d) “International flight,” as used in this section, is a flight whose final destination is a point outside of the United States.",
    "(e) Any air common carrier claiming exemption under this section who is not required to hold a valid seller’s permit, shall be required to register with the board and obtain a fuel exemption registration number, and shall be required to file returns as the board may prescribe, either if the board notifies the carrier that returns must be filed or if the carrier is liable for taxes based upon consumption or transportation of fuel or petroleum products erroneously claimed as exempt under this section. A common carrier required to hold a fuel exemption registration number shall be subject to all applicable provisions of this part, Part 1.5 (commencing with Section 7200), and Part 1.6 (commencing with Section 7251).",
    "(f) An air common carrier claiming an exemption under this section upon request, shall make available to the board records, including, but not limited to, a copy of a log abstract, an air waybill, or a cargo manifest, documenting its consumption or transportation of the fuel or petroleum products on an international flight and the amount claimed as exempt. If the carrier fails to provide these records upon request, the board may revoke the carrier’s fuel exemption registration number.",
    "(g) The board may require any air common carrier claiming an exemption under this section and required to obtain a fuel exemption registration number, to place with it such security as the board may determine pursuant to Section 6701.",
    "(h) Pursuant to this section, any use of the fuel and petroleum products by the purchasing carrier, other than that incident to the delivery of the fuel and petroleum products to the carrier and the consumption or transportation of the fuel and petroleum products by the carrier on an international flight for use in the conduct of its business as a common carrier, or a failure of the carrier to document its consumption or transportation of the fuel and petroleum products on an international flight, shall subject the carrier to liability for payment of sales tax as if it were a retailer making a retail sale of the property at the time of that use or failure, and the sales price of the property to it shall be deemed to be the gross receipts from the retail sale.",
    "(i) In the event that the federal exemption provided in Section 1309 of Title 19 of the United States Code, relating to supplies for certain vessels and aircraft, is repealed, this section is repealed as of that date."]
  -- CA:6385@RTC6385.20234421
  | .ca6385v20234421 =>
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
  | .ca6385v20234422 =>
    ["(a) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property, other than fuel and petroleum products, to a common carrier, shipped by the seller via the purchasing carrier’s facilities under a bill of lading whether the freight is paid in advance, or the shipment is made freight charges collect, to a point outside this state and the property is actually transported to the out-of-state destination for use by the carrier in the conduct of its business as a common carrier.",
    "(b) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property, other than aircraft fuel and petroleum products, purchased by a foreign air carrier and transported by the foreign air carrier’s facilities to a foreign destination for use by the air carrier in the conduct of its business as a common carrier by air of persons or property. To qualify for this exemption, the foreign air carrier shall furnish to the seller a certificate in writing that the property shall be transported and used in the manner required in this subdivision. The certificate shall be substantially in the form prescribed by the department. A seller is not liable for the sales tax if the seller accepts the certificate in good faith. If the seller does not have the certificate at the time the department requests the seller to submit the certificate to the department, the seller shall be given a reasonable time to request the foreign air carrier to provide the seller with the certificate. The foreign air carrier shall maintain records in this state, such as a copy of a bill of lading, an air waybill, or cargo manifest, documenting its transportation of the tangible personal property to a foreign destination.",
    "(c) “Common carrier,” as used in this section, with respect to water transportation, shall be deemed to include any vessel engaged, for compensation, in transporting persons or property in interstate or foreign commerce.",
    "(d) “Foreign air carrier,” as used in this section, means a foreign air carrier as defined in Section 40102 of Title 49 of the United States Code.",
    "(e) Pursuant to subdivisions (a) and (b), any use of the property by the purchasing carrier, other than that incident to the delivery of the property to the carrier and the transportation of the property by the carrier to an out-of-state destination and subsequent use in the conduct of its business as a common carrier, or a failure of the carrier to document its transporting the property to an out-of-state destination, shall subject the carrier to liability for payment of sales tax as if it were a retailer making a retail sale of the property at the time of that use or failure, and the sales price of the property to it shall be deemed to be the gross receipts from the retail sale.",
    "(f) This section shall become operative on January 1, 2029."]
  -- CA:411@RTC411.1970973
  | .ca411 =>
    ["For the purposes of this article, “implement of husbandry” includes, but is not limited to, any tool, machine, equipment, appliance, device or apparatus used in the conduct of agricultural operations, except where such implements are intended for sale in the ordinary course of business.",
    "“Implement of husbandry” also includes those implements of husbandry as defined in the Vehicle Code."]
  -- CA:6353@RTC6353.20117276
  | .ca6353 =>
    ["There are exempted from the taxes imposed by this part the gross receipts derived from the sales, furnishing, or service of and the storage, use, or other consumption in this state of, all of the following:",
    "(a) Gas, electricity, and water, including steam and geothermal steam, brines, and heat, when delivered to consumers through mains, lines, or pipes.",
    "(b) (1) Liquefied petroleum gas, delivered to a qualified residence by the seller, that is sold for household use in the qualified residence, or liquefied petroleum gas that is purchased for use by a qualified person to be used in producing and harvesting agricultural products; provided, in either case, the liquefied petroleum gas is delivered into a tank with a storage capacity for liquefied petroleum gas that is equal to or greater than 30 gallons. This subdivision may not be construed to provide any exemption from any tax levied by a city, county, or city and county pursuant to Section 7284.3, or any successor to that section.",
    "(2) For purposes of this subdivision:",
    "(A) “Qualified residence” means a primary residence, not serviced by gas mains and pipes.",
    "(B) “Qualified person” means any person engaged in a line of business described in Codes 0111 to 0291, inclusive, of the Standard Industrial Classification Manual published by the United States Office of Management and Budget, 1987 Edition, and any other person that assists that person in the lines of business described in this paragraph in producing and harvesting agricultural products.",
    "(c) Water, when sold to an individual in bulk quantities of 50 gallons or more, for general household use in his or her residence if the residence is located in an area not serviced by mains, lines, or pipes.",
    "(d) Exhaust steam, waste steam, heat, or resultant energy, produced in connection with cogeneration technology, as defined in Section 25134 of the Public Resources Code.",
    "(e) The exemptions provided by subdivision (b) shall be effective starting September 1, 2001."]
  -- CA:6355@RTC6355.20235111
  | .ca6355 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale in bulk of monetized bullion, nonmonetized gold or silver bullion, and numismatic coins that are substantially equivalent to transactions in securities or commodities through a national securities or commodities exchange and the storage, use, or other consumption in this state of monetized bullion, nonmonetized gold or silver bullion, and numismatic coins so sold.",
    "(b) (1) A sale in bulk, for purposes of this section, shall be deemed to have occurred if the amount of monetized bullion, nonmonetized gold or silver bullion, and numismatic coins sold in the transaction totals, in market value, the sum of one thousand dollars ($1,000) or more, or its equivalent.",
    "(2) The department shall adjust the one-thousand-dollar ($1,000) amount specified in paragraph (1) as follows:",
    "(A) On or before September 1, 1994, and on or before each October 1 of each year thereafter, the department shall multiply the amount applicable for the current calendar year by the inflation factor adjustment determined by the Franchise Tax Board pursuant to subdivision (h) of Section 17041, the resulting amount to be the applicable amount for the succeeding calendar year. The applicable amount shall be operative as an adjustment of the amount specified in paragraph (1) only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (C).",
    "(B) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (C), the resulting applicable amount, rounded to the nearest multiple of five hundred dollars ($500), shall be operative for purposes of paragraph (1) beginning January 1 of the succeeding calendar year.",
    "(C) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least five hundred dollars ($500), the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraphs (A) and (B) as the operative adjustment to the amount specified in paragraph (1).",
    "(3) Notwithstanding paragraph (2), the following shall apply:",
    "(A) The January 1, 2023, increase in the operative threshold pursuant to paragraph (2) shall be operative July 1, 2023.",
    "(B) Beginning on or after January 1, 2024, increases in the operative threshold pursuant to paragraph (2) shall be operative the first day of the second calendar quarter beginning after the effective date of amendments incorporating the increase in the operative threshold into the department’s regulations.",
    "(c) “Monetized bullion,” for purposes of this section, means coins or other forms of money manufactured of gold, silver, or other metal and heretofore, now, or hereafter used as a medium of exchange under the laws of this state, the United States, or any foreign nation. “Monetized bullion,” for purposes of this section, also means gold medallions struck under authority of the American Arts Gold Medallion Act (Title IV of Public Law 95-630).",
    "(d) A sale of monetized bullion, nonmonetized gold or silver bullion, or numismatic coins, for purposes of this section, shall be deemed to be substantially equivalent to a transaction in securities or commodities through a national securities or commodities exchange, if the sale is by or through a person registered pursuant to the Commodity Exchange Act (7 U.S.C. Sec. 1 et seq.) or not required to be registered under the Commodity Exchange Act."]
  -- CA:6356.5@RTC6356.5.20117277
  | .ca6356x5 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage and use of, or other consumption in this state of, farm equipment and machinery, and the parts thereof, purchased for use by a qualified person to be used primarily in producing and harvesting agricultural products.",
    "(b) For purposes of this section, both of the following shall apply:",
    "(1) “Qualified person” means any person engaged in a line of business described in Codes 0111 to 0291, inclusive, of the Standard Industrial Classification Manual published by the United States Office of Management and Budget, 1987 Edition, and any other person that uses farm equipment and machinery to assist this person in the lines of business described in this paragraph in producing and harvesting agricultural products.",
    "(2) “Farm equipment and machinery” means implements of husbandry, as defined in Section 411.",
    "(c) (1) Notwithstanding any provision of the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by this section does not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of those laws.",
    "(2) Notwithstanding subdivision (a), the exemption established by this section does not apply with respect to any tax levied pursuant to Sections 6051.2 and 6201.2, or pursuant to Section 35 of Article XIII of the California Constitution.",
    "(d) The exemption provided by this section shall be effective starting September 1, 2001."]
  -- CA:6356.6@RTC6356.6.20117278
  | .ca6356x6 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage and use of, or other consumption in this state of, equipment and machinery designed primarily for off-road use in commercial timber harvesting operations, and the parts thereof, that is purchased for use by a qualified person to be used primarily in harvesting timber.",
    "(b) The State Board of Equalization may adopt emergency regulations to specify equipment and machinery exempted by this section, and may revise those regulations from time to time.",
    "(c) For purposes of this section, “qualified person” means any person engaged in commercial timber harvesting.",
    "(d) (1) Notwithstanding any provision of the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by this section does not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of those laws.",
    "(2) Notwithstanding subdivision (a), the exemption established by this section does not apply with respect to any tax levied pursuant to Section 6051.2 and 6201.2, or pursuant to Section 35 of Article XIII of the California Constitution.",
    "(e) The exemption provided by this section shall be effective starting September 1, 2001."]
  -- CA:6357.7@RTC6357.7.2011619
  | .ca6357x7 =>
    ["(a) On and after July 1, 2010, there are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, motor vehicle fuel, as defined in Section 7326.",
    "(b) (1) Notwithstanding any provision of the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by this section shall not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of those laws.",
    "(2) The exemption established by this section shall not apply with respect to any tax levied pursuant to Section 6051.2, 6051.5, 6201.2, or 6201.5, or pursuant to Section 35 of Article XIII of the California Constitution.",
    "(c) On and after July 1, 2010, the State Board of Equalization and the Department of Finance shall recognize that the state no longer receives state sales and use tax revenues from the sale of, and the storage, use, or other consumption of, motor vehicle fuel for purposes of any estimates required to be performed under paragraphs (1) and (2) of subdivision (a) of Section 7102, and Section 7104.2."]
  -- CA:6368.9@RTC6368.9.20035972
  | .ca6368x9 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, qualified equipment purchased by a qualified person at the end of the term of a lease or sublease of qualified equipment pursuant to any exercise of a purchase option under the lease or sublease, provided the following conditions are satisfied:",
    "(1) As of the date the lease or sublease was entered into, the qualified person and qualified equipment were otherwise eligible for exemption under Section 6368.8, as that section read on that same date.",
    "(2) The lease or sublease was entered into before the repeal date of Section 6368.8.",
    "(b) For purposes of this section, “qualified equipment” and “qualified person” have the same meanings as defined in Section 6368.8, as that section read on the date the lease or sublease was entered into.",
    "(c) This section shall only become operative if Section 6368.8 is repealed and, in that event, shall become operative on the date that section is repealed."]
  -- CA:6376@RTC6376.1989144
  | .ca6376 =>
    ["(a) From December 1, 1989 to December 31, 1990, there are exempted from 5 percent of the taxes imposed by this part, the gross receipts from the sale of and the storage, use, or other consumption in this state of material, fixtures, and supplies if the sale, storage, use or other consumption in this state of the material, fixtures, or supplies are obligated pursuant to an engineering construction project contract or a building construction contract entered into for a fixed price prior to the effective date of this section.",
    "(b) From December 1, 1989 to December 31, 1990, inclusive, there is exempted from 5 percent of the taxes imposed by this part, a lease of tangible personal property which is a continuing sale and purchase of that property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to the effective date of this section.",
    "(c) For the purposes of this section, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the right to terminate the contract or lease upon notice, whether or not that right is exercised."]
  -- CA:6376.1@RTC6376.1.2006538616
  | .ca6376x1 =>
    ["(a) On and after July 15, 1991, there is exempted from the taxes imposed by this part an amount equal to an amount that is attributable to a 1/4 percent rate of tax with respect to the following:",
    "(1) The gross receipts from the sale of and the storage, use, or other consumption in this state of the following:",
    "(A) Tangible personal property if the seller is obligated to furnish or the purchaser is obligated to purchase, the property for a fixed price pursuant to a contract entered into prior to July 15, 1991.",
    "(B) Materials and fixtures obligated pursuant to an engineering construction contract or a building construction contract entered into for a fixed price prior to July 15, 1991.",
    "(C) For purposes of this section, tangible personal property shall not be deemed obligated pursuant to a contract for any period of time for which any party to the contract has the right to terminate the contract upon notice, whether or not the right is exercised.",
    "(2) A lease of tangible personal property that is a continuing sale of the property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to July 15, 1991. For the purposes of this paragraph, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not that right is exercised.",
    "(3) The possession of, or the exercise of any right or power over, tangible personal property under a lease that is a continuing purchase of the property for any period of time for which the lessee is obligated to lease the property for an amount fixed by a lease entered into prior to July 15, 1991. For purposes of this paragraph, the storage, use, or other consumption of, or possession of, or exercise of any right or power over, tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not the right is exercised.",
    "(b) From July 15, 1991, to the date on which the taxes imposed by Sections 6051.2 and 6201.2 cease to be operative pursuant to subdivision (b) of Section 6051.2 or subdivision (b) of Section 6201.2, there is exempted from the taxes imposed by this part an amount equal to an amount that is attributable to a one-half of 1 percent rate of tax with respect to the following:",
    "(1) The gross receipts from the sale of and the storage, use, or other consumption in this state of the following:",
    "(A) Tangible personal property if the seller is obligated to furnish or the purchaser is obligated to purchase, the property for a fixed price pursuant to a contract entered into prior to July 15, 1991.",
    "(B) Materials and fixtures obligated pursuant to an engineering construction contract or a building construction contract entered into for a fixed price prior to July 15, 1991.",
    "(C) For purposes of this section, tangible personal property shall not be deemed obligated pursuant to a contract for any period of time for which any party to the contract has the right to terminate the contract upon notice, whether or not the right is exercised.",
    "(2) A lease of tangible personal property that is a continuing sale of the property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to July 15, 1991. For the purposes of this paragraph, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not that right is exercised.",
    "(3) The possession of, or the exercise of any right or power over, tangible personal property under a lease that is a continuing purchase of the property for any period of time for which the lessee is obligated to lease the property for an amount fixed by a lease entered into prior to July 15, 1991. For purposes of this paragraph, the storage, use, or other consumption of, or possession of, or exercise of any right or power over, tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not the right is exercised.",
    "(c) From July 15, 1991, to the date the taxes imposed by Sections 6051.5 and 6201.5 cease to be operative, there is exempted from the taxes imposed by this part an amount equal to an amount that is attributable to a 1/2 percent rate of tax with respect to the following:",
    "(1) The gross receipts from the sale of and the storage, use, or other consumption in the state of the following:",
    "(A) Tangible personal property if the seller is obligated to furnish or the purchaser is obligated to purchase, the property for a fixed price pursuant to a contract entered into prior to July 15, 1991.",
    "(B) Materials and fixtures obligated pursuant to an engineering construction contract or a building construction contract entered into for a fixed price prior to July 15, 1991.",
    "(C) For purposes of this section, tangible personal property shall not be deemed obligated pursuant to a contract for any period of time for which any party to the contract has the right to terminate the contract upon notice, whether or not the right is exercised.",
    "(2) A lease of tangible personal property that is a continuing sale of the property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to July 15, 1991. For the purposes of this paragraph, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not that right is exercised.",
    "(3) The possession of, or the exercise of any right or power over, tangible personal property under a lease that is a continuing purchase of the property for any period of time for which the lessee is obligated to lease the property for an amount fixed by a lease entered into prior to July 15, 1991. For purposes of this paragraph, the storage, use, or other consumption of, or possession of, or exercise of any right or power over, tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not the right is exercised.",
    "(d) On and after July 15, 1991, there is exempted from the taxes imposed by this part an amount equal to the tax imposed by this part on July 14, 1991, with respect to the sale or purchase of any tangible personal property that was exempt prior to the enactment of the act adding this section, with respect to the following:",
    "(1) The gross receipts from the sale of and the storage, use, or other consumption in the state of tangible personal property if the seller is obligated to furnish or the purchaser is obligated to purchase, the property for a fixed price pursuant to a contract entered into prior to July 15, 1991.",
    "(2) A lease of tangible personal property that is a continuing sale of the property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to July 15, 1991. For the purposes of this paragraph, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not that right is exercised.",
    "(3) The possession of, or the exercise of any right or power over, tangible personal property under a lease that is a continuing purchase of the property for any period of time for which the lessee is obligated to lease the property for an amount fixed by a lease entered into prior to July 15, 1991. For purposes of this paragraph, the storage, use, or other consumption of, or possession of, or exercise of any right or power over, tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not the right is exercised."]
  -- CA:6376.2@RTC6376.2.1993735
  | .ca6376x2 =>
    ["From July 1, 1993, to the date on which the taxes imposed by Sections 6051.6 and 6201.6 cease to be operative, there are exempted from the taxes imposed by this part an amount equal to an amount that is attributable to a 1/2 percent rate of tax with respect to the following:",
    "(a) The gross receipts from the sale of, and the storage, use, or other consumption in this state of, the following:",
    "(1) Tangible personal property, if the seller is obligated to furnish or the purchaser is obligated to purchase the property for a fixed price pursuant to a contract entered into prior to July 1, 1993.",
    "(2) Materials and fixtures obligated pursuant to an engineering construction contract or a building construction contract entered into for a fixed price prior to July 1, 1993.",
    "For purposes of this subdivision, tangible personal property shall not be deemed obligated pursuant to a contract for any period of time for which any party to the contract has the right to terminate the contract upon notice, whether or not the right is exercised.",
    "(b) A lease of tangible personal property that is a continuing sale of the property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to July 1, 1993. For purposes of this subdivision, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not that right is exercised.",
    "(c) The possession of, or the exercise of, any right or power over tangible personal property pursuant to a lease that is a continuing purchase of the property for any period of time for which the lessee is obligated to lease the property for an amount fixed by a lease entered into prior to July 1, 1993. For purposes of this subdivision, the storage, use, or other consumption of, or possession of, or exercise of any right or power over, tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not the right is exercised."]
  -- CA:6377.1@RTC6377.1.20183760
  | .ca6377x1 =>
    ["(a) Except as provided in subdivision (e), on or after July 1, 2014, and before July 1, 2030, there are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, any of the following:",
    "(1) Qualified tangible personal property purchased for use by a qualified person to be used primarily in any stage of the manufacturing, processing, refining, fabricating, or recycling of tangible personal property, beginning at the point any raw materials are received by the qualified person and introduced into the process and ending at the point at which the manufacturing, processing, refining, fabricating, or recycling has altered tangible personal property to its completed form, including packaging, if required.",
    "(2) Qualified tangible personal property purchased for use by a qualified person to be used primarily in research and development.",
    "(3) Qualified tangible personal property purchased for use by a qualified person to be used primarily to maintain, repair, measure, or test any qualified tangible personal property described in paragraph (1) or (2).",
    "(4) Qualified tangible personal property purchased for use by a contractor purchasing that property for use in the performance of a construction contract for the qualified person, that will use that property as an integral part of the manufacturing, processing, refining, fabricating, or recycling process, the generation or production, or storage and distribution, of electric power, or as a research or storage facility for use in connection with those processes.",
    "(5) Qualified tangible personal property purchased for use by a qualified person to be used primarily in the generation or production, or storage and distribution, of electric power.",
    "(b) For purposes of this section:",
    "(1) “Department” means the California Department of Tax and Fee Administration.",
    "(2) “Fabricating” means to make, build, create, produce, or assemble components or tangible personal property to work in a new or different manner.",
    "(3) “Generation or production” means the activity of making, producing, creating, or converting electric power from sources other than a conventional power source, as defined in Section 2805 of the Public Utilities Code.",
    "(4) “Manufacturing” means the activity of converting or conditioning tangible personal property by changing the form, composition, quality, or character of the property for ultimate sale at retail or use in the manufacturing of a product to be ultimately sold at retail. Manufacturing includes any improvements to tangible personal property that result in a greater service life or greater functionality than that of the original property.",
    "(5) “Primarily” means 50 percent or more of the time.",
    "(6) “Process” means the period beginning at the point at which any raw materials are received by the qualified person and introduced into the manufacturing, processing, refining, fabricating, or recycling activity of the qualified person and ending at the point at which the manufacturing, processing, refining, fabricating, or recycling activity of the qualified person has altered tangible personal property to its completed form, including packaging, if required. Raw materials shall be considered to have been introduced into the process when the raw materials are stored on the same premises where the qualified person’s manufacturing, processing, refining, fabricating, or recycling activity is conducted. Raw materials that are stored on premises other than where the qualified person’s manufacturing, processing, refining, fabricating, or recycling activity is conducted shall not be considered to have been introduced into the manufacturing, processing, refining, fabricating, or recycling process.",
    "(7) “Processing” means the physical application of the materials and labor necessary to modify or change the characteristics of tangible personal property.",
    "(8) (A) “Qualified person” means:",
    "(i) Prior to January 1, 2018, a person that is primarily engaged in those lines of business described in Codes 3111 to 3399, inclusive, 541711, or 541712 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget (OMB), 2012 edition.",
    "(ii) On and after January 1, 2018, and before July 1, 2030, a person that is primarily engaged in those lines of business described in Codes 3111 to 3399, inclusive, 221111 to 221118, inclusive, 221122, 541711, or 541712 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget (OMB), 2012 edition.",
    "(B) Notwithstanding subparagraph (A), “qualified person” shall not include either of the following:",
    "(i) Prior to January 1, 2018, an apportioning trade or business that is required to apportion its business income pursuant to subdivision (b) of Section 25128 or a trade or business conducted wholly within this state that would be required to apportion its business income pursuant to subdivision (b) of Section 25128 if it were subject to apportionment pursuant to Section 25101.",
    "(ii) On and after January 1, 2018, and before July 1, 2030, an apportioning trade or business, other than a trade or business described in paragraph (1) of subdivision (c) of Section 25128, that is required to apportion its business income pursuant to subdivision (b) of Section 25128, or a trade or business, other than a trade or business described in paragraph (1) of subdivision (c) of Section 25128, conducted wholly within this state that would be required to apportion its business income pursuant to subdivision (b) of Section 25128 if it were subject to apportionment pursuant to Section 25101.",
    "(9) (A) “Qualified tangible personal property” includes, but is not limited to, all of the following:",
    "(i) Machinery and equipment, including component parts and contrivances such as belts, shafts, moving parts, and operating structures.",
    "(ii) Equipment or devices used or required to operate, control, regulate, or maintain the machinery, including, but not limited to, computers, data-processing equipment, and computer software, together with all repair and replacement parts with a useful life of one or more years therefor, whether purchased separately or in conjunction with a complete machine and regardless of whether the machine or component parts are assembled by the qualified person or another party.",
    "(iii) Tangible personal property used in pollution control that meets standards established by this state or any local or regional governmental agency within this state.",
    "(iv) (I) Prior to January 1, 2018, special purpose buildings and foundations used as an integral part of the manufacturing, processing, refining, fabricating, or recycling process, or that constitute a research or storage facility used during those processes. Buildings used solely for warehousing purposes after completion of those processes are not included.",
    "(II) On and after January 1, 2018, and before July 1, 2030, special purpose buildings and foundations used as an integral part of the manufacturing, processing, refining, fabricating, or recycling process, or that constitute a research or storage facility used during those processes, or the generation or production or storage and distribution of electric power. Buildings used solely for warehousing purposes after completion of those processes are not included.",
    "(B) “Qualified tangible personal property” shall not include any of the following:",
    "(i) Consumables with a useful life of less than one year.",
    "(ii) Furniture, inventory, and equipment used in the extraction process, or equipment used to store finished products that have completed the manufacturing, processing, refining, fabricating, or recycling process.",
    "(iii) Tangible personal property used primarily in administration, general management, or marketing.",
    "(10) “Refining” means the process of converting a natural resource to an intermediate or finished product.",
    "(11) “Research and development” means those activities that are described in Section 174 of the Internal Revenue Code or in any regulations thereunder.",
    "(12) “Storage and distribution” means storing or distributing through the electric grid, but not transmission of, electric power to consumers regardless of source.",
    "(13) (A) “Useful life” for tangible personal property that is treated as having a useful life of one or more years for state income or franchise tax purposes shall be deemed to have a useful life of one or more years for purposes of this section. “Useful life” for tangible personal property that is treated as having a useful life of less than one year for state income or franchise tax purposes shall be deemed to have a useful life of less than one year for purposes of this section. For the purposes of this paragraph, tangible personal property that is deducted under Sections 17201 and 17255 or Section 24356 shall be deemed to have a useful life of one or more years.",
    "(B) The department shall cancel any outstanding and unpaid deficiency determination and any related penalties and interest and shall not issue any deficiency determination or notice of determination, with respect to unpaid sales and use tax on qualified property with a useful life, as defined in subparagraph (A), that was purchased or leased on or after July 1, 2014, and before January 1, 2018. Any amounts paid by a qualified person pursuant to such determination shall be refunded by the department to the qualified person. Any cancellation or refund described in this subparagraph is contingent upon a qualified person making a request to the department, in a manner prescribed by the department, by June 30, 2018.",
    "(c) An exemption shall not be allowed under this section unless the purchaser furnishes the retailer with an exemption certificate, completed in accordance with any instructions or regulations as the department may prescribe, and the retailer retains the exemption certificate in its records and furnishes it to the department upon request.",
    "(d) (1) Notwithstanding the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) and the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by this section shall not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of those laws.",
    "(2) Notwithstanding subdivision (a), the exemption established by this section shall not apply with respect to any tax levied pursuant to Section 6051.2 or 6201.2, pursuant to Section 35 of Article XIII of the California Constitution, or any tax levied pursuant to Section 6051 or 6201 that is deposited in the State Treasury to the credit of the Local Revenue Fund 2011 pursuant to Section 6051.15 or 6201.15.",
    "(e) (1) The exemption provided by this section shall not apply to either of the following:",
    "(A) Any tangible personal property purchased during any calendar year that exceeds two hundred million dollars ($200,000,000) of purchases of qualified tangible personal property for which an exemption is claimed by a qualified person under this section. For purposes of this subparagraph, in the case of a qualified person that is required to be included in a combined report under Section 25101 or authorized to be included in a combined report under Section 25101.15, the aggregate of all purchases of qualified personal property for which an exemption is claimed pursuant to this section by all persons that are required or authorized to be included in a combined report shall not exceed two hundred million dollars ($200,000,000) in any calendar year.",
    "(B) The sale or storage, use, or other consumption of property that, within one year from the date of purchase, is removed from California, converted from an exempt use under subdivision (a) to some other use not qualifying for exemption, or used in a manner not qualifying for exemption.",
    "(2) If a purchaser certifies in writing to the seller that the tangible personal property purchased without payment of the tax will be used in a manner entitling the seller to regard the gross receipts from the sale as exempt from the sales tax, and the purchase exceeds the two-hundred-million-dollar ($200,000,000) limitation described in subparagraph (A) of paragraph (1), or within one year from the date of purchase, the purchaser removes that property from California, converts that property for use in a manner not qualifying for the exemption, or uses that property in a manner not qualifying for the exemption, the purchaser shall be liable for payment of sales tax, with applicable interest, as if the purchaser were a retailer making a retail sale of the tangible personal property at the time the tangible personal property is so purchased, removed, converted, or used, and the cost of the tangible personal property to the purchaser shall be deemed the gross receipts from that retail sale.",
    "(f) This section shall apply to leases of qualified tangible personal property classified as “continuing sales” and “continuing purchases” in accordance with Sections 6006.1 and 6010.1. The exemption established by this section shall apply to the rentals payable pursuant to the lease, provided the lessee is a qualified person and the tangible personal property is used in an activity described in subdivision (a).",
    "(g) (1) Upon the effective date of this section, the Department of Finance shall estimate the total dollar amount of exemptions that will be taken for each calendar year, or any portion thereof, for which this section provides an exemption.",
    "(2) (A) No later than each May 1 next following a calendar year for which this section provides an exemption, the department shall provide to the Joint Legislative Budget Committee and to the Department of Finance a report of the total dollar amount of exemptions taken under this section for the immediately preceding calendar year. The report shall compare the total dollar amount of exemptions taken under this section for that calendar year with the Department of Finance’s estimate in paragraph (1) for that same calendar year.",
    "(B) (i) No later than each May 1 next following calendar years 2018 to 2030, inclusive, the department shall provide to the Joint Legislative Budget Committee and to the Department of Finance a report of the revenue value of the total dollar amount of exemptions taken pursuant to subdivision (a) for sales to, or purchases by, qualified persons described in clause (ii) for the immediately preceding calendar year.",
    "(ii) The report required under this subparagraph shall only include the revenue value of the total dollar amount of exemptions allowed to the following:",
    "(I) A qualified person that is primarily engaged in those lines of business described in Codes 221111 to 221118, inclusive, and 221122 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget (OMB), 2012 edition.",
    "(II) A qualified person that is both of the following:",
    "(ia) A person that is primarily engaged in those lines of business described in Codes 3111 to 3399, inclusive, 541711, and 541712 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget (OMB), 2012 edition.",
    "(ib) A person that is an apportioning trade or business as described in paragraph (1) of subdivision (c) of Section 25128, that is required to apportion its business income pursuant to subdivision (b) of Section 25128, or a trade or business as described in paragraph (1) of subdivision (c) of Section 25128, conducted wholly within this state that would be required to apportion its business income pursuant to subdivision (b) of Section 25128 if it were subject to apportionment pursuant to Section 25101.",
    "(C) No later than each May 1 next following calendar years 2022 through 2030, inclusive, the department shall provide to the Joint Legislative Budget Committee and to the Department of Finance a report of the revenue value of the total dollar amount of exemptions taken under this section for the immediately preceding calendar year, and for calendar year 2022, the period shall cover July 1 to December 31, 2022.",
    "(3) (A) An amount that equals the revenue value of the total dollar amount of exemptions, as reported by the department pursuant to subparagraph (B) of paragraph (2), with the concurrence of the Department of Finance, shall be transferred from the Greenhouse Gas Reduction Fund to the General Fund, no later than each June 30 next following the calendar year described in subparagraph (B) of paragraph (2). Any amount attributable to any cancellations the department made of any outstanding and unpaid deficiency determinations and any refunds under subparagraph (B) of paragraph (13) of subdivision (b) shall be excluded from the transfer of the amount described in subparagraph (B). The transfers to the General Fund shall be accrued to the fiscal year in which the revenue loss occurred.",
    "(B) (i) For calendar years 2022 through 2030, inclusive, an amount not to exceed the difference between the revenue value of the total dollar amount of exemptions as reported by the department pursuant to subparagraph (C) of paragraph (2), and the revenue value of the total dollar amount of exemptions as reported by the department pursuant to subparagraph (B) of paragraph (2), may be transferred from the Greenhouse Gas Reduction Fund to the General Fund, no later than each July 31 following that calendar year described in subparagraph (C) of paragraph (2). The transfers to the General Fund shall be accrued proportionally to the fiscal year in which the revenue loss occurred.",
    "(ii) The amount transferred under this subparagraph for each fiscal year shall be as determined by the Director of Finance, unless a different amount is otherwise specified in the Budget Act for that fiscal year.",
    "(4) For purposes of this subdivision, the “revenue value” of an amount of exemptions shall mean the estimated revenue loss to the General Fund from the allowance of those exemptions.",
    "(h) This section is repealed on January 1, 2031."]
  -- CA:6378@RTC6378.19983236
  | .ca6378 =>
    ["(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, any of the following:",
    "(1) Tangible personal property purchased for use by a qualified person to be used primarily in teleproduction or other postproduction services.",
    "(2) Tangible personal property purchased for use by a qualified person to be used primarily to maintain, repair, measure, or test any property described in paragraph (1).",
    "(b) This exemption shall not apply to any tangible personal property that is used primarily in administration, general management, or marketing.",
    "(c) For purposes of this section:",
    "(1) “Primarily” means tangible personal property used 50 percent or more of the time in an activity described in subdivision (a).",
    "(2) “Qualified person” means any person that is primarily engaged in teleproduction or other postproduction activities that are described in Code 512191 of the North American Industry Classification System Manual published by the United States Office of Management and Budget, 1997 edition.",
    "(3) “Teleproduction or other postproduction services” means services for film or video that include editing, film and video transfers, transcoding, dubbing, subtitling, credits, close captioning, audio production, special effects (visual or sound), graphics, or animation.",
    "(4) “Tangible personal property” includes, but is not limited to, all of the following:",
    "(A) Machinery and equipment, including component parts.",
    "(B) All equipment or devices used or required to operate, control, regulate, or maintain the machinery, including, without limitation, computers, data processing equipment, and computer software, together with all repair and replacement parts with a useful life of one or more years, whether purchased separately or in conjunction with a complete machine and regardless of whether the machine or component parts are assembled by the taxpayers or another party.",
    "(5) “Tangible personal property” does not include furniture, inventory, or equipment used to store products.",
    "(d) No exemption shall be allowed under this section unless the purchaser furnishes the retailer with an exemption certificate, completed in accordance with any instructions or regulations as the board may prescribe, and the retailer subsequently furnishes the board with a copy of the exemption certificate. The exemption certificate shall contain the sales price of the machinery and equipment that is exempt pursuant to subdivision (a).",
    "(e) (1) Notwithstanding any provision of the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), the exemption established by the section shall not apply with respect to any tax levied by a county, city, or district pursuant to, or in accordance with, either of these laws.",
    "(2) The exemption established by this section shall not apply with respect to any tax levied pursuant to Sections 6051.2 and 6201.2, or pursuant to Section 35 of Article XIII of the California Constitution.",
    "(3) The exemption established by this section shall not apply to any sale or use of property that, within one year from the date of purchase, is either removed from California or converted from an exempt use under subdivision (a) to some other use not qualifying for the exemption.",
    "(f) If a purchaser certifies in writing to the seller that the property purchased without payment of the tax will be used in a manner entitling the seller to regard the gross receipts from the sale as exempt from the sales tax, and within one year from the date of purchase, the purchaser (1) removes that property outside California, (2) converts that property for use in a manner not qualifying for the exemption, or (3) uses that property in a manner not qualifying for the exemption, the purchaser shall be liable for payment of sales tax, with applicable interest, as if the purchaser were a retailer making a retail sale of the property at the time the property is so removed, converted, or used, and the sales price of the property to the purchaser shall be deemed the gross receipts from that retail sale."]
  -- CA:6452@RTC6452.20009234
  | .ca6452 =>
    ["(a) On or before the last day of the month following each quarterly period of three months, a return for the preceding quarterly period shall be filed with the board in the form as prescribed by the board, which may include, but not be limited to, electronic media. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) For purposes of the sales tax, a return shall be filed by every seller and also by every person who is liable for the sales tax under this part. For purposes of the use tax, a return shall be filed by every retailer engaged in business in this state and by every person purchasing tangible personal property, the storage, use, or other consumption of which is subject to the use tax, who has not paid the use tax due to a retailer required to collect the tax.",
    "(c) Any retailer or other person who fails or refuses to furnish any return required to be made, or who fails or refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6452.05@RTC6452.05.2020176
  | .ca6452x05 =>
    ["(a) Beginning January 1, 2020, on or before the last day of the month next following each quarterly period, in addition to the returns due pursuant to Section 6452, a retailer of aircraft jet fuel shall provide a quarterly information return, in the form prescribed by the department, which may include, but not be limited to, electronic media showing the information required for this state to comply with the Federal Aviation Administration’s “Policy and Procedures Concerning the Use of Airport Revenue; Proceeds from Taxes on Aviation Fuel” (79 Fed. Reg. 66282 (Nov. 7, 2014)), as it read on November 7, 2014, and any other information that the department determines to be necessary to comply with those policies and procedures.",
    "(b) A retailer of aircraft jet fuel who fails or refuses to timely furnish an information return, or other data required by the department pursuant to subdivision (a), shall pay a penalty of five thousand dollars ($5,000).",
    "(c) The information return required under this section shall not include any tax remittance and does not constitute a return required under Section 6452.",
    "(d) The department shall collect information from the returns filed pursuant to subdivision (a) and shall post the following information each quarter on the department’s internet website:",
    "(1) The amount of reported revenue derived from the sale, storage, use, or consumption of aircraft jet fuel in the state from taxes imposed pursuant to Section 35 of Article XIII of the California Constitution and Sections 6051.2, 6051.3, 6201.2, and 6201.3 of this code.",
    "(2) The amount of reported revenue derived from the sale, storage, use, or consumption of aircraft jet fuel with respect to taxes imposed by a city, county, city and county, or other governmental entity in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), for the purposes of local compliance with the Federal Aviation Administration’s “Policy and Procedures Concerning the Use of Airport Revenue; Proceeds from Taxes on Aviation Fuel” (79 Fed. Reg. 66282 (Nov. 7, 2014)), as it read on November 7, 2014."]
  -- CA:6453@RTC6453.20107213
  | .ca6453 =>
    ["For purposes of the sales tax, the return shall show the gross receipts of the seller during the preceding reporting period and, in the case of a person who is liable for the sales tax and is not a seller, the gross receipts of such person for the period in which the liability was incurred. For purposes of the use tax, in case of a return filed by a retailer, the return shall show the total sales price of the property sold by him or her, the storage, use, or consumption of which property became subject to the use tax during the preceding reporting period; in case of a return filed by a purchaser, except as provided in Section 6452.1, the return shall show the total sales price of the property purchased by him or her, the storage, use, or consumption of which became subject to the use tax during the preceding reporting period.",
    "The return shall also show the amount of the taxes for the period covered by the return and any other information which the board deems necessary for the proper administration of this part."]
  -- CA:6455@RTC6455.1986136114
  | .ca6455 =>
    ["(a) The board, if it deems it necessary in order to insure payment to or facilitate the collection by the state of the amount of taxes, may require returns and payment of the amount of taxes for quarterly periods other than calendar quarters depending upon the principal place of business of the seller, retailer or purchaser as the case may be, or for designated periods other than quarterly periods.",
    "(b) On or before the last day of the month following each designated period, a return for the preceding designated period shall be filed with the board in such form as the board may prescribe.",
    "(c) Any retailer or other person who fails or refuses to furnish any return required by law to be made, or who fails or refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6591.3@RTC6591.3.2020177
  | .ca6591x3 =>
    ["(a) An accuracy-related penalty shall be imposed under this part if a person fails to accurately disclose information in the information return required by Section 6452.05 such that the information return is substantially inconsistent with the return required under Section 6452, and that person shall pay a penalty of five thousand dollars ($5,000) for each return not accurately filed.",
    "(b) The accuracy-related penalty imposed by this section shall not be assessed if the penalty of Section 6452.05 is imposed."]
  -- CA:6452.1@RTC6452.1.20171751
  | .ca6452x1 =>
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
  -- CA:6452.2@RTC6452.2.20122001
  | .ca6452x2 =>
    ["(a) For reporting periods beginning on or after January 1, 2012, notwithstanding Section 6451 and subdivision (b) of Section 6455, the qualified use tax of an eligible purchaser, as defined in this section, is due and payable to the board on or before April 15 following the close of the calendar year in which the liability for use tax was incurred.",
    "(b) “Eligible purchaser” means a person that purchases tangible personal property, the storage, use, or other consumption of which is subject to qualified use tax, as defined in this section, and that is either of the following:",
    "(1) Eligible to report use tax on an acceptable tax return, but does not elect to do so.",
    "(2) Not required to file an acceptable tax return pursuant to Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), and that is not a holder of a use tax direct payment permit as described in Section 7051.3 or is not otherwise registered or required to be registered with the board to report sales or use tax.",
    "(c) “Qualified use tax” for purposes of this section, means the amount of use tax imposed under this part, Article XIII of the California Constitution, in conformity with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) that has not been paid to a retailer holding a seller’s permit or certificate of registration-use tax. “Qualified use tax” does not include the use tax described in subparagraph (B) of paragraph (2) of subdivision (d) of Section 6452.1.",
    "(d) “Acceptable tax return” has the same meaning as that term is used in paragraph (1) of subdivision (d) of Section 6452.1."]
  -- CA:6487.3@RTC6487.3.20244998
  | .ca6487x3 =>
    ["(a) (1) For persons that elect to report qualified use tax in accordance with Section 6452.1, except in the case of fraud, intent to avoid this part or authorized rules and regulations issued by the department, or the gross understatement of qualified use taxes, every notice of a deficiency determination with respect to the qualified use tax shall be served within three years after the last day for which an acceptable tax return is due or filed, whichever occurs later.",
    "(2) In the case of a gross understatement of qualified use tax, every notice of a deficiency determination with respect to the qualified use tax shall be served within six years after the last day for which an acceptable tax return is due or filed, whichever occurs later.",
    "(3) For purposes of this subdivision, a “gross understatement of qualified use tax” is a deficiency that is in excess of 25 percent of the amount of qualified use tax reported on a person’s acceptable tax return. In the case of married individuals filing separate California personal income tax returns, the total amount of qualified use tax reported will be considered in determining whether there is a gross understatement of qualified use tax.",
    "(4) For purposes of this section, “acceptable tax return” means a timely filed original return that is filed pursuant to Article 1 (commencing with Section 18501), Article 2 (commencing with Section 18601), Section 18633, Section 18633.5 of Chapter 2 (commencing with Section 18501) of Part 10.2, or Article 3 (commencing with Section 23771) of Chapter 4 of Part 11.",
    "(b) This section applies to reporting of purchases of tangible personal property made on or after January 1, 2010, in taxable years beginning on or after January 1, 2010."]
  -- CA:6487.05@RTC6487.05.20244994
  | .ca6487x05 =>
    ["(a) Notwithstanding Section 6487, the period during which a deficiency determination may be served to a qualifying retailer is limited to three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined. For purposes of this section, a “qualifying retailer” is a retailer that meets all of the following conditions:",
    "(1) The retailer is located outside this state, and has not previously registered with the department.",
    "(2) The retailer is engaged in business in this state, as defined in Section 6203.",
    "(3) The retailer voluntarily registers with the department.",
    "(4) The retailer has not been previously contacted by the department or its agents regarding the provisions of Section 6203.",
    "(5) As determined by the department, the retailer’s failure to file a return or failure to report or pay the tax or amount due required by law was due to reasonable cause and was not a result of negligence or intentional disregard of the law, or because of fraud or an intent to evade the provisions of this part.",
    "(b) If the department or its designee finds that the retailer’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the retailer’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the retailer shall be relieved of the penalties imposed pursuant to this part. Any retailer seeking relief of penalty shall file a statement under penalty of perjury setting forth the facts upon which they base their claim for relief."]
  -- CA:6487.06@RTC6487.06.20244995
  | .ca6487x06 =>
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
  | .ca6487x07 =>
    ["(a) Notwithstanding Section 6487, a deficiency determination may be issued to a qualifying retailer only for those liabilities arising under this part for sales made on and after April 1, 2016.",
    "(b) For purposes of this section, a “qualifying retailer” is a retailer that meets all of the following conditions:",
    "(1) The retailer is not registered or has not registered with the department under this part prior to December 1, 2018.",
    "(2) The retailer had not filed sales or use tax returns or made sales or use tax payments prior to being contacted by the department.",
    "(3) The retailer voluntarily registers under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201), as applicable, files completed tax returns for all tax reporting periods for which a determination may be issued under this section, within 90 days after the effective date of this act, and pays in full the taxes due or applies for an installment agreement, but only if final payment under the terms of that installment payment agreement is paid no later than December 31, 2021.",
    "(4) The retailer is or was engaged in business in this state solely because the retailer used a marketplace facilitator, as defined in Section 6041, to facilitate sales for delivery in this state and the marketplace facilitator stored the retailer’s inventory in this state.",
    "(c) A qualifying retailer shall be relieved of the penalties imposed pursuant to this part with respect to sales made from April 1, 2016, to March 31, 2019, inclusive."]
  -- CA:6487.2@RTC6487.2.20244997
  | .ca6487x2 =>
    ["(a) A notice of determination issued pursuant to Section 6486, 6515, or 6536 to an individual who was a general partner, as shown on the department’s records, and who, prior to the period covered by the determination, withdrew from the partnership, causing a change in ownership, and failed to notify the department, shall be served within four years after the last day of the calendar month following the quarterly period in which the change of ownership occurred.",
    "(b) An individual who was a general partner, as shown on the department’s records, who withdraws from a partnership without notifying the department of the change in ownership, shall not be liable for any unpaid, self-assessed liability of the partnership that becomes due at least three years after the last day of the calendar month following the quarterly period in which the change in ownership occurred.",
    "(c) Subdivisions (a) and (b) shall not apply to either of the following:",
    "(1) Cases of fraud or intent to evade this part or other administrative or interpretive regulations.",
    "(2) Any partners who retain an ownership interest in a corporation that is a successor to the partnership.",
    "(d) For purposes of this part, change in ownership means that a new “person,” as defined in Section 6005, is created by the action of the former owner by means of a sale, an incorporation, an addition or elimination of one or more partners, or the termination of a spouse’s ownership or community property interest due to legal separation or divorce.",
    "(e) For purposes of this section, “individual” includes only natural persons."]
  -- CA:6480@RTC6480.20014292
  | .ca6480 =>
    ["(a) For purposes of the imposition of the prepayment of sales tax on motor vehicle fuel or aircraft jet fuel pursuant to this article, the terms “aircraft jet fuel,” “aircraft jet fuel dealer,” “aviation gasoline,” “entry,” “in this state,” “motor vehicle fuel,” “person,” “removal,” “sale,” and “supplier” are defined pursuant to Part 2 (commencing with Section 7301), except as provided in subdivision (b).",
    "(b) For purposes of this article, “motor vehicle fuel” does not include aviation gasoline for use in propelling aircraft.",
    "(c) For purposes of the imposition of the prepayment of sales tax on diesel fuel pursuant to this article, the terms “diesel fuel,” “entry,” “in this state,” “removal,” “person,” and “supplier,” are defined pursuant to Part 31 (commencing with Section 60001).",
    "(d) “Wholesaler” includes every person other than a supplier, dealing in motor vehicle fuel, aircraft jet fuel, or diesel fuel. “Wholesaler” does not include anyone dealing in motor vehicle fuel or diesel fuel in the capacity of an operator of a service station. “Wholesaler” does not include anyone dealing in aircraft jet fuel in the capacity of an aircraft jet fuel dealer.",
    "(e) With respect to diesel fuel and aircraft jet fuel, “sale” means:",
    "(1) The transfer of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, of aircraft jet fuel or diesel fuel (other than aircraft jet fuel or diesel fuel in a terminal) to a purchaser for a consideration.",
    "(2) The transfer of the inventory position in the aircraft jet fuel or diesel fuel in a terminal if the purchaser becomes the positionholder with respect to the taxable fuel.",
    "(f) For purposes of this article, aircraft jet fuel will be subject to the prepayment of sales tax at such time and in such manner as if it were subject to diesel fuel tax under the Diesel Fuel Tax Law in Part 31 (commencing with Section 60001), except that in the case of bulk transfers, aircraft jet fuel is not subject to the prepayment of sales tax as to the removal of diesel fuel in this state from any refinery as described in paragraph (1) of subdivision (a) of Section 60052, the entry of diesel fuel into this state as described in paragraph (1) of subdivision (b) of Section 60052, or the removal of diesel fuel in this state as described in subdivision (c) of Section 60052."]
  -- CA:6480.1@RTC6480.1.20135232
  | .ca6480x1 =>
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
  | .ca6480x2 =>
    ["(a) If the board determines that it is necessary for the efficient administration of this part, the board may require a supplier or wholesaler to provide the board with a list of purchasers to whom the motor vehicle fuel, aircraft jet fuel, or diesel fuel was sold.",
    "(b) In addition to any other reports required under this article, the board may, by rule and otherwise, require additional, other, or supplemental reports, in any form which the board may require, from suppliers or wholesalers with respect to their sales of motor vehicle fuel, aircraft jet fuel, or diesel fuel.",
    "(c) Any supplier or wholesaler who fails to comply with this section is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:6480.4@RTC6480.4.20014296
  | .ca6480x4 =>
    ["(a) Any supplier or wholesaler who fails to make a timely remittance to the board of the prepayment amounts, if any, required pursuant to Sections 6480.1 and 6480.3 shall also pay a penalty of 10 percent of the amount of the prepayment due but not paid, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the prepayment became due and payable to the state until the date of payment.",
    "(b) The penalty amount specified in subdivision (a) shall be 25 percent if the supplier or wholesaler knowingly or intentionally fails to make a timely remittance."]
  -- CA:6480.6@RTC6480.6.20014298
  | .ca6480x6 =>
    ["(a) The following persons who have paid prepayment amounts either directly to the board or to the person from whom the motor vehicle fuel, aircraft jet fuel, or diesel fuel was purchased shall be refunded those amounts:",
    "(1) Any person who exports the fuel for subsequent sale outside this state.",
    "(2) Any person who sells the fuel which is exempt from the sales or use tax pursuant to Sections 6352, 6357, 6381, and 6396.",
    "(3) Any person who has lost the fuel through fire, flood, theft, leakage, evaporation, shrinkage, spillage, or accident, prior to any retail sale.",
    "(4) Any supplier who has removed fuel from an approved terminal at the terminal rack, but only to the extent that the supplier can show that tax on the same amount of fuel has been paid more than one time by the same supplier.",
    "(5) Any person who is unable to collect the prepayment from the purchaser insofar as the sales of the fuel are represented by accounts which have been found to be worthless and charged off for income tax purposes, or, if the person is not required to file income tax returns, accounts which have been charged off in accordance with generally accepted accounting principles. If partial payments have been made, the payments shall be prorated between amounts due for fuel and amounts due for the related prepayment. If any of those accounts are thereafter in whole or in part collected by the seller, the gallons of fuel represented by the amounts collected shall be included in the first return filed after that collection and the amount of the prepayment thereon paid with the return.",
    "(b) In lieu of a refund, the board may authorize a credit to be taken by the person to whom the refund is due upon his or her prepayment form or sales and use tax return."]
  -- CA:6480.9@RTC6480.9.20045274
  | .ca6480x9 =>
    ["(a) A person qualified under subdivision (b) may issue a certificate to a seller with respect to the amount of sales tax required to be prepaid pursuant to Section 6480.1 when purchasing diesel fuel from the seller. The certificate shall be completed in accordance with any instructions or regulations as the board may prescribe, and shall clearly specify that the person will purchase the volume of diesel fuel that the person reasonably expects he or she will sell that qualifies for the exemption under Section 6357.1. A seller that receives a properly completed certificate from a person qualified under subdivision (b) shall not be required to collect the prepayment of the retail sales tax otherwise required in Section 6480.1 on that volume of the diesel fuel sold pursuant to the certificate.",
    "(b) A person is qualified for purposes of this section if both of the following conditions are met:",
    "(1) The person sold diesel fuel that was used by the consumer in a manner that qualified, or would have qualified for an exemption under Section 6357.1, and in the prior year, those sales totaled more than 25 percent of the person’s total taxable sales.",
    "(2) The person’s sales consist primarily of either bulk deliveries of fuel or of fuel sales through a cardlock, keylock, or other unattended mechanism, or both. For purposes of the preceding sentence, “bulk deliveries” means transfers of fuel into storage tanks of 500 gallons or more.",
    "(c) A person issuing a certificate pursuant to this section is liable for sales tax that is imposed under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) and sales tax that is imposed under Section 6051.2 or 6201.2, or under Section 35 of Article XIII of the California Constitution.",
    "(d) A person issuing a certificate pursuant to this section shall be liable for sales tax on any portion of the gross receipts derived from the sale of fuel that is not sold in a manner that qualifies for an exemption under Section 6357.1.",
    "(e) A person liable for the sales tax under subdivision (c) or (d) of this section shall report and pay that sales tax with the return for the reporting period in which the person sells the fuel.",
    "(f) Any person who gives a certificate pursuant to this section for purchases of diesel fuel that he or she knows at the time of purchase do not qualify for the exemption from the prepayment pursuant to this section for the purpose of evading payment of the prepayment of the retail sales tax is guilty of a misdemeanor punishable as provided in Section 7153. In addition, the person shall be liable to the state for a penalty of one thousand dollars ($1,000) for each certificate issued for personal gain or to evade the payment of taxes."]
  -- CA:7081@RTC7081.20016702
  | .ca7081 =>
    ["The Legislature finds and declares that taxes are the most sensitive point of contact between citizens and their government, and that there is a delicate balance between revenue collection and freedom from government oppression. It is the intent of the Legislature to place guarantees in California law to ensure that the rights, privacy, and property of California taxpayers are adequately protected during the process of the assessment and collection of taxes.",
    "The Legislature further finds that the California tax system is based largely on voluntary compliance, and the development of understandable tax laws and taxpayers informed of those laws will improve both voluntary compliance and the relationship between taxpayers and government. It is the further intent of the Legislature to promote improved voluntary taxpayer compliance by improving the clarity of tax laws and efforts to inform the public of the proper application of those laws.",
    "The Legislature further finds and declares that the purpose of any tax proceeding between the State Board of Equalization and a taxpayer is the determination of the taxpayer’s correct amount of tax liability. It is the intent of the Legislature that, in furtherance of this purpose, the State Board of Equalization may inquire into, and shall allow the taxpayer every opportunity to present, all relevant information pertaining to the taxpayer’s liability."]
  -- CA:7083@RTC7083.198815741
  | .ca7083 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest which would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:7084@RTC7084.19986126
  | .ca7084 =>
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
  | .ca7085 =>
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
  -- CA:7087@RTC7087.19914022
  | .ca7087 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest revenue quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:7088@RTC7088.198815741
  | .ca7088 =>
    ["(a) The board shall develop and implement a program which will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate.",
    "(b) The board shall report to the Legislature on the implementation of this program in its annual report."]
  -- CA:7090@RTC7090.198815741
  | .ca7090 =>
    ["Procedures of the board, relating to protest hearings before board hearing officers, shall include all of the following:",
    "(a) Any hearing shall be held at a reasonable time at a board office which is convenient to the taxpayer.",
    "(b) The hearing may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any hearing that he or she has a right to have present at the hearing his or her attorney, accountant, or other designated agent."]
  -- CA:7091@RTC7091.200010526
  | .ca7091 =>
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
  -- CA:7092@RTC7092.198815741
  | .ca7092 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include sales and use tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
end TaxLaw.StateProcedureVendorEventsAndFarmSalesLaw
