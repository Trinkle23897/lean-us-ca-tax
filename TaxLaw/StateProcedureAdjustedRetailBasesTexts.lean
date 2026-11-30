import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureAdjustedRetailBasesLaw
open Lean

inductive Code where
  | ca6011x1
  | ca6012x1
  | ca6012x3v20253546
  | ca6012x3v20253547
  | ca6012x6
  | ca6012x7
  | ca6012x2
  | ca6012x8
  | ca6012x9
  | ca6276x1
  | ca6902x1
  | ca6092x5
  | ca6273
  | ca6275
  | ca6277
  | ca6282
  | ca6283
  | ca6285
  | ca6292
  | ca6293
  | ca6294
  | ca6295
  | ca5801
  | ca5802
  | ca5803
  | ca5805
  | ca5812
  | ca5813
  | ca5814
  | ca5825
  | ca5830
  | ca5831
  | ca5832
  | ca5901
  | ca5904
  | ca5905
  | ca5906
  | ca5911
  | ca5909
  | ca6201x7
  | ca6051x1
  | ca6051x15
  | ca6051x2
  | ca6051x4
  | ca6051x45
  | ca6051x5
  | ca6201x1
  | ca6201x15
  | ca6201x2
  | ca6201x4
  | ca6201x45
  | ca6201x5
  | ca6051x8
  | ca6201x8
  | ca6357x1
  | ca6357x3
  | ca6006v19879153
  | ca6006v2026232
  | ca6010v19879154
  | ca6010v2026235
  | ca6009v2026233
  | ca6016v2026239
  | ca6010x9v198212742
  | ca6010x9v2026238
  | ca6016x1
  | ca6016x2
  | ca6006x5
  | ca6007
  | ca6009x2
  | ca6014
  | ca6015
  | ca6021
  | ca6011
  | ca6012
  | ca6245x5
  | ca6010x3
  | ca6010x30
  | ca6010x50
  | ca6010x6
  | ca6010x65
  | ca6010x8v20252116
  | ca6010x8v20252117
  | ca6010x10
  | ca6010x15
  | ca6018
  | ca6018x1
  | ca6018x10
  | ca6018x2
  | ca6018x6
  | ca6026
  | ca6027
  | ca6029
  | ca6031
  | ca6041
  | ca6041x2
  | ca6041x5
  | ca6041x6
  | ca6044
  | ca6047
  | ca6049x5
  | ca6203v20113132
  | ca6203v2019345
  | ca6203v201954
  | ca6203x1
  | ca6202
  | ca6202x7
  | ca6225v20233551
  | ca6225v20233552
  | ca6066
  | ca6066x3
  | ca6070x5
  | ca6071x1
  | ca6072
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca6011x1 => "6011.1"
  | .ca6012x1 => "6012.1"
  | .ca6012x3v20253546 => "CA:6012.3@RTC6012.3.20253546"
  | .ca6012x3v20253547 => "CA:6012.3@RTC6012.3.20253547"
  | .ca6012x6 => "6012.6"
  | .ca6012x7 => "6012.7"
  | .ca6012x2 => "6012.2"
  | .ca6012x8 => "6012.8"
  | .ca6012x9 => "6012.9"
  | .ca6276x1 => "6276.1"
  | .ca6902x1 => "6902.1"
  | .ca6092x5 => "6092.5"
  | .ca6273 => "6273"
  | .ca6275 => "6275"
  | .ca6277 => "6277"
  | .ca6282 => "6282"
  | .ca6283 => "6283"
  | .ca6285 => "6285"
  | .ca6292 => "6292"
  | .ca6293 => "6293"
  | .ca6294 => "6294"
  | .ca6295 => "6295"
  | .ca5801 => "5801"
  | .ca5802 => "5802"
  | .ca5803 => "5803"
  | .ca5805 => "5805"
  | .ca5812 => "5812"
  | .ca5813 => "5813"
  | .ca5814 => "5814"
  | .ca5825 => "5825"
  | .ca5830 => "5830"
  | .ca5831 => "5831"
  | .ca5832 => "5832"
  | .ca5901 => "5901"
  | .ca5904 => "5904"
  | .ca5905 => "5905"
  | .ca5906 => "5906"
  | .ca5911 => "5911"
  | .ca5909 => "5909"
  | .ca6201x7 => "6201.7"
  | .ca6051x1 => "6051.1"
  | .ca6051x15 => "6051.15"
  | .ca6051x2 => "6051.2"
  | .ca6051x4 => "6051.4"
  | .ca6051x45 => "6051.45"
  | .ca6051x5 => "6051.5"
  | .ca6201x1 => "6201.1"
  | .ca6201x15 => "6201.15"
  | .ca6201x2 => "6201.2"
  | .ca6201x4 => "6201.4"
  | .ca6201x45 => "6201.45"
  | .ca6201x5 => "6201.5"
  | .ca6051x8 => "6051.8"
  | .ca6201x8 => "6201.8"
  | .ca6357x1 => "6357.1"
  | .ca6357x3 => "6357.3"
  | .ca6006v19879153 => "CA:6006@RTC6006.19879153"
  | .ca6006v2026232 => "CA:6006@RTC6006.2026232"
  | .ca6010v19879154 => "CA:6010@RTC6010.19879154"
  | .ca6010v2026235 => "CA:6010@RTC6010.2026235"
  | .ca6009v2026233 => "CA:6009@RTC6009.2026233"
  | .ca6016v2026239 => "CA:6016@RTC6016.2026239"
  | .ca6010x9v198212742 => "CA:6010.9@RTC6010.9.198212742"
  | .ca6010x9v2026238 => "CA:6010.9@RTC6010.9.2026238"
  | .ca6016x1 => "6016.1"
  | .ca6016x2 => "6016.2"
  | .ca6006x5 => "6006.5"
  | .ca6007 => "6007"
  | .ca6009x2 => "6009.2"
  | .ca6014 => "6014"
  | .ca6015 => "6015"
  | .ca6021 => "6021"
  | .ca6011 => "6011"
  | .ca6012 => "6012"
  | .ca6245x5 => "6245.5"
  | .ca6010x3 => "6010.3"
  | .ca6010x30 => "6010.30"
  | .ca6010x50 => "6010.50"
  | .ca6010x6 => "6010.6"
  | .ca6010x65 => "6010.65"
  | .ca6010x8v20252116 => "CA:6010.8@RTC6010.8.20252116"
  | .ca6010x8v20252117 => "CA:6010.8@RTC6010.8.20252117"
  | .ca6010x10 => "6010.10"
  | .ca6010x15 => "6010.15"
  | .ca6018 => "6018"
  | .ca6018x1 => "6018.1"
  | .ca6018x10 => "6018.10"
  | .ca6018x2 => "6018.2"
  | .ca6018x6 => "6018.6"
  | .ca6026 => "6026"
  | .ca6027 => "6027"
  | .ca6029 => "6029"
  | .ca6031 => "6031"
  | .ca6041 => "6041"
  | .ca6041x2 => "6041.2"
  | .ca6041x5 => "6041.5"
  | .ca6041x6 => "6041.6"
  | .ca6044 => "6044"
  | .ca6047 => "6047"
  | .ca6049x5 => "6049.5"
  | .ca6203v20113132 => "CA:6203@RTC6203.20113132"
  | .ca6203v2019345 => "CA:6203@RTC6203.2019345"
  | .ca6203v201954 => "CA:6203@RTC6203.201954"
  | .ca6203x1 => "6203.1"
  | .ca6202 => "6202"
  | .ca6202x7 => "6202.7"
  | .ca6225v20233551 => "CA:6225@RTC6225.20233551"
  | .ca6225v20233552 => "CA:6225@RTC6225.20233552"
  | .ca6066 => "6066"
  | .ca6066x3 => "6066.3"
  | .ca6070x5 => "6070.5"
  | .ca6071x1 => "6071.1"
  | .ca6072 => "6072"

def Code.words : Code → List String
  -- CA:6011.1@RTC6011.1.19824061
  | .ca6011x1 =>
    ["(a) Notwithstanding Section 6011, “sales price” from the sale of tangible personal property by consumer cooperatives, as defined in subdivision (b), shall not include the value of initial or periodic membership fees and the value of labor performed in lieu of, or as part of, monthly membership fees; provided, the exclusion authorized by this section shall not be interpreted to permit consumer cooperatives to exclude from “sales price” the cost of the property sold.",
    "(b) As used in this section, consumer cooperative means a corporation or group of persons composed of ultimate producers or consumers, or both, organized for the purpose of conducting any lawful business primarily for the mutual benefit of its shareholders who may be natural or legal persons, and the earnings, savings, or benefits of which are used for the general welfare of the shareholders or patrons or are distributed in the form of cash, stock, evidences of indebtedness, goods, or services, proportionately and equitably among the persons for which it does business upon the basis of the amount of their transactions or participation in production, or both. However, any such corporation may pay out of its net surplus earnings, savings, or benefits, not to exceed 5 percent interest upon its capital stock."]
  -- CA:6012.1@RTC6012.1.19824061.5
  | .ca6012x1 =>
    ["(a) Notwithstanding Section 6012, “gross receipts” from the sale of tangible personal property by consumer cooperatives, as defined in subdivision (b), shall not include the value of initial or periodic membership fees and the value of labor performed in lieu of, or as part of, monthly membership fees; provided, the exclusion authorized by this section shall not be interpreted to permit consumer cooperatives to exclude from “gross receipts” the cost of the property sold.",
    "(b) As used in this section, consumer cooperative means a corporation or group of persons composed of ultimate producers or consumers, or both, organized for the purpose of conducting any lawful business primarily for the mutual benefit of its shareholders who may be natural or legal persons, and the earnings, savings, or benefits of which are used for the general welfare of the shareholders or patrons or are distributed in the form of cash, stock, evidences of indebtedness, goods, or services, proportionately and equitably among the persons for which it does business upon the basis of the amount of their transactions or participation in production, or both. However, any such corporation may pay out of its net surplus earnings, savings, or benefits, not to exceed 5 percent interest upon its capital stock."]
  -- CA:6012.3@RTC6012.3.20253546
  | .ca6012x3v20253546 =>
    ["(a) For purposes of this part, “gross receipts” and “sales price” do not include that portion of the sales price returned to the purchaser of a used motor vehicle or the purchase price for the purchase of a contract cancellation option pursuant to Section 11713.21 of the Vehicle Code.",
    "(b) This section shall remain in effect only until October 1, 2026, and as of that date is repealed."]
  -- CA:6012.3@RTC6012.3.20253547
  | .ca6012x3v20253547 =>
    ["(a) For purposes of this part, “gross receipts” and “sales price” do not include that portion of the sales price returned to the purchaser of a used motor vehicle or any restocking fees pursuant to Section 1784.43 of the Civil Code.",
    "(b) This section shall become operative October 1, 2026."]
  -- CA:6012.6@RTC6012.6.19907631
  | .ca6012x6 =>
    ["(a) For the purposes of this part, “gross receipts” from the sale of a factory-built school building, and the “sales price” of a factory-built school building, sold or stored, used, or otherwise consumed in this state shall be 40 percent of the sales price of the factory-built school building to the consumer.",
    "(b) For purposes of this section, “factory-built school building” means any building designed in compliance with state laws for school construction and approved by the structural safety section in the office of the State Architect, which is either wholly manufactured or is in substantial part manufactured at an offsite location, to be assembled, erected, or installed on a site owned or leased by a school district or a community college district.",
    "(c) For purposes of this section, the place of sale or purchase of a factory-built school building is the place of business of the retailer of the factory-built school building as provided in Section 7205, regardless of whether sale of the building includes installation or whether the building is placed upon a permanent foundation."]
  -- CA:6012.7@RTC6012.7.198012462
  | .ca6012x7 =>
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
  -- CA:6012.2@RTC6012.2.198515392
  | .ca6012x2 =>
    ["(a) For purposes of this part, “gross receipts” from the sale of a used mobilehome, as defined in Section 18014 of the Health and Safety Code, and the “sales price” of a used mobilehome, sold or stored, used, or otherwise consumed in this state shall be based on the current value of the used mobilehome as specified by a recognized value guide, whenever a registered or legal owner sells a used mobilehome through a person licensed under the Health and Safety Code as a dealer and not on the dealer’s own account or through a licensed real estate broker acting pursuant to Section 10131.6 of the Business and Professions Code, or whenever a purchaser of a used mobilehome is required to pay the use tax to the Department of Housing and Community Development. If the value guide does not specify the model or manufacturer of a used mobilehome, the value of the used mobilehome shall be established by reference to the highest value in the value guide according to age and size or the actual sales price, whichever is less. If the actual sales price of a used mobilehome is less than the current value specified in the value guide, the “sales price” and “gross receipts” shall be based on the actual sales price of the mobilehome as evidenced by purchase documents. The State Board of Equalization shall approve the value guides for use within this state through regulation.",
    "(b) For the purposes of this part, “gross receipts” from the sale of a mobilehome, whether new or used, shall exclude the amount of separately stated escrow fees on the sale of such mobilehome.",
    "(c) For the purposes of this section, the “actual sales price” means the total contract price, including, but not limited to, the value of the mobilehome, in place location, awning, skirting, carport, patio, landscaping, shrubs, unattached furnishings, or other items not part of the mobilehome, and documentation fees."]
  -- CA:6012.8@RTC6012.8.198660816
  | .ca6012x8 =>
    ["(a) For the purposes of this part, “gross receipts” from the sale of a new mobilehome, and the “sales price” of a new mobilehome sold or stored, used, or otherwise consumed in this state shall be 75 percent of the sales price of the mobilehome to the retailer, if the mobilehome is sold by the retailer to the purchaser for installation on a foundation system pursuant to Section 18551 of the Health and Safety Code for occupancy as a residence, and is thereafter subject to property taxation. The retailer shall be considered to be the consumer for purposes of this part if the sale by the retailer would otherwise have been subject to sales tax and if the retailer is not also the manufacturer of the mobilehome. If the retailer of the mobilehome is the manufacturer, tax shall be measured by an amount equal to 75 percent of the sales price at which a similar mobilehome ready for installation would be sold by the manufacturer to a retailer-consumer in this state.",
    "Notwithstanding any other provision of this part, a retailer may give a resale certificate for the purchase by the retailer of such a mobilehome and shall report the gross receipts or sales price from the purchase with the return for the period during which the mobilehome is sold to the purchaser for installation for occupancy as a residence.",
    "Notwithstanding any other provision of this part, any retailer who is a licensed mobilehome dealer under Section 18002.6 of the Health and Safety Code is a retailer-consumer regardless of whether or not it installs the mobilehome on a foundation system as an improvement to realty. The licensed dealer may give a resale certificate for the purchase of such a mobilehome, and shall report the gross receipts or sales price from the purchase with the return for the period during which the mobilehome is installed by the licensed dealer for occupancy as a residence.",
    "(b) For purposes of this section, a “mobilehome” is defined in Sections 18008 and 18211 of the Health and Safety Code.",
    "(c) If a purchaser certifies in writing to a retailer that the mobilehome purchased will be consumed in a manner or for a purpose entitling the retailer to exclude 25 percent of the gross receipts or sales price to the retailer from the measure of tax, and uses the property in some other manner or for some other purpose which would not be subject to any other exclusion or exemption under this part, the purchaser shall be liable for payment of tax measured by the amount of the sales price to the purchaser less an amount equal to 75 percent of the gross receipts or sales price of the mobilehome to the retailer.",
    "(d) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state of any used mobilehome, the initial retail sale of which qualified for the partial exemption from tax provided for by this section."]
  -- CA:6012.9@RTC6012.9.1980114946
  | .ca6012x9 =>
    ["(a) For the purposes of this part, “gross receipts” from the sale of a new mobilehome, and the “sales price” of a new mobilehome sold or stored, used or otherwise consumed in this state shall be 75 percent of the sales price of the mobilehome to the retailer, if such mobilehome is sold by the retailer to the purchaser for installation for occupancy as a residence pursuant to the requirements of Section 18613 of the Health and Safety Code, and is thereafter subject to property taxation. The retailer shall be considered to be the consumer for purposes of this part if the sale by the retailer would otherwise have been subject to sales tax and if the retailer is not also the manufacturer of the mobilehome. If the retailer of the mobilehome is the manufacturer, tax shall be measured by an amount equal to 75 percent of the sales price at which a similar mobilehome ready for installation would be sold by the manufacturer to a retailer-consumer in this state.",
    "Notwithstanding any other provision of this part, a retailer may give a resale certificate for the purchase by the retailer of such a mobilehome and shall report the gross receipts or sales price from such purchase with the return for the period during which the mobilehome is sold to the purchaser for installation for occupancy as a residence.",
    "(b) For the purpose of this section, a “mobilehome” is defined in Sections 18008 and 18211 of the Health and Safety Code.",
    "(c) If a purchaser certifies in writing to a retailer that the mobilehome purchased will be consumed in a manner or for a purpose entitling the retailer to exclude 25 percent of the gross receipts or sales price to the retailer from the measure of tax, and uses the property in some other manner or for some other purpose which would not be subject to any other exclusion or exemption under this part, the purchaser shall be liable for payment of tax measured by the amount of the sales price to the purchaser less an amount equal to 75 percent of the gross receipts or sales price of the mobilehome to the retailer.",
    "(d) There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and the storage, use, or other consumption in this state of any used mobilehome, the initial retail sale of which qualified for the partial exemption from tax provided for by this section."]
  -- CA:6276.1@RTC6276.1.198515394
  | .ca6276x1 =>
    ["(a) For purposes of Section 6276, “sales price” of a used mobilehome, as defined in Section 18014 of the Health and Safety Code shall be based on the current value of the used mobilehome as specified by a recognized value guide. If the value guide does not specify the model or manufacturer of a used mobilehome the value of the used mobilehome shall be established by reference to the highest value in the value guide according to age and size or the actual sales price, whichever is less. If the actual sales price of a used mobilehome is less than the current value specified in the value guide, the “sales price” shall be based on the actual sales price of the mobilehome as evidenced by the purchase documents. The State Board of Equalization shall approve the value guides for use within this state through regulation.",
    "(b) For purposes of Section 6276, “sales price” of a mobilehome, whether new or used, shall exclude the amount of separately stated escrow fees on the sale of the mobilehome.",
    "(c) For the purposes of this section, the “actual sales price” means the total contract price, including, but not limited to, the value of the mobilehome, its in place location value, awning, skirting, carport, patio, landscaping, shrubs, unattached furnishings, or other items not part of the mobilehome, and documentation fees."]
  -- CA:6902.1@RTC6902.1.19817811
  | .ca6902x1 =>
    ["(a) Upon receipt of proof to its satisfaction that, in connection with the sale, through a dealer and not on the dealer’s own account, of a used mobilehome on which the registration was transferred during the period from January 1, 1977 to January 1, 1980, and on which use tax has been paid on items not part of a mobilehome as a vehicle as set forth in Sections 6012.2 and 6276.1, the State Board of Equalization shall refund such overpayment to the purchaser of the mobilehome.",
    "(b) Notwithstanding the provisions of Section 6902, any purchaser entitled to a refund pursuant to subdivision (a) may file a claim for refund until December 31, 1982."]
  -- CA:6092.5@RTC6092.5.20127561
  | .ca6092x5 =>
    ["(a) Every qualified person making any sale of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of any salvage certificate vehicle as defined in Section 11515 of the Vehicle Code, is presumed to be making a sale at retail and not a sale for resale. The presumption may be rebutted by taking a resale certificate from any of the following:",
    "(1) A person that certifies it is licensed, registered, regulated, or certificated under the Health and Safety Code or the Vehicle Code as a dealer or dismantler.",
    "(2) A person that certifies it is licensed, registered, regulated, or certificated under the Business and Professions Code as an automotive repair dealer, or is qualified as a scrap metal processor as described in the Vehicle Code.",
    "(3) A person that certifies it is licensed, registered, regulated, certificated, or otherwise authorized by another state, country, or jurisdiction to do business as a dealer, dismantler, automotive repairer, or scrap metal processor.",
    "(b) A qualified person shall not accept a resale certificate from any person except as provided in subdivision (a).",
    "(c) (1) In addition to the requirements of Sections 6093 and 6243, the certificate shall include the license or registration number of the dealer, dismantler, or automotive repair dealer, as applicable. If the purchaser is not required to hold a seller’s permit because the purchaser makes no sales in this state, the purchaser must include on the certificate a sufficient explanation as to the reason the purchaser is not required to hold a California seller’s permit in lieu of the seller’s permit number. The certificate issued by a purchaser pursuant to this section shall be substantially in such form as the board may prescribe.",
    "(2) A qualified person that does not timely obtain a resale certificate as provided in this section may use alternative methods as prescribed by the board to rebut the presumption provided in subdivision (a).",
    "(d) For the purposes of this section, a “qualified person” means a person making a sale at auction or a dismantler licensed under the Vehicle Code."]
  -- CA:6273@RTC6273.19711634
  | .ca6273 =>
    ["“Vessel” means any boat, ship, barge, craft, or floating thing designed for navigation in the water except:",
    "(a) A seaplane,",
    "(b) A watercraft specifically designed to operate on a permanently fixed course, the movement of which is restricted to or guided on such permanently fixed course by means of a mechanical device on a fixed track or arm to which the watercraft is attached or by which the watercraft is controlled, or by means of a mechanical device attached to the watercraft itself,",
    "(c) A watercraft of a type designed to be propelled solely by oars or paddles,",
    "(d) A watercraft of eight feet or less in length of a type designed to be propelled by sail.",
    "A motor or other component of a vessel, whether or not detachable, shall be deemed to be part of the vessel when sold therewith."]
  -- CA:6275@RTC6275.20008616
  | .ca6275 =>
    ["(a) Every person making any retail sale of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of a vessel or an aircraft as defined in this article, is a retailer for the purposes of this part of the vehicle, vessel, or aircraft, regardless of whether he or she is a retailer by reason of other provisions of this part, unless another person is the retailer, as provided in subdivision (b).",
    "(b) Every person, licensed or certificated under the Health and Safety Code or the Vehicle Code as a dealer, is the retailer of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code or of a vehicle required to be registered under the Vehicle Code or subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, when a retail sale of the vehicle is made through him or her and that person provides to the Department of Housing and Community Development or the Department of Motor Vehicles a notice of transfer with respect to the vehicle pursuant to Section 18080.5 of the Health and Safety Code or Section 5901 or Section 38200 of the Vehicle Code. That person shall hold a seller’s permit and remit tax to the board with respect to those sales in the same manner as a dealer licensed or certificated under the Vehicle Code and making sales on his or her own account. For purposes of this subdivision, “sale” does not include a lease."]
  -- CA:6277@RTC6277.19761284
  | .ca6277 =>
    ["There shall be a presumption that a transfer of a vehicle to a lessee by a lessor, as defined in Section 372 of the Vehicle Code, was a sale for resale if the lessee transfers title and registration to a third party within 10 days from the date the lessee acquired title from the lessor at the expiration or termination of a lease. The presumption may be rebutted by evidence that the sale was not for resale prior to use.",
    "It is the intent of the Legislature in enacting this section to recognize the delay in processing documents when a lessee wishes to transfer title of a leased vehicle to a third party at the expiration or termination of a lease rather than acquiring a vehicle for his or her own use.",
    "This section does not provide an exemption for any use by a lessee after the expiration or termination of a lease."]
  -- CA:6282@RTC6282.198312861
  | .ca6282 =>
    ["There are exempted from the computation of the amount of the sales tax the gross receipts from sales of mobilehomes or commercial coaches required to be annually registered under the Health and Safety Code or vehicles required to be registered under the Vehicle Code when the retailer is other than a person licensed or certificated pursuant to the Health and Safety Code or the Vehicle Code as a manufacturer, remanufacturer, dealer, dismantler, or lessor-retailer, subject to Section 11615.5 of the Vehicle Code.",
    "This exemption does not extend to the rentals payable under a lease of tangible personal property."]
  -- CA:6283@RTC6283.19955558
  | .ca6283 =>
    ["(a) There are exempted from the computation of the amount of the sales tax the gross receipts from the sale in this state of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or of a vessel or of an aircraft when the retailer is other than a person required to hold a seller’s permit pursuant to Article 2 (commencing with Section 6066) of Chapter 2 by reason of the number, scope, and character of his or her sales of those vehicles, vessels, or of aircraft, as the case may be.",
    "(b) The exemption provided in subdivision (a) shall not apply to either of the following:",
    "(1) Any sale of a vehicle required to be identified under Division 16.5 (commencing with Section 38000) of the Vehicle Code when the retailer is a person licensed or certificated pursuant to the Vehicle Code as a manufacturer, remanufacturer, dealer, or dismantler.",
    "(2) Any sale of a vessel or an aircraft when a broker arranges the sale between two private parties and the broker collects sales tax reimbursement on the transaction."]
  -- CA:6285@RTC6285.20008616.1
  | .ca6285 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code, or of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of a vessel or an aircraft, when either of the following occurs:",
    "(a) The person selling the property is either the parent, grandparent, child, grandchild, or spouse, or the brother or sister if the sale between that brother or sister is between two minors related by blood or adoption, of the purchaser, and the person selling is not engaged in the business of selling the type of property for which the exemption is claimed.",
    "(b) The sale is to a revocable trust in which all of the following occur:",
    "(1) The seller has an unrestricted power to revoke the trust.",
    "(2) The sale does not result in any change in the beneficial ownership of the property.",
    "(3) The trust provides that upon revocation the property will revert wholly to the seller.",
    "(4) The only consideration for the sale is the assumption by the trust of an existing loan for which the tangible personal property being transferred is the sole collateral for the assumed loan."]
  -- CA:6292@RTC6292.19912362
  | .ca6292 =>
    ["(a) Except when the sale is by lease, when a mobilehome or commercial coach required to be registered annually under the Health and Safety Code or a vehicle required to be registered under the Vehicle Code is sold at retail by other than a person licensed or certificated pursuant to the Health and Safety Code or the Vehicle Code as a manufacturer, remanufacturer, dealer, dismantler, or lessor-retailer, subject to Section 11615.5 of the Vehicle Code, the retailer is not required or authorized to collect the use tax from the purchaser, but the purchaser of the vehicle shall pay the use tax to the Department of Housing and Community Development acting for and on behalf of the board pursuant to Section 18123 of the Health and Safety Code or to the Department of Motor Vehicles acting for and on behalf of the board pursuant to Section 4750.5 of the Vehicle Code.",
    "(b) If the purchaser makes an application to either department which is not timely, and is subject to penalty because of delinquency in effecting registration or transfer of registration of the vehicle, he or she then becomes liable also for penalty as specified in Section 6591, but no interest shall accrue.",
    "(c) Application to the appropriate department by the purchaser relieves the purchaser of the obligation to file a return with the board under Section 6452.",
    "(d) If the purchaser does not make application to either department, or does not pay the amount of use tax due, or files a return with the board under Section 6455 which is not timely, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451)."]
  -- CA:6293@RTC6293.20008616.3
  | .ca6293 =>
    ["(a) Except when the sale is by lease, when a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, is sold at retail by other than a person licensed or certificated pursuant to the Vehicle Code as a manufacturer, remanufacturer, dealer, dismantler, or lessor-retailer, subject to Section 11615.5 of the Vehicle Code, or a person required to hold a seller’s permit pursuant to Article 2 (commencing with Section 6066) of Chapter 2 by reason of the number, scope, and character of his or her sales of those vehicles, the retailer is not required or authorized to collect the use tax from the purchaser, but the purchaser of the vehicle shall pay the use tax to the Department of Motor Vehicles acting for and on behalf of the board pursuant to Section 38211 of the Vehicle Code.",
    "(b) If the purchaser makes an application to that department which is not timely, and is subject to penalty because of delinquency in effecting identification or transfer of ownership of the vehicle, he or she then becomes liable also for penalty as specified in Section 6591 of this code, but no interest shall accrue.",
    "(c) Application to that department by the purchaser relieves the purchaser of the obligation to file a return with the board under Section 6452.",
    "(d) If the purchaser does not make application to that department, or does not pay the amount of use tax due, or files a return with the board under Section 6455 which is not timely, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451)."]
  -- CA:6294@RTC6294.19826651
  | .ca6294 =>
    ["(a) When an undocumented vessel required to be registered under the Vehicle Code is sold at retail by other than a person holding a seller’s permit and regularly engaged in the business of selling vessels, the retailer is not required or authorized to collect the use tax from the purchaser, but the purchaser of the vessel must pay the use tax to the Department of Motor Vehicles acting for, and on behalf of, the board pursuant to Section 9928 of the Vehicle Code.",
    "(b) If the purchaser makes an application to the department which is not timely, and is subject to penalty because of delinquency in effecting registration or transfer of registration of the undocumented vessel, he or she then becomes liable also for penalty as specified in Section 6591, but no interest shall accrue.",
    "(c) Application to the department by the purchaser shall relieve the purchaser of the obligation to file a return with the board under Section 6452.",
    "(d) If the purchaser does not make application to either department, or does not pay the amount of use tax due, or files a return with the board under Section 6455 which is not timely, interest and penalties shall apply with respect to the unpaid amount as provided in Chapter 5 (commencing with Section 6451)."]
  -- CA:6295@RTC6295.2025172
  | .ca6295 =>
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
  -- CA:5801@RTC5801.200277536
  | .ca5801 =>
    ["(a) As used in Part 0.5 (commencing with Section 50), Part 1 (commencing with Section 101), Part 2 (commencing with Section 201), and this part, “manufactured home” means a manufactured home as defined in Section 18007 of the Health and Safety Code or a mobilehome as defined in Section 18008 of the Health and Safety Code which:",
    "(1) Was first sold new on or after July 1, 1980.",
    "(2) Was, at the request of the owner, and following his or her notification of the Department of Housing and Community Development and the assessor, made subject to taxation under this part.",
    "(b) (1) “Manufactured home,” as used in this part, does not include a manufactured home which has become real property by being affixed to land on a permanent foundation system pursuant to Section 18551 of the Health and Safety Code and is taxed as all other real property is taxed.",
    "(2) Except as provided in paragraph (1), a manufactured home, otherwise subject to taxation pursuant to this part, shall not be classified as real property for property taxation purposes that would be excluded from taxation pursuant to this part."]
  -- CA:5802@RTC5802.200277536.5
  | .ca5802 =>
    ["(a) Except as provided in subdivisions (b), (c), and (d), “base year value” as used in this part means the full cash value of a manufactured home on the date the manufactured home is purchased or changes ownership. If the manufactured home undergoes any new construction after it is purchased or changes ownership, the base year value of the new construction is its full cash value on the date on which the new construction is completed, and if uncompleted, on the lien date.",
    "(b) The base year value of a manufactured home for which the license fee is delinquent shall be its full cash value on the lien date for the fiscal year in which it is first enrolled.",
    "(c) The base year value of a manufactured home converted pursuant to Section 18119 of the Health and Safety Code from taxation under Part 5 (commencing with Section 10701) of Division 2 to taxation under this part shall be its full cash value on the lien date for the fiscal year in which that manufactured home is first enrolled. A manufactured home that has been converted is not subject to supplemental assessment pursuant to Section 75.5 by reason of the conversion.",
    "(d) The base year value of a manufactured home that changes ownership in the same calendar year after a conversion in the same calendar year, shall be its full cash value on the date of the change in ownership and its value shall be enrolled on the next lien date. The change in ownership is not subject to supplemental assessment as provided in Section 75.5.",
    "(e) This section shall become operative on January 1, 1999."]
  -- CA:5803@RTC5803.200759621
  | .ca5803 =>
    ["(a) “Full cash value” means the “full cash value” or the “fair market value,” as determined pursuant to Section 110, of a manufactured home similarly equipped and installed, including any value attributable to a manufactured home accessory building or structure as defined in Section 18008.5 of the Health and Safety Code which is sold along with the manufactured home, giving recognition, however, to the exemption provided in subdivision (m) of Section 3 of Article XIII of the Constitution.",
    "(b) The Legislature finds and declares that, because owners of manufactured homes subject to property taxation on rented or leased land do not own the land on which the manufactured home is located and are subject to having the manufactured home removed upon termination of tenancy, “full cash value” for purposes of subdivision (a) does not include any value attributable to the particular site where the manufactured home is located on rented or leased land which would make the sale price of the manufactured home at that location different from its price at some other location on rented or leased land. In determining the “full cash value” of a manufactured home on rented or leased land, the assessor shall take into consideration, among other relevant factors, cost data issued pursuant to Section 401.5 or sales prices listed in recognized value guides for manufactured homes, including, but not limited to, the National Automobile Dealers Association’s Manufactured Housing Appraisal Guide."]
  -- CA:5805@RTC5805.19917967
  | .ca5805 =>
    ["(a) Notwithstanding any other provision of law, manufactured home accessories, as defined in Section 18008.5 of the Health and Safety Code, installed on a rented or leased lot with a manufactured home first sold prior to January 1, 1977, and which were subject to the state vehicle license fee, shall not be subject to local property taxation, unless the manufactured home is also subject to local property taxation pursuant to this part or the accessory is permanently affixed to the land, such as on a foundation.",
    "(b) In accordance with subdivision (a), manufactured home accessories installed on a rented or leased lot with a manufactured home first sold prior to January 1, 1977, shall be presumed subject to the state vehicle license fee. This presumption may be rebutted by evidence that an accessory was not included in the vehicle license fee base for the manufactured home or was not otherwise subject to the vehicle license fee."]
  -- CA:5812@RTC5812.200277539
  | .ca5812 =>
    ["(a) The base year value of a manufactured home which is purchased or which changed ownership shall be entered on the roll for the lien date next succeeding the date of the purchase or change in ownership. The value of any new construction shall be entered on the roll for the lien date next succeeding the date of completion of the new construction. The value of new construction in progress on the lien date shall be entered on the roll as of the lien date.",
    "(b) Except as provided in subdivisions (c) and (d) of Section 5802, a manufactured home that has changed ownership or had new construction completed is subject to supplemental assessment as provided in Section 75.5."]
  -- CA:5813@RTC5813.200277540
  | .ca5813 =>
    ["For each lien date after the lien date for which the base year value is determined, the taxable value of a manufactured home shall be the lesser of:",
    "(a) Its base year value, compounded annually since the base year by an inflation factor, which shall be the percentage change in the cost of living, as defined in Section 51, provided, that any percentage increase shall not exceed 2 percent of the prior year’s value; or",
    "(b) Its full cash value, as defined in Section 5803, as of the lien date, taking into account reductions in value due to damage, destruction, depreciation, obsolescence, or other factors causing a decline in value; or",
    "(c) If the manufactured home is damaged or destroyed by disaster, misfortune, or calamity, its value determined pursuant to (b) shall be its base year value until the manufactured home is restored, repaired or reconstructed or other provisions of law require establishment of a new base year value."]
  -- CA:5814@RTC5814.20014078
  | .ca5814 =>
    ["(a) For purposes of this part, “change in ownership” and “purchase” shall have the same meanings as provided in Sections 60 to 68, inclusive, to the extent applicable. The operative dates of those sections shall be controlling in the determination of whether a change in ownership or purchase of a manufactured home has occurred.",
    "(b) As used in Sections 60 to 68, inclusive, the term “real property” includes a manufactured home that is subject to tax under this part."]
  -- CA:5825@RTC5825.199179614
  | .ca5825 =>
    ["(a) “Newly constructed” and “new construction” means:",
    "(1) Any substantial addition to a manufactured home since the last lien date; and",
    "(2) Any alteration of the manufactured home which constitutes a major rehabilitation thereof or which converts the property to a different use.",
    "(b) Any rehabilitation, renovation, or modernization which converts a manufactured home to the substantial equivalent of a new manufactured home is a major rehabilitation of that manufactured home.",
    "(c) Notwithstanding subdivisions (a) and (b), if a manufactured home has been damaged or destroyed by misfortune or calamity, “newly constructed” and “new construction” does not mean any timely reconstruction or replacement of the manufactured home, or portion thereof, where the manufactured home after reconstruction or replacement is substantially equivalent to the manufactured home prior to damage or destruction. Any reconstruction or replacement of a manufactured home, or portion thereof, which is not substantially equivalent to the damaged or destroyed manufactured home, shall be deemed to be new construction and only that portion which exceeds substantially equivalent reconstruction or replacement shall have a new base year value determined pursuant to Section 110.1.",
    "If a manufactured home, subject to vehicle license and registration fees pursuant to Article 6 (commencing with Section 18114) of Chapter 8 of Part 2 of Division 13 of the Health and Safety Code, is destroyed or damaged by misfortune or calamity and is replaced by a substantially equivalent manufactured home subject to local property taxation, the assessor shall determine a base year value for that replacement manufactured home so that the property taxes levied, after adjustment for any applicable exemption, shall be the same amount as the vehicle license and registration fees for the previous manufactured home for the year prior to its destruction or damage.",
    "(d) Notwithstanding subdivisions (a) and (b), if a manufactured home, subject to vehicle license and registration fees pursuant to Article 6 (commencing with Section 18114) of Chapter 8 of Part 2 of Division 13 of the Health and Safety Code is taken by eminent domain, acquired by a public entity, or subject to any governmental action resulting in a judgment of inverse condemnation, “newly constructed” and “new construction” shall not mean any timely replacement of that manufactured home.",
    "If a manufactured home, subject to vehicle license and registration fees pursuant to Article 6 (commencing with Section 18114) of Chapter 8 of Part 2 of Division 13 of the Health and Safety Code, is taken by eminent domain, acquired by a public entity, or subject to any governmental action resulting in a judgment of inverse condemnation, and is replaced by a comparable manufactured home subject to local property taxation, the assessor shall determine a base year value for the replacement manufactured home so that the property taxes levied, after adjustment for any applicable exemption, shall be the same amount as the vehicle license and registration fees for the previous manufactured home in the year that manufactured home was taken, acquired, or adjudged to be inversely condemned.",
    "(e) The assessor shall determine the new base year value for the portion of any manufactured home which has been newly constructed. The base year value of the remainder of the manufactured home assessed, which did not undergo new construction, shall not be changed. New construction in progress on the lien date shall be appraised at its full value on such date and each lien date thereafter until the date of completion at which time the entire portion of the manufactured home which is newly constructed shall be reappraised at its full value."]
  -- CA:5830@RTC5830.199179615
  | .ca5830 =>
    ["The assessment of any manufactured home shall be entered on the secured roll and shall be subject to all provisions of law applicable to taxes on the secured roll, provided, however:",
    "(a) If the taxes on any manufactured home are not a lien on real property of the owner of the manufactured home pursuant to Section 2188.1, 2189, or 2189.3 and are unpaid when any installment of taxes on the secured roll becomes delinquent, the tax collector may use the procedures applicable to the collection of delinquent taxes on the unsecured roll; and",
    "(b) If the taxes on any manufactured home which are not a lien on real property of the owner of the manufactured home remain unpaid at the time set for the declaration of default for delinquent taxes, the taxes on the manufactured home, together with any penalties and costs which may have accrued thereon while on the secured roll, shall be transferred to the unsecured roll.",
    "(c) The taxes on manufactured homes may be paid in two installments as provided in Chapter 2.1 (commencing with Section 2700) of Part 5, notwithstanding the provisions of Section 2605 and whether or not the board of supervisors has adopted a resolution in accordance with Section 2700."]
  -- CA:5831@RTC5831.200277541
  | .ca5831 =>
    ["(a) Except as provided in subdivisions (e) and (f), the assessor shall, upon or prior to completion of the local roll, notify each assessee whose manufactured home’s taxable value has increased of the taxable value of that manufactured home as it shall appear on the completed local roll.",
    "(b) The information given by the assessor to the assessee pursuant to subdivision (a) shall include a notification of hearings by the county board of equalization or assessment appeals board, which shall include the period during which assessment protests will be accepted and the place where they may be filed. The information shall also include an explanation of the stipulation procedure set forth in Section 1607 and the manner in which the assessee may request use of this procedure.",
    "(c) The information shall be furnished by the assessor to the assessee personally or by regular United States mail directed to him or her at the latest address known to the assessor.",
    "(d) Neither the failure of the assessee to receive the information nor the failure of the assessor to so inform the assessee shall in any way affect the validity of any assessment or the validity of any taxes levied pursuant thereto.",
    "(e) This section shall not apply to annual increases in the valuation of property which reflect the inflation rate, not to exceed 2 percent, pursuant to Section 5813.",
    "(f) This section does not apply to increases in assessed value caused solely by changes in the assessment ratio provided for in Section 401."]
  -- CA:5832@RTC5832.20194883
  | .ca5832 =>
    ["(a) (1) Upon application, the county tax collector shall issue a tax clearance certificate or a conditional tax clearance certificate.",
    "(2) Any tax clearance certificate issued shall be used to permit registration of used manufactured homes and for any other purposes that may be prescribed by the Controller. The certificate may indicate that the county tax collector finds that no local property tax is due or is likely to become due, or that any applicable local property taxes have been paid or are to be paid in a manner not requiring the withholding of registration or the transfer of registration.",
    "(3) Any conditional tax clearance certificate issued shall indicate that the county tax collector finds that a tax liability exists, the amount due, and the final date that amount may be paid before a further tax liability is incurred. The certificate shall be in any form that the Controller may prescribe, and shall be executed, issued, and accepted for clearance of registration or permit issuance on the conditions which the Controller may prescribe.",
    "(b) Within five working days of receipt of the written demand for a conditional tax clearance certificate or tax clearance certificate, the county tax collector shall forward the conditional tax clearance certificate or tax clearance certificate, showing no tax liability exists, to the requesting escrow officer. In the event the final due date of the tax clearance certificate or conditional tax clearance certificate expires within 30 days of the date of its issuance, an additional conditional tax clearance certificate or tax clearance certificate shall be completed, which has a final due date of at least 30 days beyond the date of issuance. The tax collector shall not charge a fee for the issuance of a certificate unless a previously issued tax clearance certificate or conditional tax clearance certificate expires prior to the date upon which title transfers. The fee for the issuance of a subsequent certificate with respect to that manufactured home shall be an amount equal to the actual costs of preparing and processing that certificate.",
    "(c) If the tax collector fails to comply with the demand within 30 days from the date the demand is mailed, the escrow officer may close the escrow in accordance with the provisions of subdivision (m) of Section 18035 of the Health and Safety Code.",
    "(d) Notwithstanding any provisions of law requiring the tax collector to issue a tax clearance certificate or conditional tax clearance certificate within a specified period of time, when an escrow information demand is made pursuant to Section 18035 of the Health and Safety Code for a manufactured home that has not been enrolled in the county, the tax collector shall be afforded the number of working days necessary for the assessor to determine the value of the manufactured home and for the auditor to extend tax liability.",
    "(e) The issuance, alteration, forgery, or use of any tax clearance certificate or conditional certificate in a manner contrary to the requirements of the Controller constitutes a misdemeanor.",
    "(f) (1) Prior to January 1, 2021, a person with a conditional transfer of title as described in subparagraph (A) of paragraph (4) of subdivision (d) of Section 18116.1 of the Health and Safety Code may apply to the tax collector to issue either a tax liability or tax clearance certificate. The county tax collector shall issue a tax liability certificate if the person pays the taxes reasonably owed from the date of sale as shown on the conditional transfer of title, without penalties or interest, and not to exceed the amounts attributable one year prior to January 1, 2017.",
    "(2) Upon issuance of a tax clearance or liability certificate, the applicant shall be listed as the owner of record for all local property tax purposes and the home shall not be subject to lien or seizure based on any taxes, penalties, or interest as noted on the certificate issued pursuant to paragraph (1). The tax collector shall notify the assessor and other county agencies of the change.",
    "(3) This subdivision does not relieve any owner other than the applicant from tax liability, including penalties and interest, arising from nonpayment prior to the date of sale, or prohibit a county tax collector from collecting delinquent taxes, penalties, or interest due prior to the date of sale, from any owner other than the applicant."]
  -- CA:5901@RTC5901.199338710
  | .ca5901 =>
    ["The Legislature finds and declares as follows:",
    "(a) Taxes are a sensitive point of contact between citizens and their government, and disputes and disagreements often arise as a result of misunderstandings or miscommunications.",
    "(b) The dissemination of information to taxpayers regarding property taxes and the promotion of enhanced understanding regarding the property tax system will improve the relationship between taxpayers and the government.",
    "(c) The proper assessment and collection of property taxes is essential to local government and the health and welfare of the citizens of this state.",
    "(d) It is the intent of the Legislature to promote the proper assessment and collection of property taxes throughout this state by advancing, to the extent feasible, uniform practices of property tax appraisal and assessment."]
  -- CA:5904@RTC5904.199338710
  | .ca5904 =>
    ["(a) The board shall designate a “Property Taxpayers’ Advocate.” The advocate shall be responsible for reviewing the adequacy of procedures for both of the following:",
    "(1) The distribution of information regarding property tax assessment matters between and among the board, assessors, and taxpayers.",
    "(2) The prompt resolution of board, assessor, and taxpayer inquiries, and taxpayer complaints and problems.",
    "(b) The advocate shall be designated by, and report directly to, the executive officer of the board. The advocate shall at least annually report to the executive officer on the adequacy of existing procedures, or the need for additional or revised procedures, to accomplish the objectives of this part.",
    "(c) Nothing in this part shall be construed to require the board to reassign property tax program responsibilities within its existing organizational structure."]
  -- CA:5905@RTC5905.199338710
  | .ca5905 =>
    ["In addition to any other duties imposed by this part, the advocate shall periodically review and report on the adequacy of existing procedures, or the need for additional or revised procedures, with respect to the following:",
    "(a) The development and implementation of educational and informational programs on property tax assessment matters for the benefit of the board and its staff, assessors and their staffs, local boards of equalization and assessment appeals boards, and taxpayers.",
    "(b) The development and availability of property tax informational pamphlets and other written materials that explain, in simple and nontechnical language, all of the following matters:",
    "(1) Taxation of real and personal property in California.",
    "(2) Property tax exemptions.",
    "(3) Supplemental assessments.",
    "(4) Escape assessments.",
    "(5) Assessment procedures.",
    "(6) Taxpayer obligations, responsibilities, and rights.",
    "(7) Obligations, responsibilities, and rights of property tax authorities, including, but not limited to, the board and assessors.",
    "(8) Property tax appeal procedures."]
  -- CA:5906@RTC5906.199338710
  | .ca5906 =>
    ["(a) The advocate shall undertake, to the extent not duplicative of existing programs, periodic review of property tax statements and other property tax forms prescribed by the board to determine both of the following:",
    "(1) Whether the forms and their instructions promote or discourage taxpayer compliance.",
    "(2) Whether the forms or questions therein are necessary and germane to the assessment function.",
    "(b) The advocate shall undertake the review of taxpayer complaints and identify areas of recurrent conflict between taxpayers and assessment officers. This review shall include, but not be limited to, all of the following:",
    "(1) The adequacy and timeliness of board and assessor responses to taxpayers’ written complaints and requests for information.",
    "(2) The adequacy and timeliness of corrections of the assessment roll, cancellations of taxes, or issuances of refunds after taxpayers have provided legitimate and adequate information demonstrating the propriety of the corrections, cancellations, or refunds, including, but not limited to, the filing of documents required by law to claim these corrections, cancellations, or refunds.",
    "(3) The timeliness, fairness, and accessibility of hearings and decisions by the board, county boards of equalization, or assessment appeals boards where taxpayers have filed timely applications for assessment appeal.",
    "(4) The application of penalties and interest to property tax assessments or property tax bills where the penalty or interest is a direct result of the assessor’s failure to request specified information or a particular method of reporting information, or where the penalty or interest is a direct result of the taxpayer’s good faith reliance on written advice provided by the assessor or the board.",
    "(c) Nothing in this section shall be construed to modify any other provision of law or the California Code of Regulations regarding requirements or limitations with respect to the correction of the assessment roll, the cancellation of taxes, the issuance of refunds, or the imposition of penalties or interest.",
    "(d) The board shall annually conduct a public hearing, soliciting the input of assessors, other local agency representatives, and taxpayers, to address the advocate’s annual report pursuant to Section 5904, and to identify means to correct any problems identified in that report."]
  -- CA:5911@RTC5911.199338710
  | .ca5911 =>
    ["It is the intent of the Legislature in enacting this part to ensure that:",
    "(a) Taxpayers are provided fair and understandable explanations of their rights and duties with respect to property taxation, prompt resolution of legitimate questions and appeals regarding their property taxes, and prompt corrections when errors have occurred in property tax assessments.",
    "(b) The board designate a taxpayer’s advocate position independent of, but not duplicative of, the board’s existing property tax programs, to be specifically responsible for reviewing property tax matters from the viewpoint of the taxpayer, and to review and report on, and to recommend to the board’s executive officer any necessary changes with respect to, property tax matters as described in this part."]
  -- CA:5909@RTC5909.199338710
  | .ca5909 =>
    ["(a) County assessors may respond to a taxpayer’s written request for a written ruling as to property tax consequences of an actual or planned particular transaction, or as to the property taxes liability of a specified property. For purposes of statewide uniformity, county assessors may consult with board staff prior to issuing a ruling under this subdivision. Any ruling issued under this subdivision shall notify the taxpayer that the ruling represents the county’s current interpretation of applicable law and does not bind the county, except as provided in subdivision (b).",
    "(b) Where a taxpayer’s failure to timely report information or pay amounts of tax directly results from the taxpayer’s reasonable reliance on the county assessor’s written ruling under subdivision (a), the taxpayer shall be relieved of any penalties, or interest assessed or accrued, with respect to property taxes not timely paid as a direct result of the taxpayer’s reasonable reliance. A taxpayer’s failure to timely report property values or to make a timely payment of property taxes shall be considered to directly result from the taxpayer’s reasonable reliance on a written ruling from the assessor under subdivision (a) only if all of the following conditions are met:",
    "(1) The taxpayer has requested in writing that the assessor advise as to the property tax consequences of a particular transaction or as to the property taxes with respect to a particular property, and fully described all relevant facts and circumstances pertaining to that transaction or property.",
    "(2) The assessor has responded in writing and specifically stated the property tax consequences of the transaction or the property taxes with respect to the property."]
  -- CA:6201.7@RTC6201.7.2009183
  | .ca6201x7 =>
    ["(a) In addition to the taxes imposed by Section 6201 and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer for storage, use, or other consumption in this state, at the rate of 1 percent of the sales price of the property, on and after April 1, 2009.",
    "(b) This section shall cease to be operative on July 1, 2011, unless the Director of Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this section shall cease to be operative on July 1, 2012."]
  -- CA:6051.1@RTC6051.1.1989142
  | .ca6051x1 =>
    ["(a) Notwithstanding Section 6051, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 5 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on and after the operative date of this subdivision.",
    "(b) Subdivision (a) shall become operative on December 1, 1989, and shall cease to be operative on January 1, 1991.",
    "(c) The rate prescribed by Section 6051 shall be applicable on and after the first day following the date subdivision (a) ceases to be operative pursuant to subdivision (b)."]
  -- CA:6051.15@RTC6051.15.2017255
  | .ca6051x15 =>
    ["(a) Notwithstanding Section 7101 or any other law, the amount of revenues, net of refunds, collected pursuant to Section 6051 and attributable to a rate of 1.0625 percent shall, subject to subdivision (b), be deposited in the State Treasury to the credit of the Local Revenue Fund 2011, as established pursuant to Section 30025 of the Government Code, and shall be used exclusively for the public safety purposes for which that fund is created.",
    "(b) The amount of revenues derived from any tax or tax increase enacted after July 1, 2011, that is deposited in the Local Revenue Fund 2011 shall be applied to reduce the amount otherwise required to be deposited in that fund pursuant to subdivision (a).",
    "(c) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund 2011 than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund 2011 for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6051.2@RTC6051.2.2017256
  | .ca6051x2 =>
    ["(a) In addition to the taxes imposed by Section 6051 and any other provision of this part, for the privilege of selling tangible personal property at retail, a tax is hereby imposed upon all retailers at the rate of 1/2 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on and after July 15, 1991.",
    "(b) All revenues received pursuant to this section shall be deposited in the State Treasury to the credit of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code.",
    "(c) This section shall cease to be operative on the first day of the first month of the calendar quarter following notification to the board by the Department of Finance of a final judicial determination by the California Supreme Court or any California court of appeal that the revenues collected pursuant to this section and Section 6201.2 that are deposited in the Local Revenue Fund are either of the following:",
    "(1) “General Fund proceeds of taxes appropriated pursuant to Article XIIIB of the California Constitution,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
    "(2) “Allocated local proceeds of taxes,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
    "(d) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6051.4@RTC6051.4.19911174
  | .ca6051x4 =>
    ["(a) Section 6051.3 shall be operative with respect to the sale of all tangible personal property sold at retail in this state on or after July 15, 1991, but shall cease to be operative during any period described in subdivision (c) or (d).",
    "(b) On or before November 1, 1993, and on or before every November 1 thereafter, the Director of Finance shall determine and certify to the Governor, the Legislature, and the board both of the following:",
    "(1) Whether the amount in the Special Fund for Economic Uncertainties, as established pursuant to Section 16418 of the Government Code, as of June 30 of the prior fiscal year exceeded 4 percent of General Fund revenues for that prior fiscal year.",
    "(2) Whether the estimated amount in the Special Fund for Economic Uncertainties as of June 30 of the current fiscal year (without inclusion of any revenue derived pursuant to Section 6051.3 on and after January 1 of the current fiscal year) exceeds 4 percent of General Fund revenues for the current fiscal year.",
    "(c) Section 6051.3 shall cease to be operative on and after January 1, 1994, if on or before November 1, 1993, the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
    "(d) Section 6051.3 shall cease to be operative on and after January 1 following any November 1 in which Section 6051.3 is operative and the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
    "(e) Section 6051.3 shall become operative on and after January 1 following any November 1 in which Section 6051.3 is inoperative and the Director of Finance certifies pursuant to paragraph (2) of subdivision (b) that the estimated amount does not exceed 4 percent of the General Fund revenues as of June 30 of the current fiscal year."]
  -- CA:6051.45@RTC6051.45.20011561
  | .ca6051x45 =>
    ["Notwithstanding 6051.4 or any other provision of law, the state sales tax rate in Section 6051.3 shall not be operative in any calendar year beginning on or after January 1, 2002, if the Director of Finance determines both of the following:",
    "(a) The General Fund reserve is 3 percent of revenues excluding the revenues derived from the 1/4 cent sales and use tax rate.",
    "(b) Actual General Fund revenues for the period May 1 through September 30 equal or exceed the May Revision forecast, prior to the November 1 determination.",
    "The Director of Finance shall make the determination on or before November 1 of each year.",
    "The 1/4 cent reduction shall be operative for each calendar year commencing on the next January 1 after the determination is made."]
  -- CA:6051.5@RTC6051.5.200324.12
  | .ca6051x5 =>
    ["(a) In addition to the taxes imposed by Section 6051 and any other provision of this part, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of one-quarter of 1 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state.",
    "(b) All revenues, net of refunds, received pursuant to this section shall be deposited in the State Treasury to the credit of the Fiscal Recovery Fund, as established pursuant to Section 99008 of the Government Code.",
    "(c) Revenues received pursuant to this section accruing to the Fiscal Recovery Fund shall not be considered to be “State General Fund proceeds of taxes appropriated pursuant to Article XIIIB” within the meaning of either Section 8 of Article XVI of the California Constitution or Section 41202 of the Education Code.",
    "(d) This section shall become operative on July 1, 2004, and shall cease to be operative on the first day of the first calendar quarter commencing more than 90 days following a notification to the board by the Director of Finance pursuant to subdivision (b) of Section 99006 of the Government Code."]
  -- CA:6201.1@RTC6201.1.1989143
  | .ca6201x1 =>
    ["(a) Notwithstanding Section 6201, an excise tax is hereby imposed on the storage, use, or other consumption in the state of tangible personal property purchased from any retailer on or after the operative date of this subdivision, for storage, use, or other consumption in this state at the rate of 5 percent of the sales price of the property on and after the operative date of this subdivision.",
    "(b) Subdivision (a) shall become operative on December 1, 1989, and shall cease to be operative on January 1, 1991.",
    "(c) The rate prescribed by Section 6201 shall be applicable on and after the first day following the date subdivision (a) ceases to be operative pursuant to subdivision (b)."]
  -- CA:6201.15@RTC6201.15.2017257
  | .ca6201x15 =>
    ["(a) Notwithstanding Section 7101 or any other law, the amount of revenues, net of refunds, collected pursuant to Section 6201 and attributable to a rate of 1.0625 percent shall, subject to subdivision (b), be deposited in the State Treasury to the credit of the Local Revenue Fund 2011, as established pursuant to Section 30025 of the Government Code, and shall be used exclusively for the public safety purposes for which that fund is created.",
    "(b) The amount of revenues derived from any tax or tax increase enacted after July 1, 2011, that is deposited in the Local Revenue Fund 2011 shall be applied to reduce the amount otherwise required to be deposited in that fund pursuant to subdivision (a).",
    "(c) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund 2011 than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund 2011 for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6201.2@RTC6201.2.2017258
  | .ca6201x2 =>
    ["(a) In addition to the taxes imposed by Section 6201 and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on or after July 15, 1991, for storage, use, or other consumption in this state at the rate of 1/2 percent of the sales price of the property.",
    "(b) All revenues received pursuant to this section shall be deposited in the State Treasury to the credit of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code.",
    "(c) This section shall cease to be operative on the first day of the first month of the calendar quarter following notification to the board by the Department of Finance of a final judicial determination by the California Supreme Court or any California court of appeal that the revenues collected pursuant to this section and Section 6051.2 and deposited in the Local Revenue Fund are either of the following:",
    "(1) “General Fund proceeds of taxes appropriated pursuant to Article XIIIB of the California Constitution,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
    "(2) “Allocated local proceeds of taxes,” as used in subdivision (b) of Section 8 of Article XVI of the California Constitution.",
    "(d) Notwithstanding subdivisions (a) and (b), if the Director of Finance determines that the State Board of Equalization has allocated more revenue to the Local Revenue Fund than required by subdivisions (a) and (b) for taxable sales that occurred during the period of July 1, 2011, to June 30, 2016, inclusive, the total amount of revenues credited to the Local Revenue Fund for this period shall be considered to have fulfilled the requirements of subdivisions (a) and (b), and no allocation adjustment for this period shall be made."]
  -- CA:6201.4@RTC6201.4.19911177
  | .ca6201x4 =>
    ["(a) Section 6201.3 shall be operative with respect to the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on and after July 15, 1991, but shall cease to be operative during any period described in subdivision (c) or (d).",
    "(b) On or before November 1, 1993, and on or before every November 1 thereafter, the Director of Finance shall determine and certify to the Governor, the Legislature, and the board both of the following:",
    "(1) Whether the amount in the Special Fund for Economic Uncertainties, as established pursuant to Section 16418 of the Government Code, as of June 30 of the prior fiscal year exceeded 4 percent of General Fund revenues for that prior fiscal year.",
    "(2) Whether the estimated amount in the Special Fund for Economic Uncertainties as of June 30 of the current fiscal year (without inclusion of any revenue derived pursuant to Section 6201.3 on and after January 1 of the current fiscal year) exceeds 4 percent of General Fund revenues for the current fiscal year.",
    "(c) Section 6201.3 shall cease to be operative on and after January 1, 1994, if on or before November 1, 1993, the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
    "(d) Section 6201.3 shall cease to be operative on and after January 1 following any November 1 in which Section 6201.3 is operative and the Director of Finance certifies pursuant to subdivision (b) that both amounts certified pursuant to paragraphs (1) and (2) of that subdivision exceed 4 percent of General Fund revenues for the respective fiscal year for which each amount is determined and certified.",
    "(e) Section 6201.3 shall become operative on and after January 1 following any November 1 in which Section 6201.3 is inoperative and the Director of Finance certifies pursuant to paragraph (2) of subdivision (b) that the estimated amount does not exceed 4 percent of the General Fund revenues as of June 30 of the current fiscal year."]
  -- CA:6201.45@RTC6201.45.20011562
  | .ca6201x45 =>
    ["Notwithstanding 6201.4 or any other provision of law, the state use tax rate in Section 6201.3 shall not be operative in any calendar year beginning on or after January 1, 2002, if the Director of Finance determines both of the following:",
    "(a) The General Fund reserve is 3 percent of revenues excluding the revenues derived from the 1/4 cent sales and use tax rate.",
    "(b) Actual General Fund revenues for the period May 1 through September 30 equal or exceed the May Revision forecast, prior to the November 1 determination.",
    "The Director of Finance shall make the determination on or before November 1 of each year.",
    "The 1/4 cent reduction shall be operative for each calendar year commencing on the next January 1 after the determination is made."]
  -- CA:6201.5@RTC6201.5.200324.14
  | .ca6201x5 =>
    ["(a) In addition to the taxes imposed by Section 6201 and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer at the rate of one-quarter of 1 percent of the sales price of the property.",
    "(b) All revenues, net of refunds, received pursuant to this section shall be deposited in the State Treasury to the credit of the Fiscal Recovery Fund, as established pursuant to Section 99008 of the Government Code.",
    "(c) Revenues received pursuant to this section accruing to the Fiscal Recovery Fund shall not be considered to be “State General Fund proceeds of taxes appropriated pursuant to Article XIIIB” within the meaning of either Section 8 of Article XVI of the California Constitution or Section 41202 of the Education Code.",
    "(d) This section shall become operative on July 1, 2004, and shall cease to be operative on the first day of the first calendar quarter commencing more than 90 days following a notification to the board by the Director of Finance pursuant to subdivision (b) of Section 99006 of the Government Code."]
  -- CA:6051.8@RTC6051.8.2017523
  | .ca6051x8 =>
    ["(a) Except as provided by Section 6357.3, in addition to the taxes imposed by this part, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 1.75 percent of the gross receipts of any retailer from the sale of all diesel fuel, as defined in Section 60022.",
    "(b) Except as provided by Section 6357.3, in addition to the taxes imposed by this part and by subdivision (a), commencing November 1, 2017, for the privilege of selling tangible personal property at retail a tax is hereby imposed upon all retailers at the rate of 4 percent of the gross receipts of any retailer from the sale of all diesel fuel, as defined in Section 60022, sold at retail in this state.",
    "(c) (1) Notwithstanding subdivision (b) of Section 7102, except as otherwise provided in paragraph (2), all of the revenues, less refunds, collected pursuant to this section shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation under the State Transit Assistance Program pursuant to Section 99312.1 of the Public Utilities Code.",
    "(2) The revenues, less refunds, attributable to a rate of 0.5 percent of the 4-percent increase in the rate pursuant to subdivision (b), amounting to one-eighth of revenues from the increase in the rate under that subdivision, shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation by the Transportation Agency to intercity rail and commuter rail purposes pursuant to Section 99312.3 of the Public Utilities Code."]
  -- CA:6201.8@RTC6201.8.2017524
  | .ca6201x8 =>
    ["(a) Except as provided by Section 6357.3, in addition to the taxes imposed by this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of diesel fuel, as defined in Section 60022, at the rate of 1.75 percent of the sales price of the diesel fuel.",
    "(b) Except as provided by Section 6357.3, in addition to the taxes imposed by this part and by subdivision (a), commencing November 1, 2017, an excise tax is hereby imposed on the storage, use, or other consumption in this state of diesel fuel, as defined in Section 60022, at the rate of 4 percent of the sales price of the diesel fuel.",
    "(c) (1) Notwithstanding subdivision (b) of Section 7102, except as otherwise provided in paragraph (2), all of the revenues, less refunds, collected pursuant to this section shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation pursuant to Section 99312.1 of the Public Utilities Code.",
    "(2) The revenues, less refunds, attributable to a rate of 0.5 percent of the 4-percent increase in the rate pursuant to subdivision (b), amounting to one-eighth of revenues from the increase in the rate under that subdivision, shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and transferred quarterly to the Public Transportation Account in the State Transportation Fund for allocation by the Transportation Agency to intercity rail and commuter rail purposes pursuant to Section 99312.3 of the Public Utilities Code."]
  -- CA:6357.1@RTC6357.1.20011566
  | .ca6357x1 =>
    ["(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, diesel fuel used in farming activities and food processing. This section shall be implemented as soon as possible, but in no case later than September 1, 2001.",
    "(b) For purposes of this section, “farming activities” has the same meaning as “farming business” as set forth in Section 263A of the Internal Revenue Code. “Farming activities” also includes the transportation and delivery of farm products to the marketplace.",
    "(c) The exemption established by this section does not apply with respect to either of the following:",
    "(1) A tax imposed under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(2) A tax imposed under Section 6051.2 or 6201.2, or under Section 35 of Article XIII of the California Constitution."]
  -- CA:6357.3@RTC6357.3.2011617
  | .ca6357x3 =>
    ["(a) On and after July 1, 2011, there are exempted from the taxes imposed by Sections 6051.8 and 6201.8, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of both of the following:",
    "(1) Diesel fuel purchased for use or used in a manner that is exempt from the tax imposed pursuant to Part 31 (commencing with Section 60001) of Division 2 and not subject to the backup tax imposed by Section 60058 or the payment requirement specified in Section 60108.",
    "(2) Diesel fuel subject to the payment requirement specified in Section 60502.2.",
    "(b) No exemption from the tax imposed pursuant to Sections 6051.8 and 6201.8 shall be allowed under this section unless the purchaser furnishes the seller with an exemption certificate, completed in accordance with any instructions or regulations as the board may prescribe.",
    "(c) If a purchaser certifies in writing to the seller that the diesel fuel purchased without payment of the tax imposed pursuant to Section 6051.8 or 6201.8 will be used in a manner entitling the seller to regard the gross receipts or sales price from the sale as exempt from that tax, and uses the diesel fuel in a manner that subjects the diesel fuel to the tax imposed pursuant to Section 60050, the purchaser shall be liable for payment of the sales tax imposed pursuant to Section 6051.8, with applicable interest, as if the purchaser were a retailer making a retail sale of the diesel fuel at the time the fuel is so used, and the sales price of the diesel fuel to the purchaser shall be deemed the gross receipts from that retail sale."]
  -- CA:6006@RTC6006.19879153
  | .ca6006v19879153 =>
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
  | .ca6006v2026232 =>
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
  -- CA:6010@RTC6010.19879154
  | .ca6010v19879154 =>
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
  | .ca6010v2026235 =>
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
  -- CA:6009@RTC6009.2026233
  | .ca6009v2026233 =>
    ["(a) “Use” includes the exercise of any right or power over tangible personal property incident to the ownership of that property, and also includes the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease, except that it does not include the sale of that property in the regular course of business.",
    "(b) For purposes of subdivision (a), the exercise of any right or power over tangible personal property incident to the ownership of that property includes opening, viewing, accessing, downloading, copying, updating, possessing, storing, or manipulating a digital product transferred electronically or accessed remotely.",
    "(c) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6016@RTC6016.2026239
  | .ca6016v2026239 =>
    ["(a) “Tangible personal property” means either of the following:",
    "(1) Personal property that can be seen, weighed, measured, felt, touched, or is in any other manner perceptible to the senses.",
    "(2) A digital product and any copyright or patent interests associated therewith.",
    "(b) The amendments made this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6010.9@RTC6010.9.198212742
  | .ca6010x9v198212742 =>
    ["“Sale” and “purchase,” for the purposes of this part, do not include the design, development, writing, translation, fabrication, lease, or transfer for a consideration of title or possession, of a custom computer program, other than a basic operational program (as defined in Section 995.2), either in the form of written procedures or in the form of storage media on which, or in which, the program is recorded, or any required documentation or manuals designed to facilitate the use of the custom computer program so transferred.",
    "As used in this section:",
    "(a) “Storage media” includes punched cards, tapes, discs, diskettes, or drums on which computer programs may be embodied or stored.",
    "(b) “Computer” does not include tape-controlled automatic drilling, milling, or other manufacturing machinery or equipment.",
    "(c) “Computer program” means the complete plan for the solution of a problem, such as the complete sequence of automatic data-processing equipment instructions necessary to solve a problem and includes both systems and application programs and subdivisions, such as assemblers, compilers, routines, generators, and utility programs.",
    "(d) “Custom computer program” means a computer program prepared to the special order of the customer and includes those services represented by separately stated charges for modifications to an existing prewritten program which are prepared to the special order of the customer. The term does not include a “canned” or prewritten computer program which is held or existing for general or repeated sale or lease, even if the prewritten or “canned” program was initially developed on a custom basis or for in-house use. Modification to an existing prewritten program to meet the customer’s needs is custom computer programming only to the extent of the modification."]
  -- CA:6010.9@RTC6010.9.2026238
  | .ca6010x9v2026238 =>
    ["(a) “Sale” and “purchase,” for the purposes of this part, do not include the design, development, writing, translation, fabrication, lease, or transfer for a consideration of title or possession, of custom computer software, other than a basic operational program, either in the form of written procedures or in the form of tangible storage media on which, or in which, the custom computer software is recorded, or any required documentation or manuals designed to facilitate the use of the custom computer software so transferred.",
    "(b) As used in this section:",
    "(1) “Basic operational program” has the meaning defined in Section 995.2.",
    "(2) “Computer” means an electronic device, including word processing equipment, that is programmable and includes a processor (CPU) and internal memory.",
    "(3) “Computer software” means a set of coded instructions designed to cause a computer or automatic data processing equipment to perform a task.",
    "(4) (A) “Custom computer software” means computer software prepared to the special order of a single customer and includes those services represented by separately stated charges for modifications to existing prewritten computer software that are prepared to the special order of the customer.",
    "(B) “Custom computer software” does not include prewritten computer software that is held or existing for general or repeated sale or lease, even if the prewritten computer software was initially developed on a custom basis or for in-house use. Modification to existing prewritten computer software to meet the customer’s needs is custom computer software only to the extent of the modification.",
    "(c) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6016.1@RTC6016.1.20262310
  | .ca6016x1 =>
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
  | .ca6016x2 =>
    ["(a) “Accessed remotely” means to have accessed for consideration by use of a digital code, password, or other means prewritten computer software that resides on the vendor’s server or the server of a third party.",
    "(b) “Tangible storage media” means any tangible device or material capable of storing a digital product, including, but not limited to, any internal or external drive, disk, memory card, or other item capable of storing a digital product.",
    "(c) “Transferred electronically” means obtained by the purchaser, by means other than tangible storage media, in a manner that allows the purchaser to open, view, access, download, copy, possess, store, manipulate, update, or otherwise use the digital product.",
    "(d) This section shall become operative on January 1, 2027."]
  -- CA:6006.5@RTC6006.5.19949031
  | .ca6006x5 =>
    ["“Occasional sale” includes all of the following:",
    "(a) A sale of property not held or used by a seller in the course of activities for which he or she is required to hold a seller’s permit or permits or would be required to hold a seller’s permit or permits if the activities were conducted in this state, provided that the sale is not one of a series of sales sufficient in number, scope, and character to constitute an activity for which he or she is required to hold a seller’s permit or would be required to hold a seller’s permit if the activity were conducted in this state.",
    "(b) Any transfer of all or substantially all the property held or used by a person in the course of those activities when after the transfer the real or ultimate ownership of the property is substantially similar to that which existed before the transfer. For the purposes of this section, stockholders, bondholders, partners, or other persons holding an ownership interest in a corporation or other entity are regarded as having the “real or ultimate ownership” of the property of the corporation or other entity.",
    "(c) A sale of property, other than hay, by a producer of hay, provided that the sale is not one of a series of sales sufficient in number, scope, or character to constitute an activity for which the producer would be required to hold a seller’s permit if the producer were not also selling hay."]
  -- CA:6007@RTC6007.20154272
  | .ca6007 =>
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
  -- CA:6009.2@RTC6009.2.20154273
  | .ca6009x2 =>
    ["(a) Notwithstanding Sections 6008, 6009, and 6009.1, “storage” and “use” each shall include a purchase by a convicted purchaser of tangible personal property with a counterfeit mark, a counterfeit label, or an illicit label on that property, or in connection with that purchase, regardless of whether the purchase is for resale in the regular course of business.",
    "(b) “Convicted purchaser” means a person convicted of a counterfeiting offense, including, but not limited to, a violation under Section 350 or 653w of the Penal Code or Section 2318, 2319, or 2320 of Title 18 of the United States Code on or after the date of purchase.",
    "(c) For purposes of this section, Chapter 5 (commencing with Section 17200) of Part 2 of Division 7 of, and Article 1 (commencing with Section 17500) of Chapter 1 of Part 3 of Division 7 of, the Business and Professions Code, and Title 1.5 (commencing with Section 1750) of Part 4 of Division 3 of the Civil Code shall not apply to any person other than a convicted seller.",
    "(d) “Counterfeit mark” has the same meaning as that term is defined in Section 2320 of Title 18 of the United States Code.",
    "(e) “Counterfeit label” has the same meaning as that term is defined in Section 2318 of Title 18 of the United States Code.",
    "(f) “Illicit label” has the same meaning as that term is defined in Section 2318 of Title 18 of the United States Code.",
    "(g) Notwithstanding Article 2 (commencing with Section 6481) of Chapter 5, any notice of deficiency determination to a convicted purchaser shall be mailed within one year after the last day of the calendar month following the date of conviction."]
  -- CA:6014@RTC6014.19831841
  | .ca6014 =>
    ["“Seller” includes every person engaged in the business of selling tangible personal property of a kind the gross receipts from the retail sale of which are required to be included in the measure of the sales tax.",
    "For the purposes of this section, the phrase “tangible personal property of a kind the gross receipts from the retail sale of which are required to be included in the measure of the sales tax” includes all tangible personal property of a kind the gross receipts from the retail sale of which is, or would be, required to be included in the measure of the sales tax if sold at retail, whether or not the tangible personal property is ever sold at retail or is suitable for sale at retail."]
  -- CA:6015@RTC6015.1991851
  | .ca6015 =>
    ["(a) “Retailer” includes:",
    "(1) Every seller who makes any retail sale or sales of tangible personal property, and every person engaged in the business of making retail sales at auction of tangible personal property owned by the person or others.",
    "(2) Every person engaged in the business of making sales for storage, use, or other consumption or in the business of making sales at auction of tangible personal property owned by the person or others for storage, use, or other consumption.",
    "(3) Any person conducting a race meeting under Chapter 4 of Division 8 of the Business and Professions Code, with respect to horses which are claimed during such meeting.",
    "(b) When the board determines that it is necessary for the efficient administration of this part to regard any salesmen, representatives, peddlers, or canvassers as the agents of the dealers, distributors, supervisors, or employers under whom they operate or from whom they obtain the tangible personal property sold by them, irrespective of whether they are making sales on their own behalf or on behalf of the dealers, distributors, supervisors, or employers the board may so regard them and may regard the dealers, distributors, supervisors, or employers as retailers for purposes of this part.",
    "(c) Notwithstanding subdivision (b), a newspaper carrier is not a retailer and the retailer is the publisher or distributor for whom the carrier delivers the newspapers. The publisher or distributor is responsible for the tax measured by the price charged to the customer by the carrier."]
  -- CA:6021@RTC6021.1959416
  | .ca6021 =>
    ["Notwithstanding any other provision of law, the sales tax applies to the receipts of operators of vending machines located on Army, Navy or Air Force installations and dispensing tangible personal property of a kind the gross receipts from the retail sale of which are subject to tax. This section shall not be deemed to require payment of sales tax measured by receipts of such operators who lease the machines to exchanges of the Army, Air Force, Navy or Marine Corps which acquire title to and sell the merchandise through the machines to authorized purchasers from such exchanges.",
    "The term “operator,” as used herein, means any person who owns or possesses vending machines and who controls the operations of the machines, as by placing the merchandise therein or removing the coins therefrom, and who has access thereto for any purpose connected with the sale of merchandise through the machines, and whose compensation is based, in whole or in part, upon receipts from sales made through such machines."]
  -- CA:6011@RTC6011.20025931
  | .ca6011 =>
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
  -- CA:6012@RTC6012.20025932
  | .ca6012 =>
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
  -- CA:6245.5@RTC6245.5.20009231.6
  | .ca6245x5 =>
    ["(a) A person qualified under subdivision (b) may issue a certificate to a retailer with respect to the amount of manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for purposes of subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 when purchasing fuel from the retailer.",
    "(b) A person is qualified for purposes of this section if all of the following conditions are met:",
    "(1) The person was entitled to either a direct refund or credit against his or her income tax for the manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for more than 50 percent of the person’s purchases of fuel during the prior calendar year.",
    "(2) The person’s business remains substantially the same as during the prior calendar year whereby the person expects to be entitled to either a direct refund or credit against his or her income tax for the manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code for more than 50 percent of the person’s purchases of fuel.",
    "(3) The person holds a valid California seller’s permit.",
    "(c) A person issuing a certificate for purposes of subparagraph (B) of paragraph (4) of subdivision (c) of Section 6011 or subparagraph (B) of paragraph (4) of subdivision (c) of Section 6012 is liable for use tax on the amount of the manufacturers’ or importers’ excise tax imposed pursuant to Section 4081 or 4091 of the Internal Revenue Code if the person used fuel purchased under the certificate in a manner whereby the person is not entitled to a direct refund or credit against his or her income tax of the federal excise tax.",
    "(d) A person liable for the use tax under subdivision (c) of this section shall report and pay that use tax with the return for the reporting period in which the person uses the fuel in such a manner that the person is not entitled to a direct refund or credit against his or her income tax of the federal excise tax."]
  -- CA:6010.3@RTC6010.3.19681061
  | .ca6010x3 =>
    ["“Sale” and “purchase,” for the purposes of this part, do not include (a) the fabrication or transfer by a typographer of composed type or reproduction proofs thereof for use in the preparation of printed matter, or (b) the fabrication or transfer of such reproduction proofs or impressed mats when the fabrication is for, and the transfer is to, a printer or publisher for use in printing.",
    "The foregoing provisions shall not apply to the fabrication or transfer of a “pasteup,” “mechanical” or “assembly” of which a reproduction proof is a component part."]
  -- CA:6010.30@RTC6010.30.19997991
  | .ca6010x30 =>
    ["(a) “Sale” and “purchase,” for the purpose of this part, do not include the transfer of original drawings, sketches, illustrations, or paintings by an artist or designer at a social gathering for entertainment purposes, if all of the following requirements are met:",
    "(1) Substantially all of the drawings, sketches, illustrations, or paintings are delivered by the artist or designer to a person or persons other than the purchaser.",
    "(2) Substantially all of the drawings, sketches, illustrations, or paintings are received by a person or persons, other than the purchaser, at no cost to the person or persons who become the owner of the drawings, sketches, illustrations, or paintings.",
    "(3) The charge for the drawings, sketches, illustrations, or paintings is based on a preset fee.",
    "(4) The fee charged for the drawings, sketches, illustrations, or paintings is contingent upon a minimum number of at least three drawings, sketches, illustrations, or paintings to be produced by the artist or designer at the social gathering.",
    "(b) For purposes of this section, “substantially all” means 80 percent or more."]
  -- CA:6010.50@RTC6010.50.19947711
  | .ca6010x50 =>
    ["(a) For purposes of this part, “sale” and “purchase” do not include any transfer of an endangered or threatened animal or plant species acquired or disposed of through a trade or exchange between nonprofit zoological societies or between a member of the American Zoo and Aquarium Association (AZA) and a nonprofit zoological society.",
    "(b) For purposes of this section and Section 6366.5, “endangered or threatened animal or plant species” means animals or plants that are any of the following:",
    "(1) Listed in Appendix I, II, or III to the Convention for International Trade of Endangered Species.",
    "(2) Listed as endangered or threatened by the United States Department of the Interior, Fish and Wildlife Service.",
    "(c) For purposes of this section and Section 6366.5, a “nonprofit zoological society” includes both of the following:",
    "(1) A zoological society operated for charitable, educational, or scientific purposes and qualified for exemption under Section 501(c)(3) of the Internal Revenue Code.",
    "(2) A zoological park owned or operated by a city, county, or other instrumentality of any state or foreign government."]
  -- CA:6010.6@RTC6010.6.198811571
  | .ca6010x6 =>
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
  -- CA:6010.65@RTC6010.65.19942861
  | .ca6010x65 =>
    ["(a) “Sale” and “purchase,” for purposes of this part, do not include any transfer of title to, nor any lease of, tangible personal property pursuant to an acquisition sale and leaseback. An acquisition sale and leaseback is a sale by a person and leaseback to that person of tangible personal property where both of the following conditions are satisfied:",
    "(1) That person has paid sales tax reimbursement or use tax with respect to that person’s purchase of the property.",
    "(2) The acquisition sale and leaseback is consummated within 90 days of that person’s first functional use of the property.",
    "(b) “Sale” and “purchase” include, for purposes of this part, the transfer of title to a lessee upon termination of an acquisition sale and leaseback.",
    "(c) This section shall apply to acquisition sale and leaseback arrangements executed on or after the operative date of this section."]
  -- CA:6010.8@RTC6010.8.20252116
  | .ca6010x8v20252116 =>
    ["(a) (1) “Sale” and “purchase” do not include any lease or transfer of title of tangible personal property constituting any project to any participating party.",
    "(2) On and after September 21, 2018, “sale” and “purchase” do not include any lease or transfer of title of tangible personal property constituting any project to any contractor for use in the performance of a construction contract for the participating party that will use that property as an integral part of the approved project.",
    "(b) As used in this section, “project” has the meaning specified in subparagraph (B) of paragraph (8) of subdivision (a) of Section 26003 of the Public Resources Code and “participating party” has the meaning specified in subparagraph (B) of paragraph (7) of subdivision (a) of Section 26003 of the Public Resources Code.",
    "(c) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:6010.8@RTC6010.8.20252117
  | .ca6010x8v20252117 =>
    ["(a) “Sale” and “purchase” do not include any lease or transfer of title of tangible personal property constituting any project to any participating party. As used in this section, “project” has the meaning specified in subparagraph (B) of paragraph (7) of subdivision (a) of Section 26003 of the Public Resources Code and “participating party” has the meaning specified in subparagraph (B) of paragraph (6) of subdivision (a) of Section 26003 of the Public Resources Code.",
    "(b) This section shall become operative on January 1, 2028."]
  -- CA:6010.10@RTC6010.10.202571019
  | .ca6010x10 =>
    ["(a) “Sale” and “purchase,” for the purposes of this part, do not include any transfer of title of tangible personal property constituting any project or pollution control facility to the Capital Programs and Climate Financing Authority by any participating party, nor any lease or transfer of title of tangible personal property constituting any project or pollution control facility by the authority to any participating party, when the transfer or lease is made pursuant to Division 27 (commencing with Section 44500) of the Health and Safety Code. The terms “project,” “pollution control facility,” and “participating party” as used in this section have the meanings ascribed to them in Sections 44506 and 44508 of the Health and Safety Code.",
    "(b) This section shall only apply to a project or pollution control facility that is a “project” or “pollution control facility” as defined in Section 44508 of the Health and Safety Code as amended by Chapter 756 of the Statutes of 1999.",
    "(c) This section shall not apply to a project for which the authority refunds bonds or evidences of indebtedness not originally issued by the authority, and the authority makes a finding that the project being refinanced qualifies as a project under Division 27 (commencing with Section 44500) of the Health and Safety Code."]
  -- CA:6010.15@RTC6010.15.2026761
  | .ca6010x15 =>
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
  -- CA:6018@RTC6018.19971841
  | .ca6018 =>
    ["A licensed optometrist, physician and surgeon, pharmacist, or registered dispensing optician is a consumer of and shall not be considered a retailer within the provisions of this part as follows:",
    "(a) In the case of a licensed optometrist or physician and surgeon with respect to the ophthalmic materials used or furnished by him or her, in the performance of his or her professional services in the diagnosis, treatment or correction of conditions of the human eye, including the adaptation of lenses or frames for the aid thereof.",
    "(b) In the case of a licensed pharmacist only with respect to replacement contact lenses dispensed pursuant to Section 4124 of the Business and Professions Code.",
    "(c) In the case of a registered dispensing optician with respect to the dispensing of ophthalmic materials."]
  -- CA:6018.1@RTC6018.1.198515852
  | .ca6018x1 =>
    ["A licensed veterinarian is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to, drugs and medicines used or furnished by him or her in the performance of his or her professional services.",
    "For the purposes of this section, “drugs and medicines” includes substances or preparations intended for use in the diagnosis, cure, mitigation, treatment, or prevention of disease in animals and which is commonly recognized as a substance or preparation intended for this use. The term includes legend drugs, pills and capsules (other than vitamins), liquid medications, injected drugs, ointments, vaccines, intravenous fluids, and medicated soaps if those soaps are available only to veterinarians. The term does not include vitamins, shampoos, pet foods, prescription diet foods, artificial diets, flea powders, and flea sprays."]
  -- CA:6018.10@RTC6018.10.20252121
  | .ca6018x10 =>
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
  -- CA:6018.2@RTC6018.2.20146432
  | .ca6018x2 =>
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
  -- CA:6018.6@RTC6018.6.2010328212
  | .ca6018x6 =>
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
  -- CA:6026@RTC6026.20037021
  | .ca6026 =>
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
  | .ca6027 =>
    ["(a) There is created in state government a Board of Governance consisting of two Members of the Senate chosen by the Senate Committee on Rules, one of whom shall belong to the majority party and one of whom shall belong to the minority party, two Members of the Assembly chosen by the Speaker of the Assembly, one of whom shall belong to the majority party and one of whom shall belong to the minority party, one member of the State Board of Equalization, one member of the Franchise Tax Board, and one member of the Governor’s Department of Finance.",
    "(b) The board may represent this state in all meetings, limited only to those states that are also authorized by statute to enter into the agreement. The board shall vote on behalf of this state and shall represent the position of this state in all matters relating to the adoption of or amendments to the agreement.",
    "(c) The board shall report quarterly to the Assembly and Senate Revenue and Taxation Committees on the board’s progress in negotiating the agreement and shall recommend to the committees the state statutes required to be added, amended, or otherwise modified for purposes of substantially complying with the agreement."]
  -- CA:6029@RTC6029.20037021
  | .ca6029 =>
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
  -- CA:6031@RTC6031.20037021
  | .ca6031 =>
    ["(a) The agreement shall bind and inure only to the benefit of this state and the other member states. No person, other than a member state, is an intended beneficiary of the agreement. Any benefit to a person other than a state is established by the law of this state and the other member states and not by the terms of the agreement.",
    "(b) Consistent with subdivision (a), no person shall have any cause of action or defense under the agreement or by virtue of this state’s decision to join the Streamlined Sales Tax Project. No person may challenge, in any action brought under any provision of law, any action or inaction by any department, agency, or other instrumentality of this state, or any political subdivision of this state on the ground that the action or inaction is inconsistent with the agreement.",
    "(c) No law of this state, or the application thereof, may be declared invalid as to any person or circumstance on the ground that the provision or application is inconsistent with the agreement."]
  -- CA:6041@RTC6041.20214211
  | .ca6041 =>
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
  -- CA:6041.2@RTC6041.2.2025171
  | .ca6041x2 =>
    ["For purposes of this chapter, the following shall apply:",
    "(a) A person is related to another person if both persons are related to each other pursuant to Section 267(b) of the Internal Revenue Code and the regulations thereunder.",
    "(b) (1) A “fee administered pursuant to Part 30 (commencing with Section 55001)” shall include a charge pursuant to the Lead-Acid Battery Recycling Act of 2016 (Article 10.5 (commencing with Section 25215) of Chapter 6.5 of Division 20 of the Health and Safety Code), a lumber products assessment pursuant to Article 9.5 (commencing with Section 4629) of Chapter 8 of Part 2 of Division 4 of the Public Resources Code, a fee imposed pursuant to the Electronic Waste Recycling Act of 2003 (Chapter 8.5 (commencing with Section 42460) of Part 3 of Division 30 of the Public Resources Code), and a California tire fee pursuant to Article 5 (commencing with Section 42885) of Chapter 17 of Part 3 of Division 30 of the Public Resources Code.",
    "(2) A “fee administered pursuant to Part 30 (commencing with Section 55001)” shall not include the fee administered pursuant to Part 21.1 (commencing with Section 42100)."]
  -- CA:6041.5@RTC6041.5.2019344
  | .ca6041x5 =>
    ["(a) Notwithstanding Section 6041, a person that is a delivery network company is not a marketplace facilitator for purposes of this chapter.",
    "(b) For purposes of this section, all of the following definitions shall apply:",
    "(1) “Delivery network company” means a business entity that maintains an internet website or mobile application used to facilitate delivery services for the sale of local products.",
    "(2) “Delivery services” means the pickup of one or more local products from a local merchant and delivery of the local products to a customer. “Delivery services” do not include any delivery requiring over 75 miles of travel from the local merchant to the customer.",
    "(3) “Local merchant” means a third-party merchant, including, but not limited to, a kitchen, restaurant, grocery store, retail store, convenience store, or business of another type, that is not under common ownership or control with the delivery network company.",
    "(4) “Local product” means any item, including food, other than freight, mail, or a package to which postage has been affixed.",
    "(c) Notwithstanding subdivision (a), a delivery network company that meets the definition set forth in subdivision (b) of Section 6041 may elect, in a reasonable manner and duration prescribed by the department, to be deemed a marketplace facilitator pursuant to this chapter. Consistent with this section, the department shall adopt regulations that establish the criteria for obtaining and retaining an election to be a marketplace facilitator pursuant to this subdivision."]
  -- CA:6041.6@RTC6041.6.20222281
  | .ca6041x6 =>
    ["(a) Notwithstanding Section 6041, a person that is a vehicle rental broker is not a marketplace facilitator with respect to the facilitation, for a commission, fee, or other consideration, of a passenger vehicle rental on behalf of a rental company that is not a related person for purposes of this chapter.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “Optional accessory” includes, but is not limited to, a child seat, a GPS navigation system, snow chains or other traction device, and a ski rack.",
    "(2) “Passenger vehicle” has the same meaning as defined in Section 465 of the Vehicle Code.",
    "(3) “Passenger vehicle rental” means any lease of a passenger vehicle, including any optional accessory, which is classified as a “continuing sale” and a “continuing purchase” in accordance with Sections 6006.1 and 6010.1.",
    "(4) “Rental company” means a person or entity in the business of leasing passenger vehicles to the public and that is registered with the department under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201).",
    "(5) “Vehicle rental broker” means a person that facilitates, for a commission, fee, or other consideration, passenger vehicle rentals through an online marketplace owned, operated, or controlled by the person or a related person."]
  -- CA:6044@RTC6044.201952
  | .ca6044 =>
    ["For purposes of determining the total combined sales of tangible personal property for delivery in this state pursuant to Section 6203:",
    "(a) A marketplace facilitator shall include all sales of tangible personal property for delivery in this state, including sales made on its own behalf and by all related persons and sales facilitated on behalf of marketplace sellers.",
    "(b) A marketplace seller shall include all sales of tangible personal property for delivery in this state, including sales made on its own behalf and sales facilitated through any marketplace facilitator’s marketplace."]
  -- CA:6047@RTC6047.20214217
  | .ca6047 =>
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
  | .ca6049x5 =>
    ["(a) This chapter shall become operative on October 1, 2019.",
    "(b) The provisions of this chapter are severable. If any provision of this chapter or its application is held invalid, that invalidity shall not affect other provisions or applications that can be given effect without the invalid provision or application."]
  -- CA:6203@RTC6203.20113132
  | .ca6203v20113132 =>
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
  -- CA:6203@RTC6203.2019345
  | .ca6203v2019345 =>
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
  -- CA:6203@RTC6203.201954
  | .ca6203v201954 =>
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
  | .ca6203x1 =>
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
  -- CA:6202@RTC6202.19955556.5
  | .ca6202 =>
    ["(a) Every person storing, using, or otherwise consuming in this state tangible personal property purchased from a retailer is liable for the tax. His or her liability is not extinguished until the tax has been paid to this state except that a receipt from a retailer engaged in business in this state or from a retailer who is authorized by the board, under the rules and regulations as it may prescribe, to collect the tax and who is, for the purposes of this part relating to the use tax, regarded as a retailer engaged in business in this state, given to the purchaser pursuant to Section 6203, is sufficient to relieve the purchaser from further liability for the tax to which the receipt refers.",
    "(b) Notwithstanding any other provision, when a person purchases a vessel or aircraft from another person through a broker, the purchaser’s liability for use tax is relieved if the purchaser has paid an amount as sales or use tax to the broker, and the purchaser obtains and retains a receipt from the broker showing the payment of that tax to the broker.",
    "(c) Notwithstanding any other provision, when a person purchases a vessel or aircraft from another person through a broker, if the broker collects from the purchaser an amount as sales or use tax, the broker shall be liable for that amount under Section 6204 as if the broker were a retailer engaged in business in this state required to collect that amount as use tax from the purchaser, and that amount constitutes a debt owed by the broker to this state."]
  -- CA:6202.7@RTC6202.7.19963661
  | .ca6202x7 =>
    ["Any retailer who loans any motor vehicle to any employee of the University of California or the California State University shall be liable for the use tax on the loan of that vehicle equal to the amount of tax that would have applied if the vehicle had been leased at fair rental value for a time period equal to the period the vehicle is loaned to the university or state university employee, provided that all of the following conditions are met:",
    "(a) The vehicle is for the employee’s exclusive use.",
    "(b) The loan of the vehicle has been approved by the chancellor of the university or the president of the state university.",
    "(c) It is demonstrated that the loan of the vehicle is not dependent upon the retailer receiving any automotive-related business from the university or the state university."]
  -- CA:6225@RTC6225.20233551
  | .ca6225v20233551 =>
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
  | .ca6225v20233552 =>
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
  -- CA:6066@RTC6066.20009231.4
  | .ca6066 =>
    ["(a) Every person desiring to engage in or conduct business as a seller within this state shall file with the board an application for a permit for each place of business. Every application for a permit shall be made upon a form prescribed by the board and shall set forth the name under which the applicant transacts or intends to transact business, the location of his place or places of business, and such other information as the board may require. An application for a permit shall be authenticated in a form or pursuant to methods as may be prescribed by the board. The application shall state that the applicant will actively engage in or conduct business as a seller of tangible personal property.",
    "(b) An application filed pursuant to this section may be filed using electronic media as prescribed by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:6066.3@RTC6066.3.200347121
  | .ca6066x3 =>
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
  -- CA:6070.5@RTC6070.5.20117342
  | .ca6070x5 =>
    ["(a) The board may refuse to issue a permit to any person submitting an application for a permit as required in Section 6066 if the person desiring to engage in or conduct business as a seller within this state has an outstanding final liability with the board for any amount due under this part.",
    "(b) In addition to the provisions of subdivision (a), the board may also refuse to issue a permit if the person desiring to engage in or conduct business as a seller within this state is not a natural person or individual and any person controlling the person desiring to engage in or conduct business as a seller within this state has an outstanding final liability with the board as provided in subdivision (a). For the purposes of this section, “controlling” has the same meaning as defined in Section 22971 of the Business and Professions Code.",
    "(c) For purposes of this section, a liability will not be deemed to be outstanding if the person has entered into an installment payment agreement pursuant to Section 6832 for any liability and is in full compliance with the terms of the installment payment agreement.",
    "(d) If the person submitting an application for a seller’s permit has entered into an installment payment agreement as provided in subdivision (c) and fails to comply with the terms of the installment payment agreement, the board may seek revocation of the seller’s permit obtained by the person pursuant to this section.",
    "(e) (1) Whenever any person desiring to engage in or conduct business as a seller within this state is denied a permit pursuant to this section, the board shall give to the person written notice of the denial. The notice of the denial may be served personally, by mail, or by other means deemed appropriate by the board. If served by mail, the notice shall be placed in a sealed envelope, with postage paid, addressed to the person at the address as it appears in the records of the board. The giving of notice shall be deemed complete at the time of deposit of the notice at the United States Postal Service, or a mailbox, subpost office, substation or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason. In lieu of mailing, a notice may be served personally by delivering to the person to be served and service shall be deemed complete at the time of the delivery. Delivery of notice by other means deemed appropriate by the board may include, but is not limited to, electronic transmission. Personal service or delivery by other means deemed appropriate by the board to a corporation may be made by delivery of a notice to any person listed on the application as an officer.",
    "(2) Any person who is denied a seller’s permit pursuant to this section may request reconsideration of the board’s denial of the permit. This request shall be submitted in writing within 30 days of the date of the notice of denial. Timely submission of a written request for reconsideration shall afford the person a hearing in a manner that is consistent with a hearing provided for by Section 6070. If a request for reconsideration is not filed within the 30-day period, the denial becomes final at the end of the 30-day period.",
    "(f) The board shall consider offers in compromise when determining whether to issue a seller’s permit."]
  -- CA:6071.1@RTC6071.1.199311091
  | .ca6071x1 =>
    ["(a) A permitholder who fails to surrender a seller’s permit upon transfer of a business shall be liable for any tax, interest, and penalty incurred by the transferee if the permitholder has actual or constructive knowledge that the transferee is using the permit in any manner. The predecessor’s liability shall be limited to the quarter in which the business is transferred, and the three subsequent quarters.",
    "(b) The limitation on liability provided for in subdivision (a) shall not apply in cases where, after the transfer, 80 percent or more of the real or ultimate ownership of the business transferred is held by the predecessor.",
    "(c) For purposes of this section, stockholders, bondholders, partners, or other persons holding an ownership interest in a corporation or other entity shall be regarded as having the “real or ultimate ownership” of the property of the corporation or other entity."]
  -- CA:6072@RTC6072.198410201
  | .ca6072 =>
    ["A permit shall be held only by persons actively engaging in or conducting a business as a seller of tangible personal property. Any person not so engaged shall forthwith surrender his or her permit to the board for cancellation. The board may revoke the permit of a person found to be not actively engaged in or conducting a business as a seller of tangible personal property.",
    "Any person who knowingly issues a resale certificate while the person is not actively engaged in business as a seller, for personal gain or to evade the payment of taxes, shall be liable for the taxes that would otherwise have been due on the transaction, plus a penalty of 10 percent or five hundred dollars ($500), whichever is greater, in addition to all other penalties imposed by this part, and interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
end TaxLaw.StateProcedureAdjustedRetailBasesLaw
