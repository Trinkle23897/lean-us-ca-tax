import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.BusinessCreditsAnnualVehicleLicensesLaw
open Lean

inductive Code where
  | vehicleDue10752
  | vehicleDue10753
  | vehicleDue10757
  | vehicleDue10758
  | vehicleDue10759
  | vehicleDue10760
  | vehicleDue10782
  | vehicleDue10784
  | vehicleDue10785
  | vehicleDue10788
  | vehicleDue10789
  | vehicleDue11050
  | vehicleDue11051
  | vehicleDue11052
  | vehicleDue10783A
  | vehicleDue10783B
  | vehicleDue10783_2A
  | vehicleDue10783_2B
  | vehicleDue10752_1
  | vehicleDue10752_2
  | vehicleDue10752_5
  | vehicleDue10753_2
  | vehicleDue10753_3
  | vehicleDue10753_4
  | vehicleDue10753_6
  | vehicleDue10753_7
  | vehicleCollect10770
  | vehicleCollect10851
  | vehicleCollect10856
  | vehicleCollect10858
  | vehicleCollect10879
  | vehicleCollect10902
  | motorRevenue11001
  | motorRevenue11003
  | motorRevenue11004
  | motorRevenue11005
  | motorRevenue11006
  | motorRevenue11053
  | motorRevenue10754_11
  | motorRevenue11001_5
  | motorRevenue11004_5
  | motorRevenue11005_1
  | motorRevenue11005_3
  | motorRevenue11005_4
  | motorRevenue11005_6
  | railAssessment11203
  | railAssessment11271
  | railAssessment11273
  | railAssessment11292
  | railAssessment11294
  | railAssessment11316
  | railAssessment11317
  | railAssessment11338
  | railAssessment11339
  | railAssessment11340
  | railAssessment11341
  | railAssessment11403
  | railAssessment11407
  | railAssessment11533
  | railAssessment11597
  | railAssessment11655
  | countyAssessment11103
  | countyAssessment11106
  | countyAssessment11151
  | countyAssessment11152
  | countyAssessment11154
  | countyAssessment11161
  | countyAssessment11162
  | countyAssessment11163
  | countyAssessment11164
  | countyAssessment11165
  | countyAssessment11166
  | countyAssessment11167
  | countyAssessment11152_5
  | countyAssessment11163_2
  | reportedRealty11911
  | reportedRealty11923
  | reportedRealty11924
  | reportedRealty11925
  | reportedRealty11927
  | reportedRealty11931
  | reportedRealty11935
  | reportedRealty11930_5
  | beerWine32010
  | beerWine32151
  | beerWine32171
  | beerWine32176
  | beerWine32201
  | beerWine32211
  | beerWine32212
  | beerWine32220
  | beerWine32407
  | beerWine32452
  | beerWine32457_1
  | beerWine32457_2
  | beerWine32177_5
  | businessExcise31202
  | businessExcise35001
  | businessExcise35003
  | businessExcise36001
  | businessExcise36005
  | businessExcise36021
  | businessExcise36031
  | businessExcise36034
  | businessExcise36038
  | businessExcise36039
  | commercialSchedule34010
  | commercialSchedule34011A
  | commercialSchedule34011B
  | commercialSchedule34011_01
  | commercialSchedule34011_1
  | commercialSchedule34011_2
  | commercialSchedule34012A
  | commercialSchedule34012B
  | commercialSchedule34012_1
  | commercialSchedule34012_2
  | commercialSchedule34012_3
  | commercialSchedule34012_5
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .vehicleDue10752 => "CA:10752@RTC10752.2011352"
  | .vehicleDue10753 => "CA:10753@RTC10753.20035949"
  | .vehicleDue10757 => "CA:10757@RTC10757.19711353"
  | .vehicleDue10758 => "CA:10758@RTC10758.198312867"
  | .vehicleDue10759 => "CA:10759@RTC10759.19983223"
  | .vehicleDue10760 => "CA:10760@RTC10760.19853971"
  | .vehicleDue10782 => "CA:10782@RTC10782.19741204"
  | .vehicleDue10784 => "CA:10784@RTC10784.19802859"
  | .vehicleDue10785 => "CA:10785@RTC10785.198028510"
  | .vehicleDue10788 => "CA:10788@RTC10788.19803711"
  | .vehicleDue10789 => "CA:10789@RTC10789.19976671"
  | .vehicleDue11050 => "CA:11050@RTC11050.20172011"
  | .vehicleDue11051 => "CA:11051@RTC11051.20172012"
  | .vehicleDue11052 => "CA:11052@RTC11052.2017531"
  | .vehicleDue10783A => "CA:10783@RTC10783.20223823"
  | .vehicleDue10783B => "CA:10783@RTC10783.20223824"
  | .vehicleDue10783_2A => "CA:10783.2@RTC10783.2.20223825"
  | .vehicleDue10783_2B => "CA:10783.2@RTC10783.2.2023131206"
  | .vehicleDue10752_1 => "CA:10752.1@RTC10752.1.2011354"
  | .vehicleDue10752_2 => "CA:10752.2@RTC10752.2.2012728168"
  | .vehicleDue10752_5 => "CA:10752.5@RTC10752.5.20096051"
  | .vehicleDue10753_2 => "CA:10753.2@RTC10753.2.200421132"
  | .vehicleDue10753_3 => "CA:10753.3@RTC10753.3.19741051"
  | .vehicleDue10753_4 => "CA:10753.4@RTC10753.4.19761043"
  | .vehicleDue10753_6 => "CA:10753.6@RTC10753.6.1977373"
  | .vehicleDue10753_7 => "CA:10753.7@RTC10753.7.200359410"
  | .vehicleCollect10770 => "CA:10770@RTC10770.19986012"
  | .vehicleCollect10851 => "CA:10851@RTC10851.197413307"
  | .vehicleCollect10856 => "CA:10856@RTC10856.19986001"
  | .vehicleCollect10858 => "CA:10858@RTC10858.19837591"
  | .vehicleCollect10879 => "CA:10879@RTC10879.199412112"
  | .vehicleCollect10902 => "CA:10902@RTC10902.20037192"
  | .motorRevenue11001 => "CA:11001@RTC11001.19841231"
  | .motorRevenue11003 => "CA:11003@RTC11003.2011358"
  | .motorRevenue11004 => "CA:11004@RTC11004.1949237"
  | .motorRevenue11005 => "CA:11005@RTC11005.201636622"
  | .motorRevenue11006 => "CA:11006@RTC11006.201071955"
  | .motorRevenue11053 => "CA:11053@RTC11053.201892189"
  | .motorRevenue10754_11 => "CA:10754.11@RTC10754.11.200461011"
  | .motorRevenue11001_5 => "CA:11001.5@RTC11001.5.201929136"
  | .motorRevenue11004_5 => "CA:11004.5@RTC11004.5.19593"
  | .motorRevenue11005_1 => "CA:11005.1@RTC11005.1.19631852"
  | .motorRevenue11005_3 => "CA:11005.3@RTC11005.3.201636623"
  | .motorRevenue11005_4 => "CA:11005.4@RTC11005.4.19936817"
  | .motorRevenue11005_6 => "CA:11005.6@RTC11005.6.201929137"
  | .railAssessment11203 => "CA:11203@RTC11203.19952201"
  | .railAssessment11271 => "CA:11271@RTC11271.19781209"
  | .railAssessment11273 => "CA:11273@RTC11273.2002664199"
  | .railAssessment11292 => "CA:11292@RTC11292.19952206"
  | .railAssessment11294 => "CA:11294@RTC11294.1977388"
  | .railAssessment11316 => "CA:11316@RTC11316.200526413"
  | .railAssessment11317 => "CA:11317@RTC11317.2006538619"
  | .railAssessment11338 => "CA:11338@RTC11338.20014079"
  | .railAssessment11339 => "CA:11339@RTC11339.200140710"
  | .railAssessment11340 => "CA:11340@RTC11340.1981113212"
  | .railAssessment11341 => "CA:11341@RTC11341.1981113213"
  | .railAssessment11403 => "CA:11403@RTC11403.19781209"
  | .railAssessment11407 => "CA:11407@RTC11407.198194712"
  | .railAssessment11533 => "CA:11533@RTC11533.198749821"
  | .railAssessment11597 => "CA:11597@RTC11597.2000105221.3"
  | .railAssessment11655 => "CA:11655@RTC11655.1982146520"
  | .countyAssessment11103 => "CA:11103@RTC11103.19671221"
  | .countyAssessment11106 => "CA:11106@RTC11106.19671221"
  | .countyAssessment11151 => "CA:11151@RTC11151.19939661"
  | .countyAssessment11152 => "CA:11152@RTC11152.19939661"
  | .countyAssessment11154 => "CA:11154@RTC11154.19939661"
  | .countyAssessment11161 => "CA:11161@RTC11161.20128382"
  | .countyAssessment11162 => "CA:11162@RTC11162.20128382"
  | .countyAssessment11163 => "CA:11163@RTC11163.20128382"
  | .countyAssessment11164 => "CA:11164@RTC11164.20128382"
  | .countyAssessment11165 => "CA:11165@RTC11165.20128382"
  | .countyAssessment11166 => "CA:11166@RTC11166.20128382"
  | .countyAssessment11167 => "CA:11167@RTC11167.20128382"
  | .countyAssessment11152_5 => "CA:11152.5@RTC11152.5.19939661"
  | .countyAssessment11163_2 => "CA:11163.2@RTC11163.2.20128382"
  | .reportedRealty11911 => "CA:11911@RTC11911.19671332"
  | .reportedRealty11923 => "CA:11923@RTC11923.200950059"
  | .reportedRealty11924 => "CA:11924@RTC11924.19671332"
  | .reportedRealty11925 => "CA:11925@RTC11925.1999751"
  | .reportedRealty11927 => "CA:11927@RTC11927.1992163133"
  | .reportedRealty11931 => "CA:11931@RTC11931.196817"
  | .reportedRealty11935 => "CA:11935@RTC11935.20096226"
  | .reportedRealty11930_5 => "CA:11930.5@RTC11930.5.20265842"
  | .beerWine32010 => "CA:32010@RTC32010.1982454172"
  | .beerWine32151 => "CA:32151@RTC32151.19591125"
  | .beerWine32171 => "CA:32171@RTC32171.1957322"
  | .beerWine32176 => "CA:32176@RTC32176.199555545"
  | .beerWine32201 => "CA:32201@RTC32201.1978827"
  | .beerWine32211 => "CA:32211@RTC32211.19551842"
  | .beerWine32212 => "CA:32212@RTC32212.19551842"
  | .beerWine32220 => "CA:32220@RTC32220.19918811"
  | .beerWine32407 => "CA:32407@RTC32407.1979633"
  | .beerWine32452 => "CA:32452@RTC32452.202449954"
  | .beerWine32457_1 => "CA:32457.1@RTC32457.1.20227023"
  | .beerWine32457_2 => "CA:32457.2@RTC32457.2.20232141"
  | .beerWine32177_5 => "CA:32177.5@RTC32177.5.201811847"
  | .businessExcise31202 => "CA:31202@RTC31202.20175052"
  | .businessExcise35001 => "CA:35001@RTC35001.19635"
  | .businessExcise35003 => "CA:35003@RTC35003.19635"
  | .businessExcise36001 => "CA:36001@RTC36001.20251724"
  | .businessExcise36005 => "CA:36005@RTC36005.202567180"
  | .businessExcise36021 => "CA:36021@RTC36021.20232317"
  | .businessExcise36031 => "CA:36031@RTC36031.20232317"
  | .businessExcise36034 => "CA:36034@RTC36034.20232317"
  | .businessExcise36038 => "CA:36038@RTC36038.20232317"
  | .businessExcise36039 => "CA:36039@RTC36039.20232317"
  | .commercialSchedule34010 => "CA:34010@RTC34010.202524848"
  | .commercialSchedule34011A => "CA:34011@RTC34011.202170112"
  | .commercialSchedule34011B => "CA:34011@RTC34011.20225619"
  | .commercialSchedule34011_01 => "CA:34011.01@RTC34011.01.20225620"
  | .commercialSchedule34011_1 => "CA:34011.1@RTC34011.1.20225621"
  | .commercialSchedule34011_2 => "CA:34011.2@RTC34011.2.20251271"
  | .commercialSchedule34012A => "CA:34012@RTC34012.202170113"
  | .commercialSchedule34012B => "CA:34012@RTC34012.20225623"
  | .commercialSchedule34012_1 => "CA:34012.1@RTC34012.1.201983712"
  | .commercialSchedule34012_2 => "CA:34012.2@RTC34012.2.202170114"
  | .commercialSchedule34012_3 => "CA:34012.3@RTC34012.3.20225624"
  | .commercialSchedule34012_5 => "CA:34012.5@RTC34012.5.20225625"

def Code.words : Code → List String
  -- CA:10752@RTC10752.2011352
  | .vehicleDue10752 =>
    ["(a) The annual amount of the license fee for any vehicle, other than a trailer or semitrailer, as described in subdivision (a) of Section 5014.1 of the Vehicle Code or a commercial motor vehicle described in Section 9400.1 of the Vehicle Code, or a trailer coach that is required to be moved under permit as authorized in Section 35790 of the Vehicle Code, shall be a sum equal to the following percentage of the market value of the vehicle as determined by the department:",
    "(1) Sixty-five hundredths of 1 percent on and after January 1, 2005, and before May 19, 2009.",
    "(2) One percent for initial and renewal registrations due on and after May 19, 2009, but before July 1, 2011.",
    "(3) Sixty-five hundredths of 1 percent for initial and renewal registrations due on and after July 1, 2011.",
    "(b) The annual amount of the license fee for any commercial vehicle as described in Section 9400.1 of the Vehicle Code, shall be a sum equal to 0.65 percent of the market value of the vehicle as determined by the department.",
    "(c) Notwithstanding Chapter 5 (commencing with Section 11001) or any other law to the contrary, all revenues (including penalties), less refunds, attributable to that portion of the rate imposed pursuant to this section in excess of 0.65 percent shall be deposited into the General Fund."]
  -- CA:10753@RTC10753.20035949
  | .vehicleDue10753 =>
    ["(a) Upon the first sale of a new vehicle to a consumer and upon each sale of a used vehicle to a consumer, the department shall determine the market value of the vehicle on the basis of the cost price to the purchaser as evidenced by a certificate of cost, but not including California sales or use tax or any local sales, transactions, use, or other local tax. “Cost price” includes the value of any modifications made by the seller.",
    "(b) Notwithstanding subdivision (a), the department shall not redetermine the market value of used vehicles, or modify the vehicle license fee classification of used vehicles determined pursuant to Section 10753.2, when the seller is the parent, grandparent, child, grandchild, or spouse of the purchaser, and the seller is not engaged in the business of selling vehicles subject to registration under the Vehicle Code, or when a lessor, as defined in Section 372 of the Vehicle Code, transfers title and registration of a vehicle to the lessee at the expiration or termination of a lease.",
    "(c) (1) In the event that any commercial vehicle is modified or additions are made to the chassis or body at a cost of two thousand dollars ($2,000) or more, but not including any change of engine of the same type or any cost of repairs to a commercial vehicle, the owner of the commercial vehicle shall report any modification or addition to the department and the department shall classify or reclassify the commercial vehicle in its proper class as provided in Section 10753.2, taking into consideration the increase in the market value of the commercial vehicle due to those modifications or additions, and any reclassification resulting in an increase in market value shall be based on the cost to the consumer of those modifications or additions. In the event any vehicle is modified or altered resulting in a decrease in the market value thereof of two hundred dollars ($200) or more as reported to and determined by the department, the department shall classify or reclassify the vehicle in its proper class as provided in Section 10753.2.",
    "(2) Paragraph (1) does not apply under any of the following conditions:",
    "(A) When the cost of any modification or addition to the chassis or body of a commercial vehicle is less than two thousand dollars ($2,000).",
    "(B) When the cost is for modifications or additions necessary to incorporate a system approved by the State Air Resources Board as meeting the emission standards set forth in subdivisions (a) and (b) of former Section 39102 and former Section 39102.5 of the Health and Safety Code as they read on December 31, 1975.",
    "(C) When the cost is for modifications that are necessary to enable a disabled person to use or operate the vehicle.",
    "(3) For purposes of this subdivision, “commercial vehicle” means a “commercial vehicle,” as defined in Section 260 of the Vehicle Code, that is regulated by the Department of the California Highway Patrol pursuant to Sections 2813 and 34500 of the Vehicle Code.",
    "(d) This section also applies to a system as specified in subdivision (c) that is approved by the State Air Resources Board as meeting the emission standards specified in subdivisions (a) and (b) of former Section 39102 and former Section 39102.5 of the Health and Safety Code as they read on December 31, 1975, for vehicles 6,001 pounds or less, manufacturer’s gross vehicle weight, controlled to meet exhaust emission standards when sold new, when that system is used in any vehicle over 6,001 pounds or any vehicle 6,001 pounds or less not controlled to meet exhaust emission standards.",
    "(e) The temporary attachment of any camper, as defined in Section 243 of the Vehicle Code, to a vehicle is not a modification or addition for the purposes of subdivision (c).",
    "(f) The attachment to a vehicle of radiotelephone equipment furnished by a telephone corporation, as defined in Section 234 of the Public Utilities Code, is not a modification or addition for the purpose of subdivision (c), when that equipment is not owned by the owner of the vehicle.",
    "(g) For purposes of this section, “vehicle” does not include trailers or semitrailers."]
  -- CA:10757@RTC10757.19711353
  | .vehicleDue10757 =>
    ["(a) No additional license fee shall be imposed under this part upon any vehicle upon the transfer of ownership of the vehicle, except as provided under Section 9563 of the Vehicle Code, if any license fee due thereon has already been paid for the year in which the transfer of ownership occurs.",
    "(b) In the event that additional fees are required on a vehicle due to a prior departmental error, no penalty shall be assessed against the application for the transfer of registration when the required additional fees are paid."]
  -- CA:10758@RTC10758.198312867
  | .vehicleDue10758 =>
    ["The license fee imposed under this part is in lieu of all taxes according to value levied for state or local purposes on vehicles of a type subject to registration under the Vehicle Code whether or not the vehicles are registered under the Vehicle Code.",
    "“Vehicle of a type subject to registration under the Vehicle Code,” as used in this section, includes, but is not limited to, (a) any motor vehicle in the inventory of vehicles held for sale by a manufacturer, remanufacturer, distributor, or dealer in the course of his or her business, (b) any unoccupied trailer coach in the inventory of trailer coaches held for sale by a manufacturer, remanufacturer, distributor, or dealer in the course of his or her business, or (c) any vehicle described in Section 5004 of the Vehicle Code, not used in a trade, profession, or business, whether or not the vehicle has been issued special identification plates."]
  -- CA:10759@RTC10759.19983223
  | .vehicleDue10759 =>
    ["In computing any fee, offset, or penalty imposed by this chapter, whether on a proration or otherwise, a fraction of a dollar is disregarded, unless it equals or exceeds fifty cents ($0.50), in which case it is treated as one full dollar ($1). Computation of any penalty shall be made from the fee after the same has been computed as provided in this section.",
    "Any fee, offset, or penalty in an amount of forty-nine cents ($0.49) or less shall be deemed to be one dollar ($1)."]
  -- CA:10760@RTC10760.19853971
  | .vehicleDue10760 =>
    ["(a) Notwithstanding any other provision of law, a mobilehome sold new on or before June 30, 1980, on which the license fee required to be paid under this part has been delinquent for 120 days or more, shall not be subject to local property taxation, if a request for reinstatement to the vehicle license fee under this part is filed with the Department of Housing and Community Development with a postmark dated no later than December 31, 1986, showing verification by the county tax collector that payment of property taxes on the mobilehome is current, as of the date of filing.",
    "(b) Applications for filing for reinstatement pursuant to this section shall be provided by the Department of Housing and Community Development through its offices and offices of county assessors and county tax collectors.",
    "(c) A mobilehome shall not qualify for reinstatement to the license fee under this part unless payment of property taxes on the mobilehome is current. Reinstatement applications shall include a provision for county tax collectors to verify that the payment of property taxes is current. For purposes of this section, mobilehome owners who submit reinstatement applications to the tax collector for verification prior to September 1st of the fiscal year for which property taxes on the mobilehome will be due and whose verified applications are filed with the department with a postmark date no later than 30 days thereafter are considered current on the payment of property taxes if the payment of property taxes on the mobilehome for prior fiscal years has been satisfied.",
    "(d) A mobilehome, on which the license fee required to be paid under this part has been delinquent for 120 days or more, which was not actually enrolled on the local property tax roll prior to October 1, 1984, shall not be subject to local property taxation as a condition of reinstatement to the license fee under this part. Tax collectors shall verify on the reinstatement application that such a mobilehome was not enrolled prior to October 1, 1984. Any license fee and penalty which would otherwise be due under this part during the period of delinquency shall be paid to the Department of Housing and Community Development as a condition of reinstatement to the license fee.",
    "(e) Any used mobilehome, the sale of which has not been subject to sales or use tax pursuant to Section 6379 or Section 18116.5 of the Health and Safety Code, shall not qualify for reinstatement to the license fee under this part unless, in addition to the other requirements of this section, the full sales or use tax liability on the last sale, which would have been owed if the mobilehome had not been subject to property taxation, is paid.",
    "(f) The Department of Housing and Community Development, upon receiving the verified reinstatement application and determining that the requirements of this section have been complied with, shall reinstate the mobilehome to the license fee, establish a license fee renewal date for the mobilehome, and notify the county tax assessor to remove the mobilehome from the local property tax roll."]
  -- CA:10782@RTC10782.19741204
  | .vehicleDue10782 =>
    ["(a) The license fee imposed by this part does not apply to any vehicle operated by the state, or by any county, city and county, city, district, or political subdivision of the state, or the United States, as a lessee under a lease, lease-sale, or rental-purchase agreement which grants possession of the vehicle to the lessee for a period of 30 consecutive days or more.",
    "(b) The license fee imposed by this part does not apply to any privately owned schoolbus, as defined in Section 545 of the Vehicle Code, which is either:",
    "(1) Owned by a private nonprofit educational organization and operated in accordance with the rules and regulations of the Department of Education exclusively in transporting school pupils, or school pupils and employees, of such private nonprofit educational organization, or",
    "(2) Operated in accordance with the rules and regulations of the Department of Education exclusively in transporting school pupils, or school pupils and employees, of any public school or private nonprofit educational organization pursuant to a contract between a public school district or nonprofit educational organization and the owner or operator of the schoolbus.",
    "This subdivision shall not, however, be applicable to any schoolbus which is operated pursuant to any contract which requires the public school district or nonprofit educational organization to pay any amount representing the costs of registration and weight fees unless and until the contract is amended to require only the payment of an amount representing the fee required by this section."]
  -- CA:10784@RTC10784.19802859
  | .vehicleDue10784 =>
    ["(a) The license fee imposed by this part does not apply to any mobilehome as defined in Sections 18008 and 18211 of the Health and Safety Code which is sold and installed on a foundation system, pursuant to Section 18551 of the Health and Safety Code.",
    "(b) Any mobilehome exempted from the provisions of this part shall be subject to local property taxation."]
  -- CA:10785@RTC10785.198028510
  | .vehicleDue10785 =>
    ["(a) The license fee imposed by this part shall not apply to any new mobilehome as defined in Sections 18008 and 18211 of the Health and Safety Code, which is sold and installed for occupancy, in accordance with Section 18613 of the Health and Safety Code, on or after July 1, 1980.",
    "(b) Any new mobilehome exempted from the provisions of this part shall be subject to local property taxation."]
  -- CA:10788@RTC10788.19803711
  | .vehicleDue10788 =>
    ["(a) With respect to mobilehomes or trailer coaches subject to the provisions of this part, which are owned by, and which constitute the principal place of residence of, a disabled veteran who is blind in both eyes, has lost the use of two or more limbs, or is totally disabled as a result of injury or disease incurred in military service or the unmarried surviving spouse of such a veteran:",
    "(1) The first twenty thousand dollars ($20,000) of the market value of the mobilehome or trailer coach shall be exempt from the license fee imposed by this part, or",
    "(2) In the case of a disabled veteran or the unmarried surviving spouse whose household income, as defined in Section 20504, does not exceed the amounts specified in Section 20585, the first thirty thousand dollars ($30,000) of the market value of the mobilehome or trailer coach, shall be exempt from the license fee imposed by this part.",
    "(b) For purposes of this section, “veteran” is defined as specified in subdivision (o) of Section 3 of Article XIII of the Constitution.",
    "(c) No veteran shall be eligible for this exemption unless he or she was a resident of California at the time of his or her entry into military or naval service, or unless he or she was a resident of the state on November 7, 1972, if he or she is blind or has lost the use of two or more limbs, or on January 1, 1975, if he or she was totally disabled.",
    "(d) As used in this section “mobile home” and “trailer coach” which are owned by the veteran includes:",
    "(1) Property owned by the veteran with the veteran’s spouse as a joint tenancy, tenancy in common or as community property;",
    "(2) Property owned by the veteran or the veteran’s spouse as separate property;",
    "(3) Property owned with one or more other persons to the extent of the interest owned by the veteran, the veteran’s spouse, or both the veteran and the veteran’s spouse;",
    "(4) Property owned by the veteran’s unmarried surviving spouse with one or more other persons to the extent of the interest owned by the veteran’s unmarried surviving spouse.",
    "(e) For purposes of this section, “blind in both eyes” means having a visual acuity of 5/200 or less; “losing the use of a limb” means that the limb has been amputated or its use has been lost by reason of ankylosis, progressive muscular dystrophies, or paralysis; and “totally disabled” means that the United States Veterans Administration or the military service from which such veteran was discharged has rated the disability at 100 percent or has rated the disability compensation at 100 percent by reason of being unable to secure or follow a substantially gainful occupation."]
  -- CA:10789@RTC10789.19976671
  | .vehicleDue10789 =>
    ["The license fee imposed by this part does not apply to the following:",
    "(a) Any vehicle purchased with federal funds under the authority of paragraph (2) of subsection (b) of Section 1612 of Title 49 of the United States Code or Chapter 35 (commencing with Section 3000) of Title 42 of the United States Code for the purpose of providing specialized transportation services to senior citizens and handicapped persons by public and private nonprofit operators of specialized transportation services, including a consolidated transportation service agency designated pursuant to Section 15975 of the Government Code.",
    "(b) Any vehicle operated solely for the purpose of providing specialized transportation services to senior citizens and persons with disabilities, by a nonprofit, public benefit consolidated transportation service agency designated under Section 15975 of the Government Code. The exemption provided by this subdivision shall not apply to more than 600 vehicles at any given time."]
  -- CA:11050@RTC11050.20172011
  | .vehicleDue11050 =>
    ["For purposes of this chapter, the following terms have the following meanings:",
    "(a) “Transportation purposes” means both of the following:",
    "(1) The research, planning, construction, improvement, maintenance, and operation of public streets and highways (and their related public facilities for nonmotorized traffic), including the mitigation of their environmental effects, the payment for property taken or damaged for the foregoing purposes, and the administrative costs necessarily incurred in the foregoing purposes.",
    "(2) The research, planning, construction, improvement, maintenance, and operation of public transportation systems (and their related equipment and fixed facilities), including the mitigation of their environmental effects, the payment for property taken or damaged for the foregoing purposes, and the administrative costs necessarily incurred in the foregoing purposes.",
    "(b) “Transportation improvement fee” means a supplemental charge added to the fee imposed pursuant to Chapter 2 (commencing with Section 10751).",
    "(c) “Vehicle” means every vehicle that is subject to the fee in Chapter 2 (commencing with Section 10751), except the following:",
    "(1) A commercial vehicle with an unladen weight of more than 10,000 pounds.",
    "(2) A vehicle exempted pursuant to the Vehicle Code from the payment of registration fees.",
    "(3) A vehicle for which a certificate of nonoperation has been filed with the Department of Motor Vehicles pursuant to Section 4604 of the Vehicle Code, during the period of time covered by the certificate.",
    "(4) A vehicle described in Section 5004 of the Vehicle Code.",
    "(5) A vehicle issued apportioned registration pursuant to the International Registration Plan."]
  -- CA:11051@RTC11051.20172012
  | .vehicleDue11051 =>
    ["(a) In addition to any other fee imposed on a vehicle by this code or the Vehicle Code, a transportation improvement fee is hereby imposed on each vehicle as defined in subdivision (c) of Section 11050 effective on January 1, 2018, or as soon after that date as the department is able to commence collection of the fee. The transportation improvement fee shall be in the amounts specified in Section 11052.",
    "(b) The department shall collect the fee at the same time and in the same manner as the department collects the vehicle registration fee pursuant to Section 9250 of the Vehicle Code.",
    "(c) The fee imposed pursuant to this chapter is imposed for the privilege of a resident of California to operate upon the public highways a vehicle or trailer coach, the registrant of which is subject to the fee under Chapter 2 (commencing with Section 10751).",
    "(d) The revenues from the transportation improvement fee imposed by this chapter shall be available for expenditure only on transportation purposes as provided in Section 11053."]
  -- CA:11052@RTC11052.2017531
  | .vehicleDue11052 =>
    ["(a) The annual amount of the transportation improvement fee shall be based on the market value of the vehicle, as determined by the department pursuant to Sections 10753, 10753.2, and 10753.5, using the following schedule:",
    "(1) Vehicles with a vehicle market value range between zero dollars ($0) and four thousand nine hundred ninety-nine dollars ($4,999), a fee of twenty-five dollars ($25).",
    "(2) Vehicles with a vehicle market value range between five thousand dollars ($5,000) and twenty-four thousand nine hundred ninety-nine dollars ($24,999), a fee of fifty dollars ($50).",
    "(3) Vehicles with a vehicle market value range between twenty-five thousand dollars ($25,000) and thirty-four thousand nine hundred ninety-nine dollars ($34,999), a fee of one hundred dollars ($100).",
    "(4) Vehicles with a vehicle market value range between thirty-five thousand dollars ($35,000) and fifty-nine thousand nine hundred ninety-nine dollars ($59,999), a fee of one hundred fifty dollars ($150).",
    "(5) Vehicles with a vehicle market value range of sixty thousand dollars ($60,000) and higher, a fee of one hundred seventy-five dollars ($175).",
    "(b) On January 1, 2020, and every January 1 thereafter, the department shall adjust the transportation improvement fee imposed under subdivision (a) by increasing the fee for each vehicle market range in an amount equal to the increase in the California Consumer Price Index for the prior year, except the first adjustment shall cover the prior two years, as calculated by the Department of Finance, with amounts equal to or greater than fifty cents ($0.50) rounded to the highest whole dollar. The incremental change shall be added to the associated fee rate for that year.",
    "(c) Any changes to the transportation improvement fee imposed in subdivision (a) that are enacted by the Legislature subsequent to January 1, 2018, shall be deemed to be changes to the base fee for purposes of the California Consumer Price Index calculation and adjustment performed pursuant to subdivision (b)."]
  -- CA:10783@RTC10783.20223823
  | .vehicleDue10783A =>
    ["(a) The license fee imposed by this part does not apply to a passenger vehicle, a motorcycle, or a commercial vehicle of less than 8,001 pounds unladen weight, unless the vehicle is used for transportation for hire, compensation, or profit, if the vehicle is owned by any disabled veteran, as defined in Section 295.7 of the Vehicle Code, any former American prisoner of war, or any veteran who is a Congressional Medal of Honor recipient.",
    "(b) The exemption granted by subdivision (a) does not extend more than one vehicle owned by the veteran, or former American prisoner of war, and is applicable to the same vehicle as described in subdivision (b) of Section 9105 of the Vehicle Code.",
    "(c) (1) The Department of Motor Vehicles may require any disabled veteran applying for an exemption under this section to submit a certificate signed by a physician or surgeon substantiating the disability.",
    "(2) The Department of Motor Vehicles may require any person applying for an exemption under this section for either of the following reasons to do any of the following:",
    "(A) By reason of the person’s status as a former American prisoner of war, to show, by satisfactory proof, the person’s former prisoner-of-war status.",
    "(B) By reason of the person’s status of receiving the Congressional Medal of Honor, to show, by satisfactory proof, that the person is a Congressional Medal of Honor recipient.",
    "(d) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:10783@RTC10783.20223824
  | .vehicleDue10783B =>
    ["(a) The license fee imposed by this part does not apply to a passenger vehicle, a motorcycle, or a commercial vehicle of less than 8,001 pounds unladen weight, unless the vehicle is used for transportation for hire, compensation, or profit, if the vehicle is owned by any disabled veteran, as defined in Section 295.7 of the Vehicle Code, any former American prisoner of war, a Purple Heart recipient, or any veteran who is a Congressional Medal of Honor recipient.",
    "(b) The exemption granted by subdivision (a) does not extend to more than one vehicle owned by the veteran, a Purple Heart recipient, or former American prisoner of war, and is applicable to the same vehicle as described in subdivision (b) of Section 9105 of the Vehicle Code.",
    "(c) (1) The Department of Motor Vehicles may require any disabled veteran applying for an exemption under this section to submit a certificate signed by a physician or surgeon substantiating the disability.",
    "(2) The Department of Motor Vehicles may require any person applying for an exemption under this section for either of the following reasons to do any of the following:",
    "(A) By reason of the person’s status as a former American prisoner of war, to show, by satisfactory proof, the person’s former prisoner-of-war status.",
    "(B) By reason of the person’s status of receiving the Congressional Medal of Honor, to show, by satisfactory proof, that the person is a Congressional Medal of Honor recipient.",
    "(C) By reason of the person’s status of receiving the Purple Heart, to show, by satisfactory proof, that the person is a Purple Heart recipient.",
    "(d) This section shall become operative on January 1, 2027."]
  -- CA:10783.2@RTC10783.2.20223825
  | .vehicleDue10783_2A =>
    ["(a) The license fee imposed by this part does not apply to a passenger vehicle, a motorcycle, or a commercial vehicle of less than 8,001 pounds unladen weight, unless the vehicle is used for transportation for hire, compensation, or profit, if the vehicle is owned by either of the following:",
    "(1) The surviving spouse of a former American prisoner of war who has elected under subdivision (c) of Section 5101.5 of the Vehicle Code to retain the special license plates.",
    "(2) The surviving spouse of a Congressional Medal of Honor recipient who has elected under subdivision (d) of Section 5101.6 of the Vehicle Code to retain the special license plates.",
    "(b) The exemption granted by subdivision (a) does not extend to more than one vehicle owned by the surviving spouse, and is applicable to the same vehicle as described in subdivision (b) of Section 9105 of the Vehicle Code.",
    "(c) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:10783.2@RTC10783.2.2023131206
  | .vehicleDue10783_2B =>
    ["(a) The license fee imposed by this part does not apply to a passenger vehicle, a motorcycle, or a commercial vehicle of less than 8,001 pounds unladen weight, unless the vehicle is used for transportation for hire, compensation, or profit, if the vehicle is owned by any of the following:",
    "(1) The surviving spouse of a former American prisoner of war who has elected under subdivision (c) of Section 5101.5 of the Vehicle Code to retain the special license plates.",
    "(2) The surviving spouse of a Congressional Medal of Honor recipient who has elected under subdivision (d) of Section 5101.6 of the Vehicle Code to retain the special license plates.",
    "(3) The surviving spouse of a Purple Heart recipient who has elected to retain the special license plates issued under Section 5101.8 of the Vehicle Code.",
    "(b) The exemption granted by subdivision (a) does not extend to more than one vehicle owned by the surviving spouse, and is applicable to the same vehicle as described in subdivision (b) of Section 9105 of the Vehicle Code.",
    "(c) This section shall become operative on January 1, 2027."]
  -- CA:10752.1@RTC10752.1.2011354
  | .vehicleDue10752_1 =>
    ["(a) The annual amount of the license fee for a trailer coach which is required to be moved under permit as authorized in Section 35790 of the Vehicle Code shall be a sum equal to the following percentage of the market value of the vehicle as determined by the department:",
    "(1) Sixty-five hundredths of 1 percent on and after January 1, 2005, and before May 19, 2009.",
    "(2) One percent for initial and renewal registrations due on and after May 19, 2009, but before July 1, 2011.",
    "(3) Sixty-five hundredths of 1 percent for initial and renewal registrations due on and after July 1, 2011.",
    "(b) Notwithstanding Chapter 5 (commencing with Section 11001) or any other law to the contrary, all revenues (including penalties), less refunds, attributable to that portion of the rate imposed pursuant to this section in excess of 0.65 percent shall be deposited in the General Fund."]
  -- CA:10752.2@RTC10752.2.2012728168
  | .vehicleDue10752_2 =>
    ["(a) For initial or renewal registrations due on and after May 19, 2009, but before July 1, 2011, in addition to the annual license fee for a vehicle, other than a commercial motor vehicle described in Section 9400.1 of the Vehicle Code, imposed pursuant to Sections 10752 and 10752.1, a sum equal to 0.15 percent of the market value of the vehicle as determined by the department, shall be added to that annual fee.",
    "(b) Notwithstanding Chapter 5 (commencing with Section 11001) or any other law to the contrary, all revenues (including penalties), less refunds, derived from fees collected pursuant to subdivision (a) shall be deposited in the General Fund and transferred to the Local Safety and Protection Account, which is hereby established in the Transportation Tax Fund. Notwithstanding Section 13340 of the Government Code, all moneys in the account are hereby continuously appropriated, without regard to fiscal year, to the Controller for allocation pursuant to Sections 29553, 30061, and 30070 of the Government Code, Section 13821 of the Penal Code, and Sections 18220 and 18220.1 of the Welfare and Institutions Code. All revenue derived from subdivision (a) that is received after June 30, 2011, shall be deemed to have been received during the 2010–11 fiscal year for purposes of allocation by the Controller."]
  -- CA:10752.5@RTC10752.5.20096051
  | .vehicleDue10752_5 =>
    ["(a) The additional revenue resulting from the amendments made to Sections 10752 and 10752.1, and the addition of Section 17052.2, by Chapter 18 of the Statutes of 2009, Third Extraordinary Session, is not revenue derived from taxes imposed pursuant to this part that is subject to subdivision (a) of Section 15 of Article XI of the California Constitution, for purposes of a local ordinance that governs the expenditure of funds received by Nevada County from the taxes imposed pursuant to this part.",
    "(b) This section shall cease to be operative on July 1, 2011, unless the Director of Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this section shall cease to be operative on July 1, 2013."]
  -- CA:10753.2@RTC10753.2.200421132
  | .vehicleDue10753_2 =>
    ["(a) After determining the cost price to the purchaser, as provided in this article, the department shall classify or reclassify every vehicle, other than a trailer or semitrailer, as described in subdivision (a) of Section 5014.1 of the Vehicle Code, in its proper class according to the classification plan set forth in this section.",
    "(b) For the purpose of this part, a classification plan is established consisting of the following classes: a class from zero dollars ($0) to and including forty-nine dollars and ninety-nine cents ($49.99); a class from fifty dollars ($50) to and including one hundred ninety-nine dollars and ninety-nine cents ($199.99); and thereafter a series of classes successively set up in brackets having a spread of two hundred dollars ($200), consisting of a number of classes that will permit classification of all vehicles.",
    "(c) The market value of a vehicle, other than a trailer or semitrailer, as described in subdivision (a) of Section 5014.1 of the Vehicle Code, for each registration year, starting with the year the vehicle was first sold to a consumer as a new vehicle, or the year the vehicle was first purchased or assembled by the person applying for original registration in this state, or the year the vehicle was sold to the current registered owner as a used vehicle, shall be as follows: for the first year, 100 percent of a sum equal to the middle point between the extremes of its class as established in subdivision (b); for the second year, 90 percent of that sum; for the third year, 80 percent of that sum; for the fourth year, 70 percent of that sum; for the fifth year, 60 percent of that sum; for the sixth year, 50 percent of that sum; for the seventh year, 40 percent of that sum; for the eighth year, 30 percent of that sum; for the ninth year, 25 percent of that sum; and for the 10th year, 20 percent of that sum; and for the 11th year and each succeeding year, 15 percent of that sum; provided, however, that the minimum tax shall be the sum of one dollar ($1). Notwithstanding this subdivision, the market value of a trailer coach first sold on and after January 1, 1966, that is required to be moved under permit as authorized in Section 35790 of the Vehicle Code, shall be determined by the schedule in Section 10753.3.",
    "(d) Notwithstanding any other provision of law, this section is operative for the period beginning on and after the effective date of the act amending this subdivision."]
  -- CA:10753.3@RTC10753.3.19741051
  | .vehicleDue10753_3 =>
    ["(a) Except as otherwise provided in subdivision (b), the market value of a trailer coach which must be moved under permit, for each registration year of its life, shall be as follows: for the first year, 85 percent of a sum equal to the middle point between the extremes of its class as established in subdivision (b) of Section 10753.2; for the second year, 70 percent of such sum; for the third year, 55 percent of such sum; for the fourth year, 45 percent of such sum; for the fifth year, 40 percent of such sum; for the sixth year, 35 percent of such sum; for the seventh year, 30 percent of such sum; for the eighth year, 25 percent of such sum; for the ninth year, 24 percent of such sum; for the 10th year, 23 percent of such sum; for the 11th year, 22 percent of such sum; for the 12th year, 21 percent of such sum; for the 13th year, 20 percent of such sum; for the 14th year, 19 percent of such sum; for the 15th year, 18 percent of such sum; for the 16th year, 17 percent of such sum; for the 17th year, 16 percent of such sum; for the 18th year and each succeeding year, 15 percent of such sum.",
    "(b) For the purposes of this section, the market value of vehicles which have been previously registered and which, because they are being converted to year-round registration, become subject to registration twice during the 1976 calendar year, shall be deemed to be the same throughout the 1976 calendar year and shall not change until the registration subsequently expires."]
  -- CA:10753.4@RTC10753.4.19761043
  | .vehicleDue10753_4 =>
    ["(a) Notwithstanding any other provisions of law, every dealer who sells a trailer coach required to be moved under permit shall state on a certificate attached to the sales contract the cost price upon which the vehicle license fee is computed separately from the cost of accessories or other charges for such trailer coach.",
    "(b) The department shall determine what items shall be included and what items shall not be included in the cost price upon which the vehicle license fee is computed for a trailer coach required to be moved under a permit and the manner of computation of such cost price. The department shall notify every dealer authorized to sell a trailer coach required to be moved under a permit of (1) the requirement that the sales contract state the cost price upon which the vehicle license fee is computed separately from the cost of accessories or other charges for such trailer coaches and (2) the manner in which such cost price is to be determined."]
  -- CA:10753.6@RTC10753.6.1977373
  | .vehicleDue10753_6 =>
    ["(a) Notwithstanding any other provisions of this part, the cost of any modifications to any vehicle which are necessary to enable a disabled person to use or operate such vehicle shall be excluded from the determination of the market value of the vehicle, for purposes of determining the license fee imposed by any provision of this part.",
    "(b) (1) The department, pursuant to the request of a qualified disabled owner of a vehicle which was registered prior to the effective date of this section, shall exclude from the market value of such vehicle the cost of any modification or alteration required to adapt such vehicle to such disabled person’s needs as either a driver or passenger, if such cost was previously included in the determination of the market value of such vehicle.",
    "(2) There shall be no reduction in the amount of vehicle license fees or market value determination pursuant to this section with regard to fees imposed prior to the effective date of this section.",
    "(3) For purposes of paragraph (1), a “qualified disabled owner” means a disabled person who qualifies for a distinguishing license plate or placard under Section 22511.5 of the Vehicle Code whose vehicle was registered prior to the effective date of this section."]
  -- CA:10753.7@RTC10753.7.200359410
  | .vehicleDue10753_7 =>
    ["(a) Upon the sale or transfer of ownership of a used vehicle currently registered in this state, if any license fee due thereon has already been paid, no adjustment of the current year license fee shall be made.",
    "(b) Any adjustment of vehicle license fees, based upon a redetermination of market value pursuant to subdivision (a) of Section 10753 and modification of vehicle license fee classification pursuant to Section 10753.2, shall occur upon the expiration of current registration and shall be reflected in the fees due for the first renewal of registration following the sale or transfer of ownership of that used vehicle."]
  -- CA:10770@RTC10770.19986012
  | .vehicleCollect10770 =>
    ["(a) If the fee for an original registration is not paid within 20 days after it becomes delinquent, a penalty equal to 20 percent of the fee shall be added and collected with the fee.",
    "(b) A penalty of 20 percent of the license fee shall be added on any application for original or renewal of year-round or annual registration made later than midnight of the date of expiration or on or after the date penalties become due. This penalty shall be computed after the vehicle license fee has been combined with the registration and weight fees as provided in Sections 9250 and 9400 of the Vehicle Code.",
    "(c) Notwithstanding subdivision (a), any penalty that became due prior to January 1, 1978, shall be computed at the rate of penalty which was then in effect."]
  -- CA:10851@RTC10851.197413307
  | .vehicleCollect10851 =>
    ["Except as otherwise provided, the vehicle license fee is due and payable to the department each year on or before the expiration date assigned by the director. The fee shall be paid to the department at the time provided in the Vehicle Code for the registration or renewal of registration of the vehicle.",
    "This section shall become operative on July 1, 1977, unless a later enacted statute, which is chaptered before July 1, 1977, deletes or extends such date."]
  -- CA:10856@RTC10856.19986001
  | .vehicleCollect10856 =>
    ["(a) Except as provided in Section 9553 of the Vehicle Code, upon receipt of the application for renewal of registration, the department shall collect the required fee for the current registration year. No penalty shall be imposed if the department receives the application prior to or on the date the vehicle is first operated, moved, or left standing upon any highway during its current registration year and the applicant has timely filed, pursuant to subdivision (a) of Section 4604 of the Vehicle Code, a certification that the vehicle will not be operated, moved, or left standing upon any highway during the current registration year without first making an application for registration of the vehicle, including full payment of fees.",
    "(b) If an application for renewal of registration is accompanied by an application for transfer of title, that application may be made without incurring a penalty for delinquent payment of fees not later than 20 days after the date the vehicle is first operated, moved, or left standing on any highway if a certification pursuant to subdivision (a) of Section 4604 of the Vehicle Code was timely filed with the department.",
    "(c) Upon receipt of an application for original registration, the department shall collect the required fee for the current registration year. No penalty shall be imposed if the department receives the application and fee within 20 days after the fee becomes due."]
  -- CA:10858@RTC10858.19837591
  | .vehicleCollect10858 =>
    ["(a) When a transferee or purchaser of a vehicle applies for transfer of registration, as provided in Section 5902 of the Vehicle Code, and it is determined by the department that vehicle license fee penalties accrued prior to the purchase of the vehicle and that the transferee or purchaser was not cognizant of the nonpayment of the vehicle license fee for the current or prior registration years, the department may waive the vehicle license fee penalties upon payment of the vehicle license fees due.",
    "(b) Other provisions of this code notwithstanding, the Director of Motor Vehicles may, at his discretion, investigate into the circumstances of any application for registration to ascertain if penalties had accrued through no fault or intent of the owner. Provided such circumstances prevail, the director may waive any penalties upon payment of the license fee then due.",
    "(c) When a transferee or purchaser of a vehicle applies for transfer of registration of a vehicle, and it is determined by the department that license fees for the vehicle for any year are unpaid and due, that the fees became due prior to the transfer or purchase of the vehicle by the transferee or purchaser, and that the transferee or purchaser was not cognizant of the fact that the fees were unpaid and due, the department may waive the fees and any penalty thereon when both of the following conditions exist:",
    "(1) The license plate assigned to the vehicle displays a validating device issued by the department, and the validating device contains the year number of the registration year for which the transferee or purchaser is requesting a waiver of fees and penalties.",
    "(2) The transferee or purchaser has submitted to the department the registration card that indicates the vehicle is registered for the registration year indicated on the validating device displayed on the license plate assigned to the vehicle.",
    "(d) Upon the transfer of a vehicle for which license fees and any penalties thereon are unpaid and due, such fees and penalties are, notwithstanding the provisions of Article 2 (commencing with Section 10876), the personal debt of the transferor of the vehicle who did not pay the fees and penalties when they became due or accrued. The fees and penalties may be collected by the department in an appropriate civil action if the department has waived the fees and penalties pursuant to subdivision (c)."]
  -- CA:10879@RTC10879.199412112
  | .vehicleCollect10879 =>
    ["In the case of leased vehicles, for purposes of Section 10877, this section, and Article 6 (commencing with Section 9800) of Chapter 6 of Division 3 of the Vehicle Code, the following shall apply:",
    "(a) (1) Except as provided in subdivision (b), in the event the lessor designates the address of the lessee under subdivision (a) of Section 4453.5 of the Vehicle Code and provides the Department of Motor Vehicles with the address of the lessor, at a time and in the form and manner required by the department, the lessee shall be solely liable for the following, and any interest, penalties, or service fees added thereto:",
    "(A) Penalties resulting from the delinquent registration of the leased vehicle.",
    "(B) Penalties for offenses relating to the standing or parking of a vehicle for which a notice of parking violation has been served on the owner.",
    "(C) Any court-imposed fines or penalty assessments that are subject to collection by the department.",
    "(2) Except as provided in paragraph (3), the lien described in Section 9800 of the Vehicle Code shall remain in full force and effect for all unpaid penalties, fines, and fees described in this subdivision, including related interest, if any.",
    "(3) Upon a bona fide sale or transfer of the vehicle, the lien on the vehicle being sold or transferred shall be released if the lessor has paid the registration and license fees within 30 days after the lessor is issued notice and demand by the Franchise Tax Board in accordance with subdivision (b).",
    "(4) Any amount that is owed by the lessee under paragraph (1) at the time the lien is released in accordance with paragraph (3) shall constitute a lessee liability enforceable under Section 9805 of the Vehicle Code and collectible in accordance with Section 10878 of this code.",
    "(b) If, within 30 days after notice and demand is issued to the lessor by the Franchise Tax Board, the lessor fails to pay the registration and license fees required to register the vehicle, all of the following shall apply to the lessor:",
    "(1) The lessor shall remain solely liable for those registration and license fees.",
    "(2) The lessor shall be jointly and severally liable with the lessee for the amounts described in paragraph (1) of subdivision (a).",
    "(3) The lessor shall not be subject to relief under Section 4760 or 9561 of the Vehicle Code or any other law."]
  -- CA:10902@RTC10902.20037192
  | .vehicleCollect10902 =>
    ["(a) In the event of a constructive total loss, in which the repair value exceeds the market value of the vehicle less the anticipated salvage value, or a nonrepairable vehicle, or an unrecovered total loss, due to a theft, of a vehicle, the in-lieu fee portion of the vehicle license fee that has been paid, less any offset provided in Section 10754, shall be refunded to the current registered owner (the owner of the salvage value of the vehicle), or credited against the vehicle license fee owed on the owner’s replacement vehicle. The amount refunded or credited shall be based upon one-twelfth of the annual in-lieu fee, less any offset provided by Section 10754, for each full month that remains until the registration expires.",
    "(b) No refund or credit may be made pursuant to this section unless the vehicle owner has signed a declaration under penalty of perjury that he or she has not been cited or convicted of violating Section 23152 or 23153 of the Vehicle Code (relating to driving under the influence of alcohol or drugs) or Section 23103 as specified in Section 23103.5 of that code (which involves a substitute for an original citation of driving under the influence) in connection with the owner’s vehicle loss. If the owner has been cited under any of these code sections, the owner shall be entitled to the refund or credit upon presentation of either proof of dismissal of the citation or a finding of not guilty.",
    "(c) The Department of Motor Vehicles shall charge to vehicle owners requesting a refund or credit pursuant to this section a service fee in the amount of fifteen dollars ($15) to cover the administrative costs of processing the request.",
    "(d) In the case of a request for refund or credit with respect to a stolen vehicle, the vehicle owner may not be entitled to a refund or credit prior to 60 days from the date the theft of the vehicle is reported to the police. If a refund is received or a credit is applied to another vehicle and the stolen vehicle is subsequently recovered, the owner shall return the amount refunded or credited. If the owner receives a refund or credit, and the destroyed or stolen vehicle is scrapped and subsequently repaired by another person, the new owner shall pay the full vehicle license fee.",
    "(e) The Department of Motor Vehicles shall adopt regulations for the administration of the refunds and credits provided by this section."]
  -- CA:11001@RTC11001.19841231
  | .motorRevenue11001 =>
    ["(a) All money collected by the department for accepted applications under this part shall be reported monthly to the Controller and, at the same time, deposited in the State Treasury to the credit of the Motor Vehicle License Fee Account in the Transportation Tax Fund.",
    "Any reference in any law or regulation to the Motor Vehicle License Fee Fund shall be deemed to refer to the Motor Vehicle License Fee Account in the Transportation Tax Fund.",
    "(b) The amount of any penalties collected by the department, as provided in Sections 9553 and 9554 of the Vehicle Code and Sections 10770 and 10854 of this code, shall, for purposes of subdivision (a), be deemed to be a percentage of the total fees allocated under this section and under Section 42270 of the Vehicle Code equal to that percentage of the weight fee, registration fee, and vehicle license fee obtained when applying the total of these fees collected, excluding use tax, against the individual weight fees, registration fees, and vehicle license fees collected on each application. Penalties which cannot be allocated in accordance with this subdivision shall be allocated according to subdivision (c).",
    "(c) The amount of any penalties collected by the department, as provided in Sections 9553 and 9554 of the Vehicle Code and Sections 10770 and 10854 of this code which cannot be allocated pursuant to subdivision (b), shall, for purposes of subdivision (a), be deemed to be a percentage of the total fees allocated under this section and under Section 42270 of the Vehicle Code equal to that percentage of the ratio based on the fees previously allocated under this section and under Section 42270 of the Vehicle Code in the fiscal year preceding the calendar year for which the penalties are to be allocated. That ratio shall be reevaluated periodically and shall be adjusted to reflect any change in the fee structure that may be provided in this code or in Division 3 (commencing with Section 4000) of the Vehicle Code."]
  -- CA:11003@RTC11003.2011358
  | .motorRevenue11003 =>
    ["(a) Subject to subdivision (b), the Legislature shall annually determine and appropriate an amount for the use of the Department of Motor Vehicles and the Franchise Tax Board for the enforcement of this part.",
    "(b) For the 2011–12 fiscal year, twenty-five million dollars ($25,000,000) shall be deemed to be the cost to the Department of Motor Vehicles of collecting the motor vehicle license fees that are collected with the motor vehicle registration fees and other fees."]
  -- CA:11004@RTC11004.1949237
  | .motorRevenue11004 =>
    ["On or before the first day of December of each fiscal year, on order of the Controller, there shall be transferred from the Motor Vehicle License Fee Fund to the General Fund and set apart sufficient money in the amount of the semiannual interest necessary to be paid during the following month of January on bonds of the State issued under:",
    "(a) The “State Highways Act,” approved by the Governor March 22, 1909, and by a majority of the electors at the general election held November 8, 1910.",
    "(b) The “State Highways Act of 1915,” approved by the Governor May 20, 1915, and by a majority of the electors at the general election held November 7, 1916.",
    "(c) Section 2 of Article XVI of the Constitution as approved by a majority of the electors at a special election held July 1, 1919.",
    "(d) Section 3 of Article XVI of the Constitution, as approved by a majority of the electors at the general election held November 2, 1920.",
    "On or before the first day of June of each fiscal year, on order of the Controller, there shall be transferred from the Motor Vehicle License Fee Fund to the General Fund and set apart sufficient money in the amount of the semiannual interest and the annual redemption charges necessary to be paid during the following month of July on the bonds referred to in this section."]
  -- CA:11005@RTC11005.201636622
  | .motorRevenue11005 =>
    ["After payment of refunds therefrom and after making the deductions authorized by Section 11003 and reserving the amount determined necessary by the Pooled Money Investment Board to meet the transfers ordered or proposed to be ordered pursuant to Section 16310 of the Government Code, the balance of all motor vehicle license fees and any other money appropriated by law for expenditure pursuant to this section, deposited to the credit of the Motor Vehicle License Fee Account in the Transportation Tax Fund, and remaining unexpended in that account at the close of business on the last day of the calendar month, shall be allocated by the Controller by the 10th day of the following month in accordance with the following:",
    "(a) On and after July 1, 2011, to the Local Law Enforcement Services Account in the Local Revenue Fund 2011, as established by Section 30025 of the Government Code, for allocation to cities, counties, and cities and counties.",
    "(b) On or after July 1, 2004, but before July 1, 2011:",
    "(1) First, to the County of Orange. For the 2004–05 fiscal year, that county shall be allocated fifty-four million dollars ($54,000,000) in monthly installments. For the 2005–06 fiscal year and each fiscal year thereafter, that county shall receive, in monthly installments, an amount equal to the amount allocated under this section for the prior fiscal year, adjusted for the percentage change in the amount of revenues credited to the Motor Vehicle License Fee Account in the Transportation Tax Fund from the revenues credited to that account in the prior fiscal year. Moneys allocated to the County of Orange under this subdivision shall be used first for the service of indebtedness as provided in paragraph (1) of subdivision (a) of Section 11001.5. Any amounts in excess of the amount required for this service of indebtedness may be used by that county for any lawful purpose.",
    "(2) Second, to each city, the population of which is determined under Section 11005.3 on August 5, 2004, in an amount equal to the additional amount of vehicle license fee revenue, including offset transfers, that would be allocated to that city under Sections 11000 and 11005, as those sections read on January 1, 2004, as a result of that city’s population being determined under subdivision (a) or (b) of Section 11005.3.",
    "(3) Third, to each city that was incorporated from an unincorporated territory after August 5, 2004, in an amount equal to the product of the following two amounts:",
    "(A) The quotient derived from the following fraction:",
    "(i) The numerator is the product of the following two amounts:",
    "(I) Fifty dollars ($50) per year.",
    "(II) The fraction determined as the total amount of vehicle license fee revenue collected during the most recent fiscal year divided by the total amount of vehicle license fee revenue collected during the 2004–05 fiscal year.",
    "(ii) The denominator is the fraction determined as the actual population, as defined in subdivision (d) of Section 11005.3, of all cities during the most recent fiscal year, divided by the actual population, as defined in subdivision (d) of Section 11005.3, of all cities in the 2004–05 fiscal year.",
    "(B) The city’s population determined in accordance with Section 11005.3.",
    "(4) Fourth, to each city that was incorporated before August 5, 2004, in an amount equal to the product of the following two amounts:",
    "(A) The quotient derived from the following fraction:",
    "(i) The numerator is the product of the following two amounts:",
    "(I) Fifty dollars ($50) per year.",
    "(II) The fraction determined as the total amount of vehicle license fee revenue collected during the most recent fiscal year divided by the total amount of vehicle license fee revenue collected during the 2004–05 fiscal year.",
    "(ii) The denominator is the fraction determined as the actual population, as defined in subdivision (d) of Section 11005.3, of all cities during the most recent fiscal year, divided by the actual population, as defined in subdivision (d) of Section 11005.3, of all cities in the 2004–05 fiscal year.",
    "(B) The actual population, as defined in subdivision (d) of Section 11005.3, residing in areas annexed after August 5, 2004, as of the date of annexation.",
    "(5) Fifth, to the cities and cities and counties of this state in the proportion that the population of each city or city and county bears to the total population of all cities and cities and counties in this state, as determined by the Demographic Research Unit of the Department of Finance. For the purpose of this subdivision, the population of each city or city and county shall be determined in accordance with Section 11005.3."]
  -- CA:11006@RTC11006.201071955
  | .motorRevenue11006 =>
    ["(a) Commencing on December 31, 2001, the Controller, in consultation with the Department of Motor Vehicles and the Department of Finance, shall recalculate the distribution of the amount of motor vehicle license fees paid by commercial vehicles that are subject to Section 9400.1 of the Vehicle Code and transfer the following sums from the General Fund in the following order:",
    "(1) An amount sufficient to cover all allocations and interception of funds associated with all pledges, liens, encumbrances and priorities as set forth in Section 25350.6 of the Government Code, which shall be transferred so as to pay that allocation.",
    "(2) An amount sufficient to continue allocations to the State Treasury to the credit of the Vehicle License Fee Account of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code, which would be in the same amount had the amendments made by the act that added this section to Section 10752 of the Revenue and Taxation Code not been enacted, which shall be deposited in the State Treasury to the credit of the Vehicle License Fee Account of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code. This paragraph shall be inoperative commencing with the 2010–11 fiscal year.",
    "(3) An amount sufficient to continue allocations to the State Treasury to the credit of the Vehicle License Fee Growth Account of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code, which would be in the same amount had the amendments made by the act that added this section to Section 10752 of the Revenue and Taxation Code not been enacted, which shall be deposited in the State Treasury to the credit of the Vehicle License Fee Growth Account of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code.",
    "(4) An amount sufficient to cover all allocations and interception of funds associated with all pledges, liens, encumbrances and priorities, other than those referred to in paragraph (1), as set forth in Section 25350 and following of, Section 53584 and following of, 5450 and following of, the Government Code, which shall be transferred so as to pay those allocations.",
    "(b) The balance of any funds not otherwise allocated pursuant to subdivision (a) shall continue to be deposited to the credit of the Motor Vehicle License Fee Account in the Transportation Tax Fund and allocated to each city, county, and city and county as otherwise provided by law.",
    "(c) In enacting paragraphs (1) and (4) of subdivision (a), the Legislature declares that paragraphs (1) and (4) of subdivision (a), shall not be construed to obligate the State of California to make any payment to a city, city and county, or county from the Motor Vehicle License Fee Account in the Transportation Tax Fund in any amount or pursuant to any particular allocation formula, or to make any other payment to a city, city and county, or county, including, but not limited to, any payment in satisfaction of any debt or liability incurred or so guaranteed if the State of California had not so bound itself prior to the enactment of this section.",
    "(d) Notwithstanding subdivisions (a) and (b), on and after July 1, 2010, that amount equal to the amount that would have been transferred pursuant to paragraph (2) of subdivision (a) had the act adding this subdivision not been enacted, shall not be transferred from the General Fund."]
  -- CA:11053@RTC11053.201892189
  | .motorRevenue11053 =>
    ["Revenues from the transportation improvement fee, after deduction of the department’s administrative costs related to this chapter, shall be transferred by the department to the Controller for deposit as follows:",
    "(a) Commencing with the 2017–18 fiscal year, three hundred fifty million dollars ($350,000,000), plus an annual increase for inflation as determined in subdivision (b) of Section 11052 for this proportional share, shall annually be deposited into the Public Transportation Account. The Controller shall, each month, transfer one-twelfth of this amount, except in the 2017–18 fiscal year, when the Controller shall transfer one-sixth of this amount, to accumulate a total of three hundred fifty million dollars ($350,000,000) plus the inflation adjustment amount in each fiscal year. The Controller may adjust the amount transferred in the final month or months of each fiscal year if necessary to achieve the annual amount specified in this subdivision. For each fiscal year commencing with the 2017–18 fiscal year, the annual Budget Act shall include an appropriation for 70 percent of these revenues to be allocated to the Transit and Intercity Rail Capital Program (Part 2 (commencing with Section 75220) of Division 44 of the Public Resources Code), pursuant to Section 99312.4 of the Public Utilities Code. The remaining 30 percent of these revenues shall be continuously appropriated to the Controller for allocation under the State Transit Assistance Program, pursuant to subdivision (c) of Section 99312.1 of the Public Utilities Code.",
    "(b) Commencing with the 2017–18 fiscal year, two hundred fifty million dollars ($250,000,000) shall annually be deposited into the State Highway Account for appropriation by the annual Budget Act to the Solutions for Congested Corridor Program created pursuant to Section 2391 of the Streets and Highways Code. The Controller shall, each month, transfer one-twelfth of this amount, except in the 2017–18 fiscal year, when the Controller shall transfer one-sixth of this amount, to accumulate a total of two hundred fifty million dollars ($250,000,000) in each fiscal year. The Controller may adjust the amount transferred in the final month or months of each fiscal year if necessary to achieve the annual amount specified in this subdivision.",
    "(c) The remaining revenues after the transfers made in subdivisions (a) and (b) shall be deposited into the Road Maintenance and Rehabilitation Account created pursuant to Section 2031 of the Streets and Highway Code."]
  -- CA:10754.11@RTC10754.11.200461011
  | .motorRevenue10754_11 =>
    ["(a) (1) On August 15, 2006, the Controller shall transfer from the General Fund to the Gap Repayment Fund, which is hereby created in the State Treasury, an amount equal to the total amount of offsets that were applied to new vehicle registrations before October 1, 2003, and that were applied to vehicle license fees with a due date before October 1, 2003, that were not transferred into the Motor Vehicle License Fee Account in the Transportation Tax Fund and the Local Revenue Fund due to the operation of Item 9100-102-0001 of Section 2.00 of the Budget Act of 2003. The amount of this transfer shall include transfers not made for offsets applied on or after June 20, 2003, transfers required under clause (iii) of subparagraph (B) of paragraph (2) of subdivision (a) of Section 11000 as that section read on June 30, 2004, and the additional amounts required to be transferred to the Local Revenue Fund pursuant to paragraph (2) of subdivision (a) of Section 11001.5 and paragraph (2) of subdivision (d) of that same section, less any amount that was appropriated under clause (iii) of subparagraph (D) of paragraph (3) of subdivision (a) of Section 10754, as that section read on June 30, 2004.",
    "(2) The Controller may make the transfer required by paragraph (1) prior to August 15, 2006, if that transfer is authorized by the Legislature.",
    "(b) Moneys in the Gap Repayment Fund are hereby appropriated to the Controller for allocation by the Controller to each city, county, and city and county in an amount equal to the amount that was not allocated to each of these entities due to the operation of Item 9100-102-001 of Section 2.00 of the Budget Act of 2003, less any amount that was allocated to each entity under clause (ii) of subparagraph (D) of paragraph (3) of subdivision (a) of Section 10754, as that section read on June 30, 2004.",
    "(c) This section is operative for the period beginning on and after July 1, 2004."]
  -- CA:11001.5@RTC11001.5.201929136
  | .motorRevenue11001_5 =>
    ["(a) (1) Notwithstanding Section 11001, and except as provided in paragraph (2) and in subdivisions (b) and (d), 24.33 percent, and on and after July 1, 2004, 74.9 percent, of the moneys collected by the department under this part shall be reported monthly to the Controller, and at the same time, deposited in the State Treasury to the credit of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code. All other moneys collected by the department under this part shall continue to be deposited to the credit of the Motor Vehicle License Fee Account in the Transportation Tax Fund and in accordance with the following:",
    "(A) Before July 1, 2011, first allocated to the County of Orange as provided in subdivision (b) of Section 11005 and as necessary for the service of indebtedness as pledged by Sections 25350.6 and 53585.1 of the Government Code and in accordance with written instructions provided by the Controller under Sections 25350.7, 25350.9, and 53585.1 of the Government Code, and the balance shall be allocated to each city and city and county as otherwise provided by law.",
    "(B) On and after July 1, 2011, allocated pursuant to subdivision (a) of Section 11005.",
    "(2) For the period beginning on and after July 1, 2003, and ending on February 29, 2004, the Controller shall deposit an amount equal to 28.07 percent of the moneys collected by the department under this part in the State Treasury to the credit of the Local Revenue Fund. All other moneys collected by the department under this part shall continue to be deposited to the credit of the Motor Vehicle License Fee Account in the Transportation Tax Fund and allocated to each city, county, and city and county as otherwise provided by law.",
    "(b) (1) Notwithstanding Section 11001, net funds collected as a result of procedures developed for greater compliance with vehicle license fee laws in order to increase the amount of vehicle license fee collections shall be reported monthly to the Controller, and at the same time, deposited in the State Treasury to the credit of the Vehicle License Collection Account of the Local Revenue Fund as established pursuant to Section 17600 of the Welfare and Institutions Code. All revenues in excess of fourteen million dollars ($14,000,000) in the 2004–05 fiscal year and in any fiscal year thereafter shall be allocated to cities, counties, and cities and counties as follows:",
    "(A) (i) Fifty percent shall be paid to the cities and cities and counties of this state in the proportion that the population of each city or city and county bears to the total population of all cities and cities and counties in this state, as determined by the Demographic Research Unit of the Department of Finance. For purposes of this subparagraph, the population of each city or city and county is that population determined by the last federal decennial or special census, or a subsequent census validated by the Demographic Research Unit or subsequent estimate prepared pursuant to Section 2107.2 of the Streets and Highways Code.",
    "(ii) In the case of a city incorporated subsequent to the last federal census, or a subsequent census validated by the Demographic Research Unit, the Demographic Research Unit shall determine the population of the city. In the case of unincorporated territory annexed to a city subsequent to the last federal census, or a subsequent census validated by the Demographic Research Unit, the Demographic Research Unit shall determine the population of the annexed territory by the use of any federal decennial or special census, or estimate prepared pursuant to Section 2107.2 of the Streets and Highways Code. In the case of the consolidation of one city with another subsequent to the last federal census, or a subsequent census validated by the Demographic Research Unit, the population of the consolidated city, for the purpose of this subparagraph, is the aggregate population of the respective cities as determined by the last federal census, or a subsequent census or estimate validated by the Demographic Research Unit.",
    "(B) Fifty percent shall be paid to the counties and cities and counties in the proportion that the population of each county or city and county bears to the total population of all counties and cities and counties, as determined by the Demographic Research Unit. For purposes of this subparagraph, the population of each county or city and county is that determined by the last federal census, or subsequent census validated by the Demographic Research Unit, or as determined by Section 11005.6 of the Revenue and Taxation Code.",
    "(2) The amendments made to this section by the act that added this paragraph are operative upon the enactment of that act. However, the amendments made by the act that added this paragraph apply to revenues in the Vehicle License Collection Account in excess of fourteen million dollars ($14,000,000) in the 2004–05 fiscal year and any fiscal year thereafter.",
    "(c) Notwithstanding Section 11001, 25.72 percent of the moneys collected by the department on or after August 1, 1991, and before August 1, 1992, under this part shall be reported monthly to the Controller, and at the same time, deposited in the State Treasury to the credit of the Local Revenue Fund, as established pursuant to Section 17600 of the Welfare and Institutions Code. All other moneys collected by the department under this part shall continue to be deposited to the credit of the Motor Vehicle License Fee Account in the Transportation Tax Fund and allocated to each city, county, and city and county as otherwise provided by law.",
    "(d) Notwithstanding any other provision of law, both of the following apply:",
    "(1) This section is operative for the period beginning on and after March 1, 2004.",
    "(2) It is the intent of the Legislature that the total amount deposited by the Controller in the State Treasury to the credit of the Local Revenue Fund for the 2003–04 fiscal year be equal to the total amount that would have been deposited to the credit of the Local Revenue Fund if paragraph (1) of subdivision (a) was applied during that entire fiscal year. The department shall calculate and notify the Controller of the adjustment amounts that are required by this paragraph to be deposited in the State Treasury to the credit of the Local Revenue Fund. The amounts deposited in the State Treasury to the credit of the Local Revenue Fund pursuant to this paragraph shall be deemed to have been deposited during the 2003–04 fiscal year.",
    "(e) This section does not amend nor is it intended to amend or impair Section 25350 and following of, Section 53584 and following of, the Government Code, or any other statute dealing with the interception of funds."]
  -- CA:11004.5@RTC11004.5.19593
  | .motorRevenue11004_5 =>
    ["The Controller shall deduct from the allocations he would otherwise make pursuant to Section 11005, the amounts chargeable to each city, county, and city and county under Section 40516 of the Vehicle Code, and transfer that amount to the Motor Vehicle Fund in augmentation of the funds available for the support of the Department of California Highway Patrol.",
    "The Controller shall make such deductions at the time of the first allocation which occurs after the filing with him of the charges certified by the Commissioner of the California Highway Patrol. If the amount of the deduction for any city, county, or city and county exceeds the amount of the allocation for such city, county, or city and county, the balance of the deduction in excess of the amount of the apportionment shall be carried over and applied to the next succeeding allocation or allocations until exhausted."]
  -- CA:11005.1@RTC11005.1.19631852
  | .motorRevenue11005_1 =>
    ["(a) Any city or city and county may expend any money received by it pursuant to Section 11005 for:",
    "(1) Planning, acquiring, constructing, operating, or maintaining a rapid transit system itself or jointly with one or more other cities, counties, cities and counties, or public rapid transit districts, agencies, or authorities; or",
    "(2) Making contributions to any public rapid transit district, agency, or authority exercising jurisdiction within the city or city and county for use in planning, acquiring, constructing, operating, or maintaining a rapid transit system.",
    "(b) A county may expend such money in making contributions to any city or public rapid transit district, agency, or authority within the county for use in planning, acquiring, constructing, operating, or maintaining a rapid transit system."]
  -- CA:11005.3@RTC11005.3.201636623
  | .motorRevenue11005_3 =>
    ["(a) In the case of a city that incorporated on or after January 1, 1987, and before August 5, 2004, the Controller shall determine that the population of the city for its first 10 full fiscal years, and any portion of the first year in which the incorporation is effective if less than a full fiscal year, is the greater of either:",
    "(1) The number of registered voters in the city multiplied by three. The number of registered voters shall be calculated as of the effective date of the incorporation of the city.",
    "(2) The actual population, as defined in subdivision (d).",
    "(b) In the case of a city that incorporated on or after January 1, 1987, and before August 5, 2004, and for which the application for incorporation was filed with the executive officer of the local agency formation commission pursuant to subdivision (a) of Section 56828 of the Government Code on or after January 1, 1991, the Controller shall determine that the population of the city for its first seven full fiscal years, and any portion of the first year in which the incorporation is effective if less than a full fiscal year, is the greater of either:",
    "(1) The number of registered voters in the city multiplied by three. The number of registered voters shall be calculated as of the effective date of the incorporation of the city.",
    "(2) The actual population, as defined in subdivision (d).",
    "(c) In the case of a city that was incorporated from unincorporated territory after August 5, 2004, the Controller shall determine the population of the city as follows:",
    "(1) For its first 12 months, 150 percent of the city’s actual population.",
    "(2) For its 13th through 24th months, 140 percent of the city’s actual population.",
    "(3) For its 25th through 36th months, 130 percent of the city’s actual population.",
    "(4) For its 37th through 48th months, 120 percent of the city’s actual population.",
    "(5) For its 49th through 60th months, 110 percent of the city’s actual population.",
    "(6) After its 60th month, the city’s actual population.",
    "(d) For purposes of this section, “actual population” means the population determined by the last federal decennial or special census, or a subsequent census validated by the Demographic Research Unit of the Department of Finance or subsequent estimate prepared pursuant to Section 2107.2 of the Streets and Highways Code.",
    "(e) In the case of unincorporated territory being annexed to a city, during the 10-year, 7-year, or 5-year period following incorporation, as the case may be, subsequent to the last federal census, or a subsequent census validated by the Demographic Research Unit of the Department of Finance, the unit shall determine the population of the annexed territory by the use of any federal decennial or special census or any estimate prepared pursuant to Section 2107.2 of the Streets and Highways Code. The population of the annexed territory as determined by the Demographic Research Unit shall be added to the city’s population as previously determined by the Controller pursuant to paragraph (1) or (2) of subdivision (a), paragraph (1) or (2) of subdivision (b), or subdivision (c), as applicable.",
    "(f) After the 10-year, 7-year, or 5-year period following incorporation, as the case may be, the Controller shall determine the population of the city as the city’s actual population, as defined in subdivision (d).",
    "(g) The amendments made to this section by the act adding this subdivision shall not apply with respect to either of the following:",
    "(1) Any city that has adopted an ordinance or resolution, approved a ballot measure, or is subject to a consent decree or court order, that annually limits the number of housing units that may be constructed within the city.",
    "(2) Any city that has not prepared and adopted a housing element in compliance with Section 65585 of the Government Code.",
    "(h) This section shall become operative July 1, 1991."]
  -- CA:11005.4@RTC11005.4.19936817
  | .motorRevenue11005_4 =>
    ["Notwithstanding Section 11005, for the 1993–94 fiscal year only, after payment of refunds therefrom and after making the deductions authorized by Section 11003 and reserving the amount determined necessary by the Pooled Money Investment Board to meet the transfers ordered or proposed to be ordered pursuant to Section 16310 of the Government Code, the Controller shall, in addition to making any allocations required by Section 11005, allocate, in accordance with the procedures applicable to those moneys allocated pursuant to subdivisions (c) and (d) of Section 11005, the amount of one hundred thirty million dollars ($130,000,000) as follows:",
    "(a) Ninety million dollars ($90,000,000) to cities in proportion to the total property tax revenue allocation reduction for each city as a result of Sections 97.02 and 97.035, as determined by the Director of Finance.",
    "(b) Forty million dollars ($40,000,000) to counties and cities and counties in proportion to the total property tax revenue allocation reduction for each county or city and county as a result of Sections 97.02 and 97.035, as determined by the Director of Finance."]
  -- CA:11005.6@RTC11005.6.201929137
  | .motorRevenue11005_6 =>
    ["Any city, county, or city and county may apply to the Demographic Research Unit of the Department of Finance to estimate its population. The department may make the estimate if in the opinion of the department there is available adequate information upon which to base the estimate. Not less than 25 days nor more than 30 days after the completion of the estimate, the Department of Finance shall file a certified copy thereof with the Controller if the estimate is greater than the current certified population. Such a certification may be made once each fiscal year.",
    "All payments under Section 11005 for any allocation subsequent to the filing of the estimate shall be based upon the population so estimated until a subsequent certification is made by the Department of Finance or a subsequent federal decennial census is made.",
    "Population changes based on a federal or state special census or estimate validated by the Department of Finance shall be accepted by the Controller only if certified to them at the request of the Department of Finance. The request shall be made only if the census or estimate is greater than the current certified population and shall become effective on the first day of the month following receipt of the certification.",
    "The Department of Finance may assess a reasonable charge, not to exceed the actual cost thereof, for the preparation of population estimates pursuant to this section, which is a proper charge against the city, county, or city and county applying therefor. The amount received shall be deposited in the State Treasury as a reimbursement to be credited to the appropriation from which the expenditure is made.",
    "As of May 1, 1988, any population estimate prepared by the Department of Finance pursuant to Section 2227 may be used for all purposes of this section unless a written request not to certify is received by the department from the city, city and county, or county within 25 days of completion of the estimate."]
  -- CA:11203@RTC11203.19952201
  | .railAssessment11203 =>
    ["(a) “Private railroad car” includes any railroad rolling stock intended for the transportation of any persons, commodity, or material, operated on the railroads of this state, which car is owned by a person other than a railroad or the National Railroad Passenger Corporation. The car’s Association of American Railroad’s, or successor organization’s, reporting mark shall be rebuttably presumed to be the mark of the car owner.",
    "(b) “Private railroad car” does not include:",
    "(1) Freight train or passenger train cars owned by railroad companies which are used or subject to use under the ordinary per diem agreement common to all railroads.",
    "(2) Freight train or passenger cars handled under mileage or through line contract arrangements between railroad companies.",
    "(3) Cars owned by or leased to any railroad company operating in this state, or by any railroad company operated as a part of the same railroad system as the company operating in this state, and used by the railroad company in the operation, maintenance, construction, or reconstruction of its property and assessed and taxed in this state as a part of the property of a railroad company operating in this state.",
    "(4) Passenger train cars that are privately owned and for which the owner pays the railroad a fee, regardless of how calculated, for transporting the cars.",
    "(5) Any railroad rolling stock for which a railroad or the National Railroad Passenger Corporation is the lessee. For a leased car, the car’s Association of American Railroad’s, or successor organization’s reporting mark is rebuttably presumed to be the mark of the lessee."]
  -- CA:11271@RTC11271.19781209
  | .railAssessment11271 =>
    ["(a) Every person whose private railroad cars are operated upon the railroads in this state at any time during a calendar year shall file with the board on or before April 30 a report under oath setting forth specifically the information prescribed by the board to enable it to make the assessment required in this part.",
    "(b) In the case of a corporate owner of property, the property statement shall be signed either by an officer of the corporation or by an employee or agent who has been designated in writing by the board of directors to sign such report on behalf of the corporation."]
  -- CA:11273@RTC11273.2002664199
  | .railAssessment11273 =>
    ["If any person required to file a report fails to file it on or before April 30 or at the time as extended by the board, a penalty of 10 percent of the assessed value shall be added to the assessment.",
    "If the assessee establishes to the satisfaction of the board that the failure to file the property statement timely was due to a reasonable cause and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the board shall order the penalty abated, provided the assessee has filed with the board written application for abatement of the penalty within the time prescribed by law for filing a petition for reassessment."]
  -- CA:11292@RTC11292.19952206
  | .railAssessment11292 =>
    ["In making the assessment, the board shall value the cars by class based on the owner’s acquisition cost, less depreciation. The depreciation shall be computed for these enumerated Association of American Railroad’s, or successor organization’s, car type groups on a straight-line basis with the indicated depreciable life schedules with a maximum of 80 percent depreciation allowed.",
    "(a) Stack cars (alpha S): 22 years minus the age at acquisition.",
    "(b) Lightweight, low profile intermodal cars (alpha Q): 22 years minus the age at acquisition.",
    "(c) Flat cars (alpha F): 22 years minus the age at acquisition.",
    "(d) Conventional intermodal cars (alpha P): 22 years minus the age at acquisition.",
    "(e) Vehicular flat cars (alpha V): 22 years minus the age at acquisition.",
    "(f) All other cars (all other alphas): 25 years minus the age at acquisition.",
    "(g) Betterments: the remaining depreciable life of the car to which the betterment is applied.",
    "Acquisition cost is defined as the expenditures required to be capitalized by generally accepted accounting principles."]
  -- CA:11294@RTC11294.1977388
  | .railAssessment11294 =>
    ["In determining the averages required in Section 11293, the board shall exclude from the California factor car mileage, car days or such other data which occurs while cars are not qualified for revenue service and are in a repair facility in this state requiring and undergoing or awaiting remodeling, overhaul, renovation, conversion or repair which necessitates total labor in excess of 10 man-hours.",
    "Car days excluded pursuant to this section shall not exceed 90 days per car unless the claimant provides substantiation of the necessity for the additional days in such form as prescribed by the board."]
  -- CA:11316@RTC11316.200526413
  | .railAssessment11316 =>
    ["If the board makes an assessment pursuant to Section 11311, 11314, or 11315 due to the negligence of the taxpayer, a penalty of 10 percent of the value of the estimated or escape assessment shall be added to the assessment. If the estimated or escape assessment is due to a fraudulent or willful attempt to evade the tax, a penalty of 25 percent of the value of the estimated or escape assessment shall be added to the assessment. A willful failure to file a report as required by Article 2 (commencing with Section 11271) of this chapter shall be deemed to be a willful attempt to evade the tax.",
    "If the assessee establishes to the satisfaction of the board that the failure to file an accurate property statement was due to reasonable cause and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the board shall order the penalty abated, provided the assessee has filed with the board written application for abatement of the penalty within the time prescribed by law for filing a petition for reassessment."]
  -- CA:11317@RTC11317.2006538619
  | .railAssessment11317 =>
    ["(a) An escape assessment shall be entered on the current private railroad car tax record, and if this is not the record for the year in which the property escaped assessment, the entry shall be followed with “escape assessment for year 20__.” The property shall be assessed at the same value and taxed at the same rate as it would have been assessed and taxed had it not escaped.",
    "(b) If the assessments are made as a result of an audit that discloses that property assessed to the party audited has been incorrectly assessed for a past tax year for which taxes have been paid and a claim for refund is not barred by Section 11553, the tax refunds, including applicable interest under Section 11555, resulting from the incorrect assessments shall be an offset against proposed tax liabilities, including accumulated penalties and interest, resulting from escaped assessments for any tax year covered by the audit. If the refunds exceed any proposed tax liabilities, including penalties and interest, the excess shall be processed in accordance with Section 11551.",
    "(c) Beginning with the 1981–82 fiscal year, assessments for the current year and escape assessments for prior years shall be entered using a 100-percent assessment ratio and the tax rates for years prior to the 1981–82 fiscal year shall be divided by four."]
  -- CA:11338@RTC11338.20014079
  | .railAssessment11338 =>
    ["(a) The owner or assessee may file a petition for reassessment on or before September 20. If the petition is not filed on or before September 20, or, if the period is extended by the board, by October 5, the assessment of the board shall be final.",
    "(b) The board may extend the period for filing a petition until October 5 provided a written request for the extension is filed with the board on or before September 20.",
    "(c) The board shall hear the applicant on such petition on or before January 31."]
  -- CA:11339@RTC11339.200140710
  | .railAssessment11339 =>
    ["(a) Any assessment made outside of the regular assessment period may be the subject of a petition for reassessment. A petition for reassessment may be filed on or before the 50th day following the date of the notice of assessment.",
    "(b) The board may extend the deadline for filing a petition for a period not to exceed 15 days, provided a written request for the extension is filed with the board on or before the expiration of the period for which the extension may be granted.",
    "(c) If a petition for reassessment is not timely filed, the assessment of the board shall be final. The board may consider a petition which is not timely filed to be a claim for refund.",
    "(d) The board shall hear the applicant on the petition within 90 days of the date on which the petition was filed."]
  -- CA:11340@RTC11340.1981113212
  | .railAssessment11340 =>
    ["Every petition for reassessment filed under Section 11338 or Section 11339 shall be in writing and shall state the specific grounds upon which the petition is founded. The petition shall include a statement of the petitioner’s opinion of value of the private railroad cars assessed.",
    "Any petition that does not meet the requirements of this section shall be deemed invalid and shall not be acted upon by the board. A petition timely filed but deemed invalid may be amended or supplemented and refiled within such time as the board may prescribe; provided, however, that no amendment of a petition filed under Section 11338 may be filed later than December 31."]
  -- CA:11341@RTC11341.1981113213
  | .railAssessment11341 =>
    ["(a) The board shall render its decision on the petition for reassessment within 45 days of the date of the hearing on the petition, and shall mail notice of its decision to the applicant.",
    "(b) If the board determines that the amount of the assessment should be increased, the notice shall advise the applicant of the amount of additional tax that is due, and the date by which payment must be made. If the additional tax is not paid within 15 days following the date on which notice is mailed, it is delinquent, and a penalty of 10 percent of the amount of the additional tax shall be added thereto, plus interest on the amount of the additional tax at the rate of3/4 of 1 percent per month, or fraction thereof, from the date on which the additional tax became due until the date of payment.",
    "(c) If the board determines that the amount of the assessment should be reduced, the notice shall advise the applicant of the amount of the tax that will be refunded or credited. The board shall proceed to refund or credit the overpayment in the manner prescribed in Section 11551, and interest shall be added to the credit or refund in the amount provided in Section 11555."]
  -- CA:11403@RTC11403.19781209
  | .railAssessment11403 =>
    ["The board shall compute the average rate of general property taxation in the state by:",
    "(a) Adding the county, city, school district, and other general taxes, but not the special taxes on intangibles, aircraft, baled cotton or any other property which is subject to a uniform statewide tax rate, nor special assessments, and",
    "(b) Dividing the amount obtained by the total assessed valuation in the state as shown by the county tax rolls for the same year.",
    "“Total assessed valuation,” as used in this section, does not include the assessments of property which is subject to a uniform statewide tax rate.",
    "“Special assessments,” as used in this section, mean any amount levied solely against real estate or real estate and improvements."]
  -- CA:11407@RTC11407.198194712
  | .railAssessment11407 =>
    ["If the board finds that a person’s failure to make a timely report or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 11319, 11405, and 11430.",
    "Any person seeking to be relieved of the interest shall file with the board a statement under penalty of perjury setting forth the facts upon which he bases his claim for relief."]
  -- CA:11533@RTC11533.198749821
  | .railAssessment11533 =>
    ["(a) Upon termination, dissolution, or abandonment of a corporate business, any officer or other person who has control or supervision of or is charged with the responsibility for the filing of returns or the payment of tax, or who is under a duty to act for the corporation in complying with any requirement of this part, shall be personally liable for any unpaid taxes and interest and penalties on those taxes, if that officer or other person willfully fails to pay or to cause to be paid any taxes due from the corporation pursuant to this part.",
    "(b) The officer or other person shall be liable only for taxes which became due during the period he or she had the control, supervision, responsibility, or duty to act for the corporation described in subdivision (a), plus interest and penalties on those taxes.",
    "(c) For purposes of this section, “willfully fails to pay or cause to be paid” means that the failure was the result of an intentional, conscious, and voluntary course of action.",
    "(d) The sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 2 (commencing with Section 11251) and Chapter 3 (commencing with Section 11401)."]
  -- CA:11597@RTC11597.2000105221.3
  | .railAssessment11597 =>
    ["(a) Any penalty provided for in Section 11341, 11354, 11405, or 11430 may be canceled by the board upon a finding that (1) the failure to make a timely payment is due to reasonable cause and circumstances beyond the taxpayer’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, provided the principal payment is made within 30 days after the delinquency date, or (2) there was an inadvertent error in the amount of payment made by the taxpayer, provided the principal payment for the proper amount of tax due is made within 10 days after the notice of shortage is mailed by the board.",
    "(b) Except as provided in subdivision (c), any taxpayer seeking cancellation of the penalty shall file with the board a petition for cancellation or refund within 20 days of payment of the principal amount of the tax or within 20 days after the board mails notice of the entry of the penalty, whichever date is later. The petition shall be accompanied by a statement under penalty of perjury setting forth the facts upon which the claim for relief is based.",
    "(c) The board shall establish criteria that provides for efficient resolution of requests for relief pursuant to this section."]
  -- CA:11655@RTC11655.1982146520
  | .railAssessment11655 =>
    ["(a) Except as provided herein, all information and records relating to the business affairs of persons required to report to the board pursuant to this part shall be held secret by the board.",
    "(b) The board shall disclose information and records to law enforcement agencies, grand juries, and other duly authorized legislative or administrative officials of the state pursuant to their authorization to examine such information and records.",
    "(c) The board also may disclose information, records, and appraisal data relating to state assessment of private railroad companies whose cars operate in interstate commerce to tax officials of other states having duties corresponding to those described by this part. The disclosure shall be limited to instances in which there is a reciprocal exchange of information by the states in which the cars operate, and shall be made only pursuant to a written agreement between the agencies involved. The agreement shall provide that any request for information be in writing, shall specify the information to be exchanged, and shall require that any information furnished be used solely for tax administration purposes and otherwise shall be held secret. The request for information and any written material furnished pursuant to the request shall be open to inspection by the person to whom the information relates at the office of the board in Sacramento."]
  -- CA:11103@RTC11103.19671221
  | .countyAssessment11103 =>
    ["Notwithstanding the provisions of Section 10758 of this code, the board of supervisors of a county may, by ordinance, adopt a vehicle license fee pursuant to this part. After a local vehicle license fee has been levied pursuant to this part, it may not be collected more than twice unless the board of supervisors shall have submitted to the voters at a general or special election and at least a majority of those voting have voted affirmatively on the following question:",
    "“Shall the local vehicle license fee be continued as the means to finance the county expressway program?”"]
  -- CA:11106@RTC11106.19671221
  | .countyAssessment11106 =>
    ["The vehicle license fee ordinance adopted under this part shall be imposed for the privilege of operating upon the public highways in the county any vehicle of a type which is subject to registration under the Vehicle Code unless specifically exempt under the terms of the ordinance, and shall include provisions in substance as follows:",
    "(a) A provision fixing the annual amount of the license fee which shall be an amount not exceeding ten dollars ($10) for every vehicle of a type subject to registration under the Vehicle Code. The ordinance may provide a different fee for any class of vehicles provided no fee shall exceed ten dollars ($10) per vehicle.",
    "(b) Provisions identical to those contained in Part 5 (commencing with Section 10701) of Division 2 of this code, insofar as they relate to vehicle license fees and are applicable, except that the name of the county as the taxing agency shall be substituted for that of the state, and that the term “vehicle of a type subject to registration under the Vehicle Code” does not include (1) any vehicle in the inventory of vehicles held for sale by a manufacturer, distributor or dealer in the course of his business until such time as the vehicle is sold, (2) any trailer coach, or (3) any class of vehicles specifically made exempt from the vehicle license fees authorized by this part by the terms of the ordinance imposing such fees.",
    "(c) A provision that all amendments, subsequent to the effective date of the county vehicle license fee ordinance, to Part 5 (commencing with Section 10701) of Division 2 of this code relating to vehicle license fees and not inconsistent with this part, shall automatically become a part of the county vehicle license fee ordinance.",
    "(d) A provision that the county contract with the Department of Motor Vehicles to perform all functions incident to the administration or operation of the vehicle license fee ordinance of the county.",
    "(e) A provision that the vehicle license fee ordinance shall become operative on the first day of January of the year next succeeding the year in which the ordinance is adopted, subject to the provisions of Section 11104.",
    "(f) A provision that the total revenue derived from any vehicle license fee ordinance, less any costs charged by the Department of Motor Vehicles for its services, shall be distributed to the county for the construction (as defined in Section 29 of the Streets and Highways Code) of a county expressway system or the select system of a county."]
  -- CA:11151@RTC11151.19939661
  | .countyAssessment11151 =>
    ["(a) For purposes of this part, “department” means the Department of Motor Vehicles.",
    "(b) For purposes of this part, “county” means the City and County of San Francisco."]
  -- CA:11152@RTC11152.19939661
  | .countyAssessment11152 =>
    ["The county may impose a local vehicle license fee surcharge if both of the following occur:",
    "(a) The board of supervisors finds both of the following:",
    "(1) That there is traffic congestion within the county that can be alleviated by the operation of public transit and that the cost of funding public transit exceeds the revenues to be collected from a vehicle license fee surcharge.",
    "(2) That the imposition of the vehicle license fee surcharge will reduce the need for any public transit fare increases during the period that the vehicle license fee surcharge is in effect.",
    "(b) The ordinance or resolution proposing the surcharge is adopted by two-thirds of the voters of the county voting on the issue."]
  -- CA:11154@RTC11154.19939661
  | .countyAssessment11154 =>
    ["The local vehicle license fee surcharge shall be imposed for the privilege of operating upon the public highways in the county any vehicle of a type that is subject to registration under the Vehicle Code, except those vehicles expressly exempted from payment of vehicle registration fees and commercial vehicles weighing more than 4,000 pounds, unladen, and shall include provisions in substance as follows:",
    "(a) A provision that the annual amount of the local vehicle license fee surcharge shall be a sum equal to not more than 15 percent of the vehicle license fee imposed pursuant to Part 5 (commencing with Section 10701).",
    "(b) A provision that the county contract prior to the effective date of the local vehicle license fee surcharge ordinance or resolution with the department to perform all functions incident to the administration or operation of the local vehicle license fee surcharge ordinance or resolution of the county.",
    "(c) A provision that the revenue derived from any vehicle license fee surcharge ordinance or resolution imposed pursuant to this part shall be distributed to the county for use exclusively for the provision of public transit, including capital outlay, security, and maintenance costs, and including, but not limited to, removal of graffiti from public transit vehicles and facilities, and to pay the costs of compliance with subdivision (b) of Section 11152."]
  -- CA:11161@RTC11161.20128382
  | .countyAssessment11161 =>
    ["For purposes of this part:",
    "(a) “Board of supervisors” means the board of supervisors of the city and county.",
    "(b) “City and county” means the City and County of San Francisco.",
    "(c) “Department” means the Department of Motor Vehicles.",
    "(d) “Market value” has the same meaning and shall be determined in the same manner as required under Part 5 (commencing with Section 10701) of Division 2.",
    "(e) “Person” includes an individual, a firm, a corporation, a limited liability company, a partnership, or any other legal entity.",
    "(f) “Resident of the city and county” means a person whose address, as reflected in department registration records, is in the city and county, but does not include a person that establishes to the satisfaction of the department that the person’s place of residence is elsewhere.",
    "(g) “Voter-approved local assessment” means a supplemental charge added to the fee imposed pursuant to Part 5 (commencing with Section 10701)."]
  -- CA:11162@RTC11162.20128382
  | .countyAssessment11162 =>
    ["Notwithstanding Section 10758, the board of supervisors may, by ordinance, impose a voter-approved local assessment for general revenue purposes pursuant to this part, if all of the following conditions are met:",
    "(a) The ordinance proposing the assessment complies with both of the following:",
    "(1) Section 11163.",
    "(2) Article 3.7 (commencing with Section 53720) of Chapter 4 of Part 1 of Division 2 of Title 5 of the Government Code.",
    "(b) The ordinance proposing the assessment is approved by two-thirds of all members of the board of supervisors.",
    "(c) The ordinance proposing the assessment is submitted to the electorate of the city and county and is approved by a majority vote of the voters voting on the ordinance.",
    "(d) The board of supervisors transmits to the department and the Franchise Tax Board a certified copy of the ordinance imposing that assessment immediately after the results of the election described in subdivision (c) are certified.",
    "(e) The ordinance proposing the assessment does not create different classes of vehicles (whether by type, size, passenger capacity, value or cost, fuel consumption, or any other characteristic) for differential taxation (whether by rate, method, assessment ratio, or any other means), except that the exemptions from the vehicle license fee set forth in Part 5 (commencing with Section 10701) shall be applicable."]
  -- CA:11163@RTC11163.20128382
  | .countyAssessment11163 =>
    ["An ordinance imposing a voter-approved local assessment pursuant to this part shall contain provisions in substance as follows:",
    "(a) A provision that the assessment is imposed for the privilege of a resident of the city and county to operate upon the public highways in the city and county a vehicle or trailer coach, the registrant of which is subject to tax under Part 5 (commencing with Section 10701).",
    "(b) (1) A provision establishing the annual amount of the assessment at a rate that equals the difference between the following two rates:",
    "(A) Two percent of the market value of the vehicle or trailer coach.",
    "(B) The rate, including any offset to that rate, set forth in Part 5 (commencing with Section 10701), for a vehicle or trailer coach.",
    "(2) A provision that the rate established under the provision described in paragraph (1) is subject to both of the following:",
    "(A) That the rate may not exceed 2 percent of the market value of the vehicle or trailer coach.",
    "(B) That any adjustment that is required to be made to the rate because of a change in the rate, or any offset to that rate, set forth in Part 5 (commencing with Section 10701), shall not take effect until the first day of the first fiscal year that follows the fiscal year in which the change to the rate or offset set forth in that part became operative.",
    "(c) A provision that the assessment will begin to be imposed as follows:",
    "(1) If the election in which the ordinance receives voter approval occurs between January 1 and June 30, on the first January 1 that follows that election.",
    "(2) If the election in which the ordinance receives voter approval occurs between July 1 and December 31, on the first July 1 that follows that election.",
    "(d) Provisions identical to those contained in Part 5 (commencing with Section 10701), insofar as they relate to vehicle license fees and are applicable, and insofar as they are consistent with this part, except that the name of the city and county as the taxing agency shall be substituted for that of the state.",
    "(e) A provision that all amendments, subsequent to the effective date of the voter-approved local assessment ordinance, to Part 5 (commencing with Section 10701) relating to vehicle license fees and not inconsistent with this part, shall automatically be incorporated into the voter-approved local assessment ordinance.",
    "(f) A provision that requires the city and county to contract with the department, which contract shall contain provisions in substance as follows:",
    "(1) A requirement that the department perform all functions incident to the administration and collection of the voter-approved local assessment.",
    "(2) A provision specifying the manner in which refunds pursuant to Part 5 (commencing with Section 10701), as incorporated in the voter-approved local assessment ordinance pursuant to subdivisions (c) and (d), will be made and administered.",
    "(3) A provision that requires the city and county to pay the department for the initial setup and programming costs identified by the department.",
    "(4) A provision specifying the manner in which reimbursements to the state shall be made in compliance with subdivision (b) of Section 11167 after the inoperation or repeal of a voter-approved local assessment."]
  -- CA:11164@RTC11164.20128382
  | .countyAssessment11164 =>
    ["The department shall do all of the following:",
    "(a) Collect the voter-approved local assessment, pursuant to a contract with the city and county, and deposit it into the San Francisco Vehicle Assessment Fund, which is hereby created in the State Treasury.",
    "(b) Calculate its costs in administering the voter-approved local assessment pursuant to this part.",
    "(c) From the assessments collected under subdivision (a), calculate the amount reported under subdivision (a) of Section 11166 as appropriately adjusted, if applicable, by the most recent amount reported under subdivision (b) of Section 11166.",
    "(d) Transmit revenues derived from the assessments collected under subdivision (a), minus the amount currently outstanding that has been calculated under subdivisions (b) and (c), to the city and county as promptly as feasible. The moneys necessary to accomplish the transfer shall be continuously appropriated for that purpose.",
    "(e) The department and the Franchise Tax Board shall develop a reporting process that enables the department to report to the Franchise Tax Board in a timely manner the data necessary for the Franchise Tax Board to prepare the estimate of revenue loss specified in Section 11166."]
  -- CA:11165@RTC11165.20128382
  | .countyAssessment11165 =>
    ["(a) This part shall not be construed to supplant any moneys that the state apportions to the city and county, including, but not limited to, moneys apportioned to the city and county under the Vehicle License Fee Law set forth in Part 5 (commencing with Section 10701), or any successor to that law.",
    "(b) Notwithstanding any other law, if the city and county that imposes a voter-approved local assessment has a reduction in revenue derived from that assessment because of an increase in the rate, including any offset to that rate, set forth in Part 5 (commencing with Section 10701) for a vehicle or a trailer coach, reimbursement by the state shall not be made to the city and county for that loss in revenue."]
  -- CA:11166@RTC11166.20128382
  | .countyAssessment11166 =>
    ["(a) On or before January 1 of the year that follows a year, or portion thereof, in which an assessment is imposed pursuant to this part, and annually thereafter, the Franchise Tax Board shall report to the department an estimate of the total amount of the revenue loss to the state that is expected to occur in the next calendar year, for a report given before January 1, or the current calendar year, for a report given on January 1, from deductions taken under the Personal Income Tax Law (Part 10 (commencing with Section 17001)) and the Corporation Tax Law (Part 11 (commencing with Section 23001)) for taxes paid or incurred as a result of an enacted tax being imposed pursuant to this part.",
    "(b) On or before January 1 of the second year that follows a year, or portion thereof, in which an assessment is imposed pursuant to this part, and annually thereafter, the Franchise Tax Board shall report to the department a revision of the applicable previous estimate made pursuant to subdivision (a), based on actual filings and returns."]
  -- CA:11167@RTC11167.20128382
  | .countyAssessment11167 =>
    ["For any revisions to previous estimates made by the Franchise Tax Board on or after January 1 following the inoperation or repeal of a voter-approved local assessment pursuant to Section 11166, the following shall apply:",
    "(a) (1) In the event that the Franchise Tax Board’s reported estimate, pursuant to subdivision (a) of Section 11166, exceeds the revision of that estimate, pursuant to subdivision (b) of Section 11166, the city and county shall be reimbursed by the Controller from the San Francisco Vehicle Assessment Fund.",
    "(2) The money in the San Francisco Vehicle Assessment Fund is hereby continuously appropriated, without regard to fiscal years, for the purposes enumerated in this subdivision.",
    "(b) In the event that the Franchise Tax Board’s reported estimate, pursuant to subdivision (a) of Section 11166, is less than the revision of that estimate, pursuant to subdivision (b) of Section 11166, the state shall be reimbursed by the city and county. The reimbursement pursuant to this subdivision shall be performed as provided in paragraph (4) of subdivision (f) of Section 11163.",
    "(c) Notwithstanding Section 11166, any revision of an applicable previous estimate shall not be reported to the department and shall be reported to the Controller."]
  -- CA:11152.5@RTC11152.5.19939661
  | .countyAssessment11152_5 =>
    ["If public transit fares are increased at any time while the vehicle license fee surcharge authorized by this part is in effect, the surcharge may not continue to be imposed.",
    "This part shall become inoperative on the date those fares are increased and shall be repealed on January 1 next following that date. The board of supervisors shall notify the department of any increase in public transit fares occurring while the surcharge is in effect."]
  -- CA:11163.2@RTC11163.2.20128382
  | .countyAssessment11163_2 =>
    ["Any ordinance approved pursuant to Section 11163 shall be valid and enforceable even if approved, as required by Section 11162, by the board of supervisors and by the voters prior to the effective date of the act adding this section, but only if both of the following apply:",
    "(a) Any assessment imposed pursuant to the approval of the ordinance is not levied until at least 90 days after the effective date of the act adding this section.",
    "(b) The board of supervisors ratifies its adoption of the ordinance after the effective date of the act adding this section and prior to the first levy of the assessment imposed pursuant to the approval of the ordinance."]
  -- CA:11911@RTC11911.19671332
  | .reportedRealty11911 =>
    ["(a) The board of supervisors of any county or city and county, by an ordinance adopted pursuant to this part, may impose, on each deed, instrument, or writing by which any lands, tenements, or other realty sold within the county shall be granted, assigned, transferred, or otherwise conveyed to, or vested in, the purchaser or purchasers, or any other person or persons, by his or their direction, when the consideration or value of the interest or property conveyed (exclusive of the value of any lien or encumbrance remaining thereon at the time of sale) exceeds one hundred dollars ($100) a tax at the rate of fifty-five cents ($0.55) for each five hundred dollars ($500) or fractional part thereof.",
    "(b) The legislative body of any city which is within a county which has imposed a tax pursuant to subdivision (a) may, by an ordinance adopted pursuant to this part, impose, on each deed, instrument, or writing by which any lands, tenements, or other realty sold within the city shall be granted, assigned, transferred, or otherwise conveyed to, or vested in, the purchaser or purchasers, or any other person or persons, by his or their direction, when the consideration or value of the interest or property conveyed (exclusive of the value of any lien or encumbrance remaining thereon at the time of sale) exceeds one hundred dollars ($100), a tax at the rate of one-half the amount specified in subdivision (a) for each five hundred dollars ($500) or fractional part thereof.",
    "(c) A credit shall be allowed against the tax imposed by a county ordinance pursuant to subdivision (a) for the amount of any tax due to any city by reason of an ordinance adopted pursuant to subdivision (b). No credit shall be allowed against any county tax for a city tax which is not in conformity with this part."]
  -- CA:11923@RTC11923.200950059
  | .reportedRealty11923 =>
    ["(a) Any tax imposed pursuant to this part shall not apply to the making, delivering, or filing of conveyances to make effective any plan of reorganization or adjustment that is any of the following:",
    "(1) Confirmed under the Federal Bankruptcy Code, as amended.",
    "(2) Approved in an equity receivership proceeding in a court involving a railroad corporation, as defined in Section 101 of Title 11 of the United States Code, as amended.",
    "(3) Approved in an equity receivership proceeding in a court involving a corporation, as defined in Section 101 of Title 11 of the United States Code, as amended.",
    "(4) Whereby a mere change in identity, form, or place of organization is effected.",
    "(b) Subdivision (a) shall only apply if the making, delivery, or filing of instruments of transfer or conveyances occurs within five years from the date of the confirmation, approval, or change."]
  -- CA:11924@RTC11924.19671332
  | .reportedRealty11924 =>
    ["Any tax imposed pursuant to this part shall not apply to the making or delivery of conveyances to make effective any order of the Securities and Exchange Commission, as defined in subdivision (a) of Section 1083 of the Internal Revenue Code of 1954; but only if—",
    "(a) The order of the Securities and Exchange Commission in obedience to which such conveyance is made recites that such conveyance is necessary or appropriate to effectuate the provisions of Section 79k of Title 15 of the United States Code, relating to the Public Utility Holding Company Act of 1935;",
    "(b) Such order specifies the property which is ordered to be conveyed;",
    "(c) Such conveyance is made in obedience to such order."]
  -- CA:11925@RTC11925.1999751
  | .reportedRealty11925 =>
    ["(a) In the case of any realty held by a partnership or other entity treated as a partnership for federal income tax purposes, no levy shall be imposed pursuant to this part by reason of any transfer of an interest in the partnership or other entity or otherwise, if both of the following occur:",
    "(1) The partnership or other entity treated as a partnership is considered a continuing partnership within the meaning of Section 708 of the Internal Revenue Code of 1986.",
    "(2) The continuing partnership or other entity treated as a partnership continues to hold the realty concerned.",
    "(b) If there is a termination of any partnership or other entity treated as a partnership for federal income tax purposes, within the meaning of Section 708 of the Internal Revenue Code of 1986, for purposes of this part, the partnership or other entity shall be treated as having executed an instrument whereby there was conveyed, for fair market value (exclusive of the value of any lien or encumbrance remaining thereon), all realty held by the partnership or other entity at the time of the termination.",
    "(c) Not more than one tax shall be imposed pursuant to this part by a county, city and county or city by reason of a termination described in subdivision (b), and any transfer pursuant thereto, with respect to the realty held by a partnership or other entity treated as a partnership at the time of the termination.",
    "(d) No levy shall be imposed pursuant to this part by reason of any transfer between an individual or individuals and a legal entity or between legal entities that results solely in a change in the method of holding title to the realty and in which proportional ownership interests in the realty, whether represented by stock, membership interest, partnership interest, cotenancy interest, or otherwise, directly or indirectly, remain the same immediately after the transfer."]
  -- CA:11927@RTC11927.1992163133
  | .reportedRealty11927 =>
    ["(a) Any tax imposed pursuant to this part shall not apply with respect to any deed, instrument, or other writing which purports to transfer, divide, or allocate community, quasi-community, or quasi-marital property assets between spouses for the purpose of effecting a division of community, quasi-community, or quasi-marital property which is required by a judgment decreeing a dissolution of the marriage or legal separation, by a judgment of nullity, or by any other judgment or order rendered pursuant to the Family Code, or by a written agreement between the spouses, executed in contemplation of any such judgment or order, whether or not the written agreement is incorporated as part of any of those judgments or orders.",
    "(b) In order to qualify for the exemption provided in subdivision (a), the deed, instrument, or other writing shall include a written recital, signed by either spouse, stating that the deed, instrument, or other writing is entitled to the exemption."]
  -- CA:11931@RTC11931.196817
  | .reportedRealty11931 =>
    ["If the legislative body of any city imposes a tax pursuant to subdivision (b) of Section 11911 equal to one-half the amount specified in subdivision (a) of Section 11911, the county in which such city is located shall grant a credit against the county tax in the amount of the city tax if the city’s tax conforms to this part. The county shall collect all taxes imposed pursuant to this part and the county auditor shall allocate the proceeds as follows:",
    "(1) All money which relates to transfers of real property located in unincorporated areas of the county or in a city and county shall be allocated to the county or city and county, as the case may be.",
    "(2) All money which relates to transfers of real property located in a city which imposes a tax on transfers of real property pursuant to this part shall be allocated one-half to such city and one-half to the county.",
    "(3) All money which relates to transfers of real property located in a city which imposes a tax on transfers of real property not in conformity with this part shall not be credited against the county tax and the entire amount collected by the county shall be allocated entirely to the county.",
    "(4) All money which relates to transfers of real property in a city which does not impose a tax on transfers of real property shall be allocated entirely to the county."]
  -- CA:11935@RTC11935.20096226
  | .reportedRealty11935 =>
    ["(a) Any ordinance adopted pursuant to this part may include an administrative appeal process for resolution of disputes related to the documentary transfer tax.",
    "(b) Whether the amount of documentary transfer tax is determined by an administrative appeal process or established by a court of law, the value of the property established for purposes of determining the amount of documentary transfer tax due shall not be binding on the determination of the value of that property for property tax purposes by the county assessor, by an assessment appeals board, or by a court of law reviewing property tax values established by an assessment appeals board."]
  -- CA:11930.5@RTC11930.5.20265842
  | .reportedRealty11930_5 =>
    ["(a) Any tax imposed pursuant to this part shall not apply with respect to any deed, instrument, or other writing to make effective a tribal land return transaction.",
    "(b) For purposes of this section, “tribal land return transaction” means a land return acquisition that transfers ownership of land to a federally recognized tribe, a nonprofit corporation chartered by a federally recognized tribe pursuant to tribal law or Section 17 of the federal Indian Reorganization Act, or a wholly owned tribal entity in fee simple and that includes restrictive covenants that prohibit that tribe from engaging in commercial activities on the land and restricts the uses to cultural, educational, recreational, or conservation purposes. For purposes of this subdivision, “wholly owned tribal entity” means an entity wholly owned by one or more Indian tribal governments, as that term is defined in Section 7701(a)(40) of Title 26 of the United States Code, that is organized or incorporated under the laws of the tribe or tribes that own the entity, or organized or incorporated under the laws of one or more of the tribes that own the entity and authorized by all of the other owning tribes.",
    "(c) This section shall remain in effect only until January 1, 2031, and as of that date is repealed."]
  -- CA:32010@RTC32010.1982454172
  | .beerWine32010 =>
    ["The taxes imposed by this part are in lieu of all county, municipal, or district taxes on the sale of beer, wine, or distilled spirits.",
    "This section does not prohibit the application of Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200) or Part 1.6 (commencing with Section 7251) to the sale, storage, use or other consumption of beer, wine, or distilled spirits."]
  -- CA:32151@RTC32151.19591125
  | .beerWine32151 =>
    ["Except as otherwise provided in this part, an excise tax is imposed upon all beer and wine sold in this State or pursuant to Section 23384 of the Business and Professions Code by a manufacturer, wine grower, or importer, or sellers of beer or wine selling beer or wine with respect to which no tax has been paid within areas over which the United States Government exercises jurisdiction, at the following rates:",
    "(a) On all beer, sixty-two cents ($0.62) for every barrel containing 31 gallons and at a proportionate rate for any other quantity until July 1, 1959, and on and after July 1, 1959, one dollar and twenty-four cents ($1.24) for every barrel containing 31 gallons and at a proportionate rate for any other quantity.",
    "(b) On all still wines containing not more than 14 percent of absolute alcohol by volume, one cent ($0.01) per wine gallon and at a proportionate rate for any other quantity.",
    "(c) On all still wines containing more than 14 percent of absolute alcohol by volume, two cents ($0.02) per wine gallon and at a proportionate rate for any other quantity.",
    "(d) On champagne, sparkling wine, excepting sparkling hard cider, whether naturally or artificially carbonated, thirty cents ($0.30) per wine gallon and at a proportionate rate for any other quantity.",
    "(e) On sparkling hard cider, two cents ($0.02) per wine gallon and at a proportionate rate for any other quantity.",
    "(f) Except with respect to beer in the internal revenue bonded premises of a beer manufacturer, for the privilege of possessing or selling beer on which a tax not greater than at the rate of sixty-two cents ($0.62) per barrel has been paid under this part, a floor stock tax of sixty-two cents ($0.62) per barrel, and at a proportionate rate for any other quantity, is hereby imposed on all beer possessed at 12.01 a.m. on July 1, 1959, by every person licensed under Division 9 of the Business and Professions Code. On or before July 31, 1959, each person subject to the tax imposed by this subdivision shall prepare and file with the board, on a form prescribed by the board, a return showing the amount of beer possessed by him at 12.01 a.m. on July 1, 1959, that is subject to the tax imposed by this subdivision, and such other information as the board deems necessary for the proper administration of this part. The taxpayer shall deliver the return, together with a remittance of the amount of tax due, to the office of the board on or before July 31, 1959.",
    "All the provisions of this part relating to excise taxes are applicable also to the tax imposed by this subdivision, to the extent that they are not inconsistent with this subdivision."]
  -- CA:32171@RTC32171.1957322
  | .beerWine32171 =>
    ["It shall be presumed, for the purposes of this part, that all beer removed from the internal revenue bonded premises of a beer manufacturer has been sold in this State by the manufacturer, unless one of the following is proved to the satisfaction of the board, in reports on forms prescribed by the board:",
    "(a) That the beer has been sold and delivered in internal revenue bond to another beer manufacturer in this State.",
    "(b) That the beer has been exported without this State or sold for export by the beer manufacturer making the report and actually exported from this State.",
    "(c) That the beer is beer otherwise exempted from taxation under this part."]
  -- CA:32176@RTC32176.199555545
  | .beerWine32176 =>
    ["(a) If taxes have been paid on beer or wine subsequently exported from the state or sold for export and actually thereafter exported from this state, or on beer or wine subsequently destroyed under the supervision of a board representative, a taxpayer may claim and shall be allowed credit with respect to the taxes in any report filed or assessment made under this part.",
    "(b) A beer manufacturer located in this state may claim and shall be allowed a credit for excise taxes paid on tax paid beer returned by a licensed wholesaler and subsequently destroyed by the beer manufacturer under the supervision of a board representative. The credit shall be allowed only if the beer manufacturer has credited the licensed wholesaler the amount of the tax. If the credit is allowed to the beer manufacturer, a credit shall not be allowed to the licensed wholesaler with respect to the destruction of the same product.",
    "(c) A winegrower may claim credit with respect to excise taxes on wine purchased state tax paid from another winegrower and subsequently exported or sold for export and actually exported.",
    "(d) A beer manufacturer or a beer and wine wholesaler may claim credit for excise taxes on beer purchased state tax paid and subsequently exported or sold for export and actually exported."]
  -- CA:32201@RTC32201.1978827
  | .beerWine32201 =>
    ["An excise tax is imposed upon all distilled spirits sold in this state or pursuant to Section 23384 of the Business and Professions Code by manufacturers, distilled spirits manufacturer’s agents, brandy manufacturers, rectifiers, or wholesalers, or sellers of distilled spirits selling distilled spirits with respect to which no tax has been paid within areas over which the federal government exercises jurisdiction, at the following rates:",
    "On all distilled spirits of proof strength or less, two dollars ($2) per wine gallon, and at a proportionate rate for any quantity, and on all nonliquid distilled spirits containing 50 percent or less alcohol by weight two cents ($0.02) per ounce avoirdupois, and at a proportionate rate for any quantity.",
    "All distilled spirits in excess of proof strength, and all nonliquid distilled spirits containing more than 50 percent alcohol by weight, shall be taxed at double the above rate."]
  -- CA:32211@RTC32211.19551842
  | .beerWine32211 =>
    ["It shall be presumed that all distilled spirits acquired by any taxpayer have been sold in this State by him unless one of the following is proved to the satisfaction of the board, in reports on forms prescribed by the board:",
    "(a) That the distilled spirits are still in the possession of the licensee.",
    "(b) That the distilled spirits have been sold or delivered to another licensed distilled spirits manufacturer, rectifier, importer, or wholesaler.",
    "(c) That the distilled spirits have been exported without this State or sold for export by the licensee making the report and actually exported from this State within 90 days from the date of the sale.",
    "(d) That prior to the termination of possession the distilled spirits have been lost through unintentional destruction.",
    "(e) That prior to the termination of possession there has been an unaccounted for loss, but the unaccounted for loss shall not exceed a tolerance to be fixed by the board.",
    "(f) That the distilled spirits are otherwise exempt from taxation under this part."]
  -- CA:32212@RTC32212.19551842
  | .beerWine32212 =>
    ["The tax is not imposed upon any distilled spirits specifically mentioned in subdivisions (a) to (f), inclusive, of Section 32211.",
    "The tax is not imposed upon the sale of brandy to a licensee of another state pursuant to the provisions of Section 23108 of the Business and Professions Code.",
    "Any claim for exemption from taxes under Section 32211 shall be made to the board in such manner as the board shall prescribe."]
  -- CA:32220@RTC32220.19918811
  | .beerWine32220 =>
    ["On and after July 15, 1991, an excise surtax is hereby imposed upon all beer and wine sold in this state by a manufacturer, winegrower, or importer, and upon all distilled spirits sold in this state by a manufacturer, distilled spirits manufacturer’s agent, brandy manufacturer, winegrower, importer, rectifier, wholesaler, common carrier with respect to distilled spirits sales made upon boats, trains, and airplanes, or persons licensed to sell distilled spirits upon boats, trains, and airplanes, and upon sellers of beer, wine, or distilled spirits with respect to which no tax has been paid within areas over which the United States government exercises jurisdiction, at the following rates:",
    "(a) On all beer, sixteen cents ($0.16) per gallon and at a proportionate rate for any other quantity.",
    "(b) On all still wines containing not more than 14 percent of absolute alcohol by volume, nineteen cents ($0.19) per wine gallon and at a proportionate rate for any other quantity.",
    "(c) On all still wines containing more than 14 percent of absolute alcohol by volume, eighteen cents ($0.18) per wine gallon and at a proportionate rate for any other quantity.",
    "(d) On sparkling hard cider, eighteen cents ($0. 18) per wine gallon and at a proportionate rate for any other quantity.",
    "(e) On all distilled spirits of proof strength or less, one dollar and thirty cents ($1.30) per wine gallon and at a proportionate rate for any other quantity.",
    "(f) On all distilled spirits in excess of proof strength, two dollars and sixty cents ($2.60) per wine gallon and at a proportionate rate for any other quantity."]
  -- CA:32407@RTC32407.1979633
  | .beerWine32407 =>
    ["(a) The State Board of Equalization shall refund without interest to the licensee the amount of the tax imposed under this part with respect to the alcoholic beverages and which has been paid by the licensee as part of his purchase price of the alcoholic beverages, when such beverages were lost, rendered unmarketable, or condemned by a duly authorized official by reason of:",
    "(1) Fire, flood, casualty, or other disaster, or",
    "(2) Breakage, destruction, or other damage (but not including theft) resulting from vandalism, malicious mischief, or insurrection if such disaster or damage occurred in this state and if such beverages were held and intended for sale at the time of such disaster or other damage. The payments provided for in this section shall be made to the person holding such beverages for sale at the time of such disaster or other damage.",
    "(b) The State Board of Equalization may approve claims for refunds without interest under this section upon proof satisfactory to it that the alcoholic beverages were destroyed or damaged so that they could not be sold and that the licensee has not otherwise been compensated for the loss in the amount of the tax included in the purchase price paid for the alcoholic beverages. A claim for refund under this section shall be in such form and accompanied by such proof as the State Board of Equalization may require.",
    "(c) No claim shall be allowed under this section unless such claim is filed within six months after the date on which such beverages were lost, rendered unmarketable, or condemned by a duly authorized official.",
    "(d) No claim of less than two hundred fifty dollars ($250) shall be allowed under this section with respect to any disaster or other damage."]
  -- CA:32452@RTC32452.202449954
  | .beerWine32452 =>
    ["(a) In addition to any other reports or schedules required under this part, the board may, by rule and otherwise, require additional, other, or supplemental reports or schedules from alcoholic beverage licensees, common and private carriers, and other persons and prescribe the form, including verification, of the information to be given on, and the times for filing of, such additional, other, or supplemental reports or schedules.",
    "(b) Any reports or schedules required to be filed under this section shall be filed using electronic media. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(c) The failure or refusal of any person to render the reports required under this section is a misdemeanor."]
  -- CA:32457.1@RTC32457.1.20227023
  | .beerWine32457_1 =>
    ["(a) Except as provided in subdivision (b), and notwithstanding Section 15619 of the Government Code, any information contained in the returns and accompanying schedules of a winegrower, filed on or after January 1, 2023, shall be made public upon request, including the names and addresses of all taxpayers filing a winegrower return.",
    "(b) It is unlawful for the board or any other person having an administrative duty under this part to disclose any of the following:",
    "(1) The names and addresses of any taxpayer that is a natural person.",
    "(2) Any information subject to a prohibition against disclosure pursuant to subdivision (c).",
    "(c) (1) A taxpayer may elect to prohibit the disclosure of any information contained in that taxpayer’s winegrower return and accompanying schedules. The board shall amend the winegrower return form to include a designated line or checkbox wherein the taxpayer may elect to prohibit disclosure of the information.",
    "(2) The board shall amend the winegrower return form to include information describing how the wine industry has historically used data in winegrower returns for market analysis and an explanation of the taxpayer’s right to elect to prohibit disclosure of information. This shall be conspicuously displayed within the electronic return form in a manner that allows it to be reviewed by the taxpayer prior to making the election."]
  -- CA:32457.2@RTC32457.2.20232141
  | .beerWine32457_2 =>
    ["(a) Except as provided in subdivision (b), and notwithstanding Section 15619 of the Government Code, any information contained in the returns and accompanying schedules of a beer manufacturer, filed on or after January 1, 2024, shall be made public upon request, including the names and addresses of all taxpayers filing a beer manufacturer return.",
    "(b) It is unlawful for the board or any other person having an administrative duty under this part to disclose any of the following:",
    "(1) The names and addresses of any taxpayer that is a natural person.",
    "(2) Any information subject to a prohibition against disclosure pursuant to subdivision (c).",
    "(c) (1) A taxpayer may elect to prohibit the disclosure of any information contained in that taxpayer’s beer manufacturer return and accompanying schedules. The board shall amend the beer manufacturer return form to include a designated line or checkbox wherein the taxpayer may elect to prohibit disclosure of the information.",
    "(2) The board shall amend the beer manufacturer return form to include information describing how the beer industry has historically used data in beer manufacturer returns for market analysis and an explanation of the taxpayer’s right to elect to prohibit disclosure of information. This shall be conspicuously displayed within the electronic return form in a manner that allows it to be reviewed by the taxpayer prior to making the election."]
  -- CA:32177.5@RTC32177.5.201811847
  | .beerWine32177_5 =>
    ["No tax shall be imposed upon the sale of distilled spirits by brandy manufacturers, distilled spirits manufacturers, rectifiers, importers, and distilled spirits wholesalers to the following listed instrumentalities of the armed forces of the United States organized under Army, Air Force, Navy, Marine Corps, or Coast Guard regulations and located upon territory within the geographical boundaries of the state:",
    "(a) Army, Air Force, Navy, Marine Corps, and Coast Guard exchanges.",
    "(b) Officers’, noncommissioned officers’, and enlisted persons’ clubs or messes.",
    "If any manufacturer, rectifier, importer or wholesaler has paid the tax on alcoholic beverages, except beer and wine, thereafter sold to an instrumentality of the Armed Forces so located, the taxpayer may claim and shall be allowed credit with respect to the tax so paid in any report filed or assessment paid under this part."]
  -- CA:31202@RTC31202.20175052
  | .businessExcise31202 =>
    ["For purposes of this part, all of the following definitions shall apply:",
    "(a) “Heavy equipment property” means rental property of a qualified heavy equipment renter.",
    "(b) “Qualified heavy equipment renter” means a renter that satisfies both of the following:",
    "(1) The principal business of the renter is the rental of heavy equipment property.",
    "(2) The renter is engaged in a line of business described in Code 532412 or 532310 of the North American Industry Classification System published by the United States Office of Management and Budget, 2012 edition."]
  -- CA:35001@RTC35001.19635
  | .businessExcise35001 =>
    ["For the purposes of this part, the following terms, phrases, words, and their derivations shall have the following meanings unless otherwise indicated by the context:",
    "(a) “Local agency” shall mean a county, a city (whether general law or chartered city) and a city and county. For the purpose of applying Section 35003, the term “local agency” when used in reference to a county includes only unincorporated areas of such county.",
    "(b) “Subscription televison” shall mean closed circuit television which is provided to and can be received only by subscribers. The provisions of this part shall not apply to community antenna television systems, hotel or apartment antenna systems, or educational television systems, whether closed or open circuit.",
    "(c) “Subscription television business” shall mean the business of operating and providing subscription television to subscribers by the use of wires, lines, coaxial cables, wave guides or other tangible conduits of communication for the transmission to subscribers of television and music, including connecting the establishments of subscribers, or causing such establishments to be connected, with such communication conduits; provided, however, that this part shall not apply to a telephone or telegraph corporation subject to regulation by the Public Utilities Commission of the State of California when such telephone or telegraph corporation furnishes channels for the transmission of subscription television programs by a subscription television corporation.",
    "(d) “Subscription television corporation” shall mean a person, firm, partnership or corporation owning, controlling, operating or managing a subscription television business.",
    "(e) “Subscriber” shall mean any person, firm, partnership, corporation or other public or private entity agreeing to receive subscription television.",
    "(f) “Total gross receipts” shall mean any and all compensation and other consideration in any form whatever received directly or indirectly by a subscription television corporation or sponsors. Total gross receipts shall not include any taxes on the services furnished by a subscription television corporation imposed directly on subscribers, or any fees payable pursuant to Section 35003 to the State or any local agency, and collected from subscribers by such subscription television corporation."]
  -- CA:35003@RTC35003.19635
  | .businessExcise35003 =>
    ["(a) Each subscription television corporation shall pay quarterly to the State one percent (1%) of the total gross receipts received in such quarter by such subscription television corporation. All amounts required to be paid to the State under this subdivision shall be paid to the State Board of Equalization.",
    "(b) In addition thereto such subscription television corporation shall pay to each local agency within which it is conducting operations one percent (1%) of the total gross receipts received in such quarter by such subscription television corporation from subscribers or sponsors whose establishments at which subscription television was provided were within such local agency at the time such revenues were received. The quarterly payments to a local agency required by this subdivision are in lieu of all other taxes or fees imposed by the local agency receiving the payments upon the subscription television corporation for the privilege of exercising any franchise or engaging in business. The State Board of Equalization shall collect any amount required to be paid to a local agency under this subdivision, and shall transmit to the local agency involved the amount so collected as promptly as feasible.",
    "(c) The State Board of Equalization shall enforce the provisions of this part and shall adopt such reasonable rules and regulations as they may deem necessary or proper to provide for and facilitate the making and reporting of payments provided for in this section. At all reasonable times the State Board of Equalization may examine all records kept or maintained by such subscription television corporation or under its control which treat of the operations, affairs, property or transactions of the corporation with respect thereto."]
  -- CA:36001@RTC36001.20251724
  | .businessExcise36001 =>
    ["For purposes of this part:",
    "(a) The following terms shall have the same meaning as those terms are defined in Division 2 (commencing with Section 16100) of Title 1 of Part 6 of the Penal Code: “ammunition,” “ammunition vendor,” and “firearm precursor part.”",
    "(b) “Department” means the California Department of Tax and Fee Administration.",
    "(c) “Firearm” shall have the same meaning as that term is defined in subdivisions (a) and (b) of Section 16520 of the Penal Code.",
    "(d) “Firearms manufacturer” means any entity licensed to manufacture firearms pursuant to Chapter 44 (commencing with Section 921) of Title 18 of the United States Code that engages in any retail sale of a firearm or firearm precursor part to a consumer in California.",
    "(e) “Gross receipts” shall have the same meaning as that term is defined in Section 6012.",
    "(f) “Law enforcement agency” means any department or agency of the state or of any county, city, or other political subdivision thereof that employs any peace officer who is authorized to carry a firearm while on duty, or any department or agency of the federal government or a federally recognized Indian tribe with jurisdiction that has tribal land in California that employs any police officer or criminal investigator authorized to carry a firearm while on duty.",
    "(g) “Licensed firearms dealer” shall have the same meaning provided in Section 26700 of the Penal Code.",
    "(h) “Peace officer” means any person described in Chapter 4.5 (commencing with Section 830) of Title 3 of Part 2 of the Penal Code who is authorized to carry a firearm on duty, or any police officer or criminal investigator employed by the federal government or a federally recognized Indian tribe with jurisdiction that has tribal land in California, who is authorized to carry a firearm while on duty.",
    "(i) (1) “Retail sale” shall have the same meaning as that term is defined in Section 6007.",
    "(2) (A) For purposes of the excise tax imposed by Section 36011 only, a licensed firearms dealer, firearms manufacturer, or ammunition vendor in this state that transfers physical possession of any firearm, firearm precursor part, or ammunition to a purchaser in this state on behalf of an out-of-state retailer engaged in business in this state shall be deemed the retailer of the firearm, firearm precursor part, or ammunition.",
    "(B) As used in this paragraph, the term “retailer engaged in business in this state” has the same meaning as that term is defined in subdivision (c) of Section 6203 and includes, but is not limited to, any retailer that meets the threshold set forth in paragraph (4) of subdivision (c) of Section 6203 by calculating its total combined sales of tangible personal property for delivery in this state pursuant to Section 6044.",
    "(C) As used in this paragraph, the term “retailer” has the same meaning as that term is defined by Section 6015.",
    "(D) This paragraph shall become operative on October 1, 2025."]
  -- CA:36005@RTC36005.202567180
  | .businessExcise36005 =>
    ["(a) There is hereby established in the State Treasury the Gun Violence Prevention and School Safety Fund to receive moneys pursuant to Section 36041.",
    "(b) All moneys in the Gun Violence Prevention and School Safety Fund, including interest or dividends earned by the fund, shall be distributed annually in accordance with the allocation formula provided in subdivision (c), provided that the dollar amounts specified in that subdivision shall be annually adjusted to account for changes in the California Consumer Price Index.",
    "(c) Moneys in the Gun Violence Prevention and School Safety Fund shall be annually allocated in the following order:",
    "(1) The first seventy-five million dollars ($75,000,000) available in the fund, or as much of that amount as is available, shall be continuously appropriated annually to the Board of State and Community Corrections, or other successor agency designated by law as the administering agency for the California Violence Intervention and Prevention (CalVIP) Grant Program, to fund CalVIP Grants and administration and evaluations of CalVIP-supported programs, in accordance with Title 10.2 (commencing with Section 14130) of Part 4 of the Penal Code.",
    "(2) The next fifty million dollars ($50,000,000) available in the fund, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be annually allocated to the State Department of Education to enhance school safety by addressing risk factors for gun violence affecting pupils in kindergarten and grades 1 to 12, inclusive, through the funding of related measures, including, without limitation, the measures described in subparagraphs (A) to (D), inclusive. The State Department of Education may use these funds to support both activities conducted directly by the State Department of Education and those conducted through contracts with, or grants to, other entities.",
    "(A) Physical security improvements, including, but not limited to, the installation of interior locks for purposes of Section 17586 of the Education Code.",
    "(B) Physical safety assessments.",
    "(C) School-based or school-linked mental health and behavioral services, including training for teachers and employees.",
    "(D) Before school and after school programs for at-risk pupils, including programs offered by entities eligible to receive funding under the Bipartisan Safer Communities Act Stronger Connections Grant Program.",
    "(3) The next fifteen million dollars ($15,000,000) available in the fund, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be annually allocated to the Judicial Council to support a court-based firearm relinquishment grant program to be administered in coordination with the Department of Justice to ensure the prompt, consistent, and safe removal of firearms by the Department of Justice and local law enforcement agencies from individuals who become prohibited from owning or possessing firearms and ammunition pursuant to a criminal conviction or other criminal or civil court order, including, but not limited to, criminal protective orders, domestic violence restraining orders, gun violence restraining orders, civil harassment restraining orders, and workplace violence restraining orders. The grant program shall be designed to reduce the number of people who are entered into or remain in the Armed Prohibited Persons System, including by supporting partnerships with courts and local law enforcement agencies.",
    "(4) The next fifteen million dollars ($15,000,000) available in the fund, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be annually allocated to the Department of Justice to fund a victims of gun violence grant program. The purpose of this program is to support evidence-based activities to equitably improve investigations and clearance rates in firearm homicide and firearm assault investigations in communities disproportionately impacted by firearm homicides and firearm assaults, and thereby help reduce gun violence in communities across California. Grants from this program shall be made on a competitive basis to state, local, or tribal law enforcement agencies and prosecuting offices for activities that have the specific objective of increasing clearance rates for firearm homicides and nonfatal shootings, which may include, without limitation, hiring and training detectives dedicated to investigating these offenses, hiring and training personnel or other partners to coordinate with victims and witnesses or to collect, process, and test relevant evidence, improving data analysis, forensics, and technological capacities, and promoting recurring and trauma-informed engagement with victims, witnesses, and other impacted community members in a manner that builds trust, safety, and collaboration.",
    "(5) The next two million five hundred thousand dollars ($2,500,000) available in the fund per year, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be annually allocated to the Department of Justice to support activities to inform firearm and ammunition purchasers and firearm owners about gun safety laws and responsibilities, such as safe firearm storage, and to promote implementation and coordination of gun violence prevention efforts through activities such as technical assistance, training, capacity building, and local gun violence data and problem analysis support for local governments, law enforcement agencies, community-based service providers, and other stakeholders. The Department of Justice may use these funds to support activities conducted directly by the Department of Justice or conducted through contracts with, or grants to, other entities.",
    "(6) The next two million five hundred thousand dollars ($2,500,000) available in the fund, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be annually allocated to the Office of Emergency Services to provide counseling and trauma-informed support services to direct and secondary victims of mass shootings and other gun homicides and to individuals who have experienced chronic exposure to community gun violence. The office may use these funds to support activities directly conducted by the office, or conducted through contracts with, or grants to, other entities, and to help reduce gun violence in communities across California.",
    "(7) The next one million dollars ($1,000,000) available in the fund, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be allocated to the University of California, Davis, California Firearm Violence Research Center, if those funds are accepted by the Regents of the University of California, for a one-time grant for gun violence research and initiatives to educate health care providers and other stakeholders about clinical tools and other interventions for preventing firearm suicide and injury. This allocation may, if sufficient funds are not available, be made over the course of more than one budget year; however, the total amount allocated pursuant to this paragraph across all years shall not exceed one million dollars ($1,000,000).",
    "(d) Any remaining moneys available in the fund each year after the allocations described in subdivision (c) shall, upon appropriation by the Legislature, be allocated to fund and support activities and programs focused on preventing gun violence, supporting victims of gun violence, and otherwise remediating the harmful effects of gun violence.",
    "(e) Except as otherwise provided in this section or in any other law, a department or agency may reserve up to 5 percent of the funds appropriated to that department or agency under subdivision (c) for the costs of administering and promoting the effectiveness of programs supported by this act, including, without limitation, costs to employ personnel, develop and review grant solicitations, publicize grant opportunities, engage with and provide technical assistance to prospective grant applicants and grantees, and conduct or support data collection or research evaluations."]
  -- CA:36021@RTC36021.20232317
  | .businessExcise36021 =>
    ["(a) There are exempted from the tax imposed by this part, the gross receipts from the retail sale of any firearm, firearm precursor part, or ammunition to any active or retired peace officer or any law enforcement agency employing that peace officer.",
    "(b) There are exempted from the tax imposed by this part, the gross receipts from the retail sale of any firearm, firearm precursor part, or ammunition by any licensed firearms dealer, firearms manufacturer, or ammunition vendor in any quarterly period in which the total gross receipts from the retail sales of firearms, firearm precursor parts, or ammunition by that licensed firearms dealer, firearms manufacturer, or ammunition vendor is less than five thousand dollars ($5,000)."]
  -- CA:36031@RTC36031.20232317
  | .businessExcise36031 =>
    ["(a) The department shall administer and collect the taxes imposed by this part pursuant to the Fee Collection Procedures Law (Part 30 (commencing with Section 55001)). For purposes of this part, the references in the Fee Collection Procedures Law to “fee” shall include the taxes imposed by this part, and references to “feepayer” shall mean any person liable for the payment of the taxes imposed under this part and collected pursuant to that law.",
    "(b) The department may prescribe, adopt, and enforce rules and regulations, including emergency regulations as necessary, relating to the administration and enforcement of this part, including, but not limited to, collections, reporting, refunds, and appeals."]
  -- CA:36034@RTC36034.20232317
  | .businessExcise36034 =>
    ["(a) By no later than March 31, 2024, and thereafter, by no later than the last day of each calendar quarter, the Department of Justice (DOJ) shall provide a list, including the names and business locations of all firearm dealers, firearm manufacturers, and ammunition vendors that are licensed by the DOJ or that are included on any of the centralized lists maintained by the DOJ pursuant to Sections 26715, 28450, and 29060 of the Penal Code, to the California Department of Tax and Fee Administration (CDTFA) for the purposes of administering the excise tax imposed pursuant to this part. The DOJ shall also be authorized to provide this information to the CDTFA, upon its request, for the purposes of administering the excise tax imposed pursuant to this part.",
    "(b) The authority of the DOJ to share the information described in subdivision (a) with the CDTFA shall be in addition to, and notwithstanding any other limitations on, the authority of the DOJ to share that information under any other statute."]
  -- CA:36038@RTC36038.20232317
  | .businessExcise36038 =>
    ["The department shall notify the Department of Justice in the case of any of the following occurrences:",
    "(a) If, after providing notice and the opportunity for a hearing, the department has, pursuant to Section 36037, revoked the certificate of registration of a licensed firearms dealer, ammunition vendor, or firearms manufacturer for violating any provision of this part.",
    "(b) If, after providing notice and the opportunity for a hearing, the department has, pursuant to Section 6070, revoked or suspended the seller’s permit of a licensed firearms dealer, ammunition vendor, or firearms manufacturer for violating any provision of Part 1 (commencing with Section 6001).",
    "(c) If the department has reinstated a certificate of registration or a seller’s permit of a licensed firearms dealer, ammunition vendor, or firearms manufacturer."]
  -- CA:36039@RTC36039.20232317
  | .businessExcise36039 =>
    ["(a) The holder of a certificate of registration that has had their certificate revoked pursuant to Section 36037 may petition the department for reinstatement of the certificate by paying the amount of unpaid excise tax determined, together with any interest and penalties, demonstrating full compliance with the provisions of this part, and paying a fee of fifty dollars ($50) to the department for reinstatement.",
    "(b) The department shall reinstate the certificate of registration of any revoked certificate holder that has satisfactorily complied with subdivision (a).",
    "(c) The fee described in subdivision (a) shall not be subject to refund except as provided in Section 55221."]
  -- CA:34010@RTC34010.202524848
  | .commercialSchedule34010 =>
    ["(a) This part shall be known, and may be cited, as the “Cannabis Tax Law.”",
    "(b) For purposes of this part:",
    "(1) “2020–21 fiscal year baseline” means the total amount of funds disbursed in the sub-trust accounts in fiscal year 2021–22 for the third allocation of the fiscal year 2020–21 revenue, pursuant to subdivision (f) of Section 34019, as determined by the Department of Finance.",
    "(2) “Arm’s length transaction” shall mean a sale entered into in good faith and for valuable consideration that reflects the fair market value in the open market between two informed and willing parties, neither under any compulsion to participate in the transaction.",
    "(3) “Average market price” shall mean both of the following:",
    "(A) (i) In an arm’s length transaction, the average retail price determined by the wholesale cost of the cannabis or cannabis products sold or transferred to a cannabis retailer, plus a mark-up, as determined by the department on a biannual basis in six-month intervals on or before July 1, 2022.",
    "(ii) Notwithstanding clause (i), the department shall not increase the mark-up amount during the period beginning on and after the operative date of the act amending this section by adding this clause and before July 1, 2021.",
    "(B) In a nonarm’s length transaction, the cannabis retailer’s gross receipts from the retail sale of the cannabis or cannabis products.",
    "(4) “Cannabis” has the same meaning as set forth in Section 11018 of the Health and Safety Code and shall also mean medicinal cannabis.",
    "(5) “Cannabis products” has the same meaning as set forth in Section 11018.1 of the Health and Safety Code and shall also mean medicinal concentrates and medicinal cannabis products.",
    "(6) “Cannabis flowers” means the dried flowers of the cannabis plant as defined by the department.",
    "(7) “Cannabis leaves” means all parts of the cannabis plant other than cannabis flowers that are sold or consumed.",
    "(8) “Cannabis retailer” means a person required to be licensed pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code as a retailer, non-storefront retailer, microbusiness, or nonprofit, or any other person otherwise authorized under Division 10 (commencing with Section 26000) of the Business and Professions Code to engage in retail sales.",
    "(9) “CBD isolate” has the same meaning as set forth in Section 26001 of the Business and Professions Code.",
    "(10) “Cultivator” means all persons required to be licensed to cultivate cannabis pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(11) “Department” means the California Department of Tax and Fee Administration or its successor agency.",
    "(12) “Designated for donation” means medicinal cannabis donated by a cultivator to a cannabis retailer for subsequent donation to a medicinal cannabis patient pursuant to Section 26071 of the Business and Professions Code.",
    "(13) “Distributor” means a person required to be licensed as a distributor pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(14) “Enters the commercial market” means cannabis or cannabis products, except for immature cannabis plants and seeds, that complete and comply with a quality assurance review and testing, as described in Section 26110 of the Business and Professions Code.",
    "(15) “Gross receipts” has the same meaning as set forth in Section 6012.",
    "(16) “Manufacturer” means a person required to be licensed as a manufacturer pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(17) “Medicinal cannabis patient” means a qualified patient, as defined in Section 11362.7 of the Health and Safety Code, who possesses a physician’s recommendation that complies with Article 25 (commencing with Section 2525) of Chapter 5 of Division 2 of the Business and Professions Code, or a qualified patient or primary caregiver for a qualified patient issued a valid identification card pursuant to Section 11362.71 of the Health and Safety Code.",
    "(18) “Microbusiness” has the same meaning as set forth in Section 26001 of the Business and Professions Code.",
    "(19) “Nonprofit” has the same meaning as set forth in Section 26070.5 of the Business and Professions Code.",
    "(20) “Person” has the same meaning as set forth in Section 6005.",
    "(21) “Retail sale” has the same meaning as set forth in Section 6007.",
    "(22) “Sale” and “purchase” mean any change of title or possession, exchange, or barter, conditional or otherwise, in any manner or by any means whatsoever, for consideration.",
    "(23) “Sub-trust accounts” means the sub-trust accounts created under subdivision (f) of Section 34019.",
    "(24) “Synthetic cannabinoid” has the same meaning as set forth in Section 26001 of the Business and Professions Code.",
    "(25) “Tax fund” means the California Cannabis Tax Fund created by Section 34018.",
    "(26) “Transfer” means to grant, convey, hand over, assign, sell, exchange, or barter, in any manner or by any means, with or without consideration.",
    "(27) “Unprocessed cannabis” includes cannabis flowers, cannabis leaves, or other categories of harvested cannabis, categories for unprocessed or frozen cannabis or immature plants, or cannabis that is shipped directly to manufacturers."]
  -- CA:34011@RTC34011.202170112
  | .commercialSchedule34011A =>
    ["(a) (1) Effective January 1, 2018, a cannabis excise tax shall be imposed upon purchasers of cannabis or cannabis products sold in this state at the rate of 15 percent of the average market price of any retail sale by a cannabis retailer. A purchaser’s liability for the cannabis excise tax is not extinguished until the cannabis excise tax has been paid to this state except that an invoice, receipt, or other document from a cannabis retailer given to the purchaser pursuant to this subdivision is sufficient to relieve the purchaser from further liability for the tax to which the invoice, receipt, or other document refers.",
    "(2) Each cannabis retailer shall provide a purchaser with an invoice, receipt, or other document that includes a statement that reads: “The cannabis excise taxes are included in the total amount of this invoice.”",
    "(3) The department may prescribe other means to display the cannabis excise tax on an invoice, receipt, or other document from a cannabis retailer given to the purchaser.",
    "(b) (1) A distributor in an arm’s length transaction shall collect the cannabis excise tax from the cannabis retailer on or before 90 days after the sale or transfer of cannabis or cannabis product to the cannabis retailer. A distributor in a nonarm’s length transaction shall collect the cannabis excise tax from the cannabis retailer on or before 90 days after the sale or transfer of cannabis or cannabis product to the cannabis retailer, or at the time of retail sale by the cannabis retailer, whichever is earlier. A distributor shall report and remit the cannabis excise tax to the department pursuant to Section 34015. A cannabis retailer shall be responsible for collecting the cannabis excise tax from the purchaser and remitting the cannabis excise tax to the distributor in accordance with rules and procedures established under law and any regulations adopted by the department.",
    "(2) A distributor shall provide an invoice, receipt, or other similar document to the cannabis retailer that identifies the licensee receiving the product, the distributor from which the product originates, including the associated unique identifier, the amount of cannabis excise tax, and any other information deemed necessary by the department. The department may authorize other forms of documentation under this paragraph.",
    "(c) The excise tax imposed by this section shall be in addition to the sales and use tax imposed by the state and local governments.",
    "(d) Gross receipts from the sale of cannabis or cannabis products for purposes of assessing the sales and use taxes under Part 1 (commencing with Section 6001) shall include the tax levied pursuant to this section.",
    "(e) Cannabis or cannabis products shall not be sold to a purchaser unless the excise tax required by law has been paid by the purchaser at the time of sale.",
    "(f) The sales and use taxes imposed by Part 1 (commencing with Section 6001) shall not apply to retail sales of medicinal cannabis, medicinal cannabis concentrate, edible medicinal cannabis products, or topical cannabis as those terms are defined in Division 10 (commencing with Section 26000) of the Business and Professions Code when a qualified patient or primary caregiver for a qualified patient provides their card issued under Section 11362.71 of the Health and Safety Code and a valid government-issued identification card.",
    "(g) Nothing in this section shall be construed to impose an excise tax upon medicinal cannabis, or medicinal cannabis product, donated for no consideration to a medicinal cannabis patient pursuant to Section 26071 of the Business and Professions Code.",
    "(h) (1) Nothing in this section shall be construed to impose an excise tax upon cannabis or cannabis products designated as a trade sample pursuant to Section 26153.1 of the Business and Professions Code.",
    "(2) A person licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code that sells cannabis or cannabis products designated as a trade sample pursuant to Section 26153.1 of the Business and Professions Code shall be liable for the excise tax imposed by this section as if the person were a cannabis retailer at the time of sale."]
  -- CA:34011@RTC34011.20225619
  | .commercialSchedule34011B =>
    ["(a) (1) Effective on and after January 1, 2018, and before January 1, 2023, a cannabis excise tax shall be imposed upon purchasers of cannabis or cannabis products sold in this state at the rate of 15 percent of the average market price of any retail sale by a cannabis retailer. A purchaser’s liability for the cannabis excise tax is not extinguished until the cannabis excise tax has been paid to this state except that an invoice, receipt, or other document from a cannabis retailer given to the purchaser pursuant to this subdivision is sufficient to relieve the purchaser from further liability for the tax to which the invoice, receipt, or other document refers.",
    "(2) Each cannabis retailer shall provide a purchaser with an invoice, receipt, or other document that includes a statement that reads: “The cannabis excise taxes are included in the total amount of this invoice.”",
    "(3) The department may prescribe other means to display the cannabis excise tax on an invoice, receipt, or other document from a cannabis retailer given to the purchaser.",
    "(b) (1) A distributor in an arm’s length transaction shall collect the cannabis excise tax imposed by this section from the cannabis retailer on or before 90 days after the sale or transfer of cannabis or cannabis product to the cannabis retailer. A distributor in a nonarm’s length transaction shall collect the cannabis excise tax from the cannabis retailer on or before 90 days after the sale or transfer of cannabis or cannabis product to the cannabis retailer, or at the time of retail sale by the cannabis retailer, whichever is earlier. A distributor shall report and remit the cannabis excise tax to the department pursuant to Section 34015. A cannabis retailer shall be responsible for collecting the cannabis excise tax from the purchaser and remitting the cannabis excise tax to the distributor in accordance with rules and procedures established under law and any regulations adopted by the department.",
    "(2) A distributor shall provide an invoice, receipt, or other similar document to the cannabis retailer that identifies the licensee receiving the product, the distributor from which the product originates, including the associated unique identifier, the amount of cannabis excise tax, and any other information deemed necessary by the department. The department may authorize other forms of documentation under this paragraph.",
    "(c) The cannabis excise tax imposed by this section shall be in addition to the sales and use tax imposed by the state and local governments.",
    "(d) Gross receipts from the sale of cannabis or cannabis products for purposes of assessing the sales and use taxes under Part 1 (commencing with Section 6001) shall include the tax levied pursuant to this section.",
    "(e) Cannabis or cannabis products shall not be sold to a purchaser unless the cannabis excise tax imposed by this section has been paid by the purchaser at the time of sale.",
    "(f) This section shall not be construed to impose a cannabis excise tax upon medicinal cannabis, or medicinal cannabis product, donated for no consideration to a medicinal cannabis patient pursuant to Section 26071 of the Business and Professions Code.",
    "(g) (1) This section shall not be construed to impose a cannabis excise tax upon cannabis or cannabis products designated as a trade sample pursuant to Section 26153.1 of the Business and Professions Code.",
    "(2) A person licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code that sells cannabis or cannabis products designated as a trade sample pursuant to Section 26153.1 of the Business and Professions Code shall be liable for the cannabis excise tax imposed by this section as if the person were a cannabis retailer at the time of sale.",
    "(h) This section shall be inoperative on April 1, 2023."]
  -- CA:34011.01@RTC34011.01.20225620
  | .commercialSchedule34011_01 =>
    ["(a) Any amount owed by a cannabis retailer to a distributor in connection with the collection of cannabis excise tax owed prior to January 1, 2023, shall be paid by the retailer to the distributor on or before April 1, 2023. This section shall not be construed to require the department to enforce this obligation.",
    "(b) A cannabis retailer may claim a credit on the cannabis excise tax return for cannabis excise tax amounts paid to a distributor, pursuant to Section 34011, before January 1, 2023, on cannabis or cannabis products sold to a purchaser on or after January 1, 2023, for which the cannabis retailer is responsible for remitting to the department."]
  -- CA:34011.1@RTC34011.1.20225621
  | .commercialSchedule34011_1 =>
    ["(a) (1) Until December 31, 2025, a licensed cannabis retailer that has received approval from the Department of Cannabis Control for a fee waiver under Section 26249 of the Business and Professions Code may retain vender compensation in an amount equal to 20 percent of the cannabis excise tax. For purposes of this paragraph, approval for a fee waiver under Section 26249 includes approval for a fee waiver that is contingent upon the availability of funds.",
    "(2) To apply to retain vendor compensation pursuant to this section, a cannabis retailer shall complete a one-page application in a form and manner prescribed by the department that sets forth the name under which they transact or intend to transact business, the location of their place or places of business, and any other information the department may require. The cannabis retailer shall also include with the application their seller’s permit number and cannabis tax permit number and a copy of their cannabis license and Department of Cannabis Control approved fee waiver. An application for a permit shall be authenticated in a form or pursuant to methods as may be prescribed by the department.",
    "(3) Upon verification that a licensed cannabis retailer meets the requirements of this subdivision, the department shall issue the cannabis retailer a notice approving vendor compensation under this section.",
    "(4) To maintain eligibility for vendor compensation under this section, a licensed cannabis retailer shall maintain eligibility for a fee waiver under Section 26249 of the Business and Professions Code and any relevant implementing regulations. An approval for vendor compensation under this section shall expire on the last day of the calendar quarter following notification to the department pursuant to paragraph (5) that a cannabis retailer is no longer eligible for a fee waiver. If a cannabis retailer maintains eligibility for a fee waiver, an approval for vendor compensation under this subdivision shall remain valid for one year commencing on the first day of the calendar quarter following the date the department issues the notice, and may be renewed pursuant to paragraph (2) or other procedures as may be prescribed by the department.",
    "(5) To notify the department of a cannabis retailer’s eligibility for vendor compensation under this section, the Department of Cannabis Control shall do either of the following:",
    "(A) Maintain a database accessible to the department reflecting whether a cannabis retailer is eligible or has become ineligible for a fee waiver under Section 26249 of the Business and Professions Code and implementing regulations.",
    "(B) Otherwise provide information upon request of the department for purposes of verifying a cannabis retailer’s eligibility under this section.",
    "(b) This section shall become operative on January 1, 2023."]
  -- CA:34011.2@RTC34011.2.20251271
  | .commercialSchedule34011_2 =>
    ["(a) (1) Effective on and after January 1, 2023, a cannabis excise tax shall be imposed upon purchasers of cannabis or cannabis products sold in this state at 15 percent of the gross receipts of any retail sale by a cannabis retailer.",
    "(2) Notwithstanding paragraph (1), on and after July 1, 2025, and before October 1, 2025, the cannabis excise tax rate imposed in paragraph (1) shall be 19 percent of the gross receipts of any retail sale by a cannabis retailer as determined by the department, in consultation with the Department of Finance, pursuant to this section, as added by Section 22 of Chapter 56 of the Statutes of 2022.",
    "(3) For the 2028–29 fiscal year and every two years thereafter, the department, in consultation with the Department of Finance, shall, on or before May 1 of the fiscal year immediately preceding the applicable fiscal year, adjust the cannabis excise tax rate upon purchasers of cannabis or cannabis products imposed in paragraph (1) by the additional percentage of the gross receipts of any retail sale by a cannabis retailer that the department estimates will generate an amount of revenue equivalent to the amount that would have been collected in the previous fiscal year pursuant to the weight-based cultivation tax imposed under Section 34012 as it read on June 29, 2022. In no case shall the cannabis excise tax exceed 19 percent of the gross receipts of retail sale. The department shall round the rate calculated under this subdivision to the nearest one-quarter of 1 percent. The adjusted rate shall become operative the following July 1.",
    "(4) On or before May 1, 2028, and each May 1 every two years thereafter, the department, in consultation with the Department of Finance, shall estimate the amount of revenue that would have been collected in the previous fiscal year pursuant to the weight-based cultivation tax imposed under Section 34012 as it read on June 29, 2022. The department shall estimate this amount by projecting the revenue from weight-based cultivation taxes that would have been collected in the previous calendar year based on information available to the department, including, but not limited to, information in the track and trace system required pursuant to Chapter 6.5 (commencing with Section 26067) of Division 10 of the Business and Professions Code, or any implementing regulations, as a percentage of gross receipts from the retail sale of cannabis and cannabis products by cannabis retailers in the previous calendar year.",
    "(b) A purchaser’s liability for the cannabis excise tax is not extinguished until the cannabis excise tax has been paid to this state, except that an invoice, receipt, or other document from a cannabis retailer given to the purchaser pursuant to this section is sufficient to relieve the purchaser from further liability for the tax to which the invoice, receipt, or other document refers.",
    "(c) A cannabis retailer shall be responsible for collecting the cannabis excise tax from the purchaser and remitting that tax to the department in accordance with this division.",
    "(d) The cannabis retailer shall provide each purchaser with an invoice, receipt, or other document that separately states the cannabis excise tax.",
    "(e) The cannabis excise tax imposed by this section shall be in addition to the sales and use tax imposed by the state and local governments.",
    "(f) Gross receipts from the sale of cannabis or cannabis products for purposes of assessing the sales and use taxes under Part 1 (commencing with Section 6001) shall include the tax levied pursuant to this section.",
    "(g) Cannabis or cannabis products shall not be sold to a purchaser unless the cannabis excise tax imposed by this section has been paid by the purchaser at the time of sale.",
    "(h) This section shall not be construed to impose a cannabis excise tax upon medicinal cannabis, or medicinal cannabis product, donated for no consideration to a medicinal cannabis patient pursuant to Section 26071 of the Business and Professions Code.",
    "(i) (1) This section shall not be construed to impose a cannabis excise tax upon cannabis or cannabis products designated as a trade sample pursuant to Section 26153.1 of the Business and Professions Code.",
    "(2) A person licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code that sells cannabis or cannabis products designated as a trade sample pursuant to Section 26153.1 of the Business and Professions Code shall be liable for the cannabis excise tax imposed by this section as if the person were a cannabis retailer at the time of sale."]
  -- CA:34012@RTC34012.202170113
  | .commercialSchedule34012A =>
    ["(a) Effective January 1, 2018, there is hereby imposed a cultivation tax on all harvested cannabis that enters the commercial market upon all cultivators. The tax shall be due after the cannabis is harvested and enters the commercial market.",
    "(1) The tax for cannabis flowers shall be nine dollars and twenty-five cents ($9.25) per dry-weight ounce.",
    "(2) The tax for cannabis leaves shall be set at two dollars and seventy-five cents ($2.75) per dry-weight ounce.",
    "(b) The department may adjust the tax rate for cannabis leaves annually to reflect fluctuations in the relative price of cannabis flowers to cannabis leaves.",
    "(c) The department may from time to time establish other categories of harvested cannabis, categories for unprocessed or frozen cannabis or immature plants, or cannabis that is shipped directly to manufacturers. These categories shall be taxed at their relative value compared with cannabis flowers.",
    "(d) The department may prescribe by regulation a method and manner for payment of the cultivation tax that utilizes tax stamps or state-issued product bags that indicate that all required tax has been paid on the product to which the tax stamp is affixed or in which the cannabis is packaged.",
    "(e) The tax stamps and product bags shall be of the designs, specifications, and denominations as may be prescribed by the department and may be purchased by any licensee under Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(f) Subsequent to the establishment of a tax stamp program, the department may by regulation provide that cannabis shall not be removed from a licensed cultivation facility or transported on a public highway unless in a state-issued product bag bearing a tax stamp in the proper denomination.",
    "(g) The tax stamps and product bags shall be capable of being read by a scanning or similar device and must be traceable utilizing the track and trace system pursuant to Section 26068 of the Business and Professions Code.",
    "(h) Cultivators shall be responsible for payment of the tax pursuant to regulations adopted by the department. A cultivator’s liability for the tax is not extinguished until the tax has been paid to this state except that an invoice, receipt, or other document from a distributor or manufacturer given to the cultivator pursuant to paragraph (3) is sufficient to relieve the cultivator from further liability for the tax to which the invoice, receipt, or other document refers. Cannabis shall not be sold unless the tax has been paid as provided in this part.",
    "(1) A distributor shall collect the cultivation tax from a cultivator on all harvested cannabis that enters the commercial market. This paragraph shall not apply where a cultivator is not required to send, and does not send, the harvested cannabis to a distributor.",
    "(2) (A) A manufacturer shall collect the cultivation tax from a cultivator on the first sale or transfer of unprocessed cannabis by a cultivator to a manufacturer. The manufacturer shall remit the cultivation tax collected on the cannabis product sold or transferred to a distributor for quality assurance, inspection, and testing, as described in Section 26110 of the Business and Professions Code. This paragraph shall not apply where a distributor collects the cultivation tax from a cultivator pursuant to paragraph (1).",
    "(B) Notwithstanding subparagraph (A), the department may prescribe a substitute method and manner for collection and remittance of the cultivation tax under this paragraph, including a method and manner for collection of the cultivation tax by a distributor.",
    "(3) A distributor or manufacturer shall provide to the cultivator, and a distributor that collects the cultivation tax from a manufacturer pursuant to paragraph (2) shall provide to the manufacturer, an invoice, receipt, or other similar document that identifies the licensee receiving the product, the cultivator from which the product originates, including the associated unique identifier, the amount of cultivation tax, and any other information deemed necessary by the department. The department may authorize other forms of documentation under this paragraph.",
    "(4) The department may adopt regulations prescribing procedures for the refund of cultivation tax collected on cannabis or cannabis product that fails quality assurance, inspection, and testing as described in Section 26110 of the Business and Professions Code.",
    "(i) All cannabis removed from a cultivator’s premises, except for plant waste or medicinal cannabis or medicinal cannabis products designated for donation, shall be presumed to be sold and thereby taxable under this section, except as otherwise exempt pursuant to Section 34012.2.",
    "(j) The tax imposed by this section shall be imposed on all cannabis cultivated in the state pursuant to rules and regulations promulgated by the department, but shall not apply to cannabis cultivated for personal use under Section 11362.1 of the Health and Safety Code or cultivated by a qualified patient or primary caregiver in accordance with the Compassionate Use Act of 1996 (Proposition 215), found in Section 11362.5 of the Health and Safety Code.",
    "(k) (1) For the 2020 calendar year, the rates set forth in subdivisions (a), (b), and (c) shall be adjusted by the department for inflation.",
    "(2) For the 2021 calendar year, the rates shall be those imposed for the 2020 calendar year in paragraph (1) and shall not be adjusted for inflation unless the adjustment is for an inflation rate that is less than zero.",
    "(3) For the 2022 calendar year, the rates shall be those imposed for the 2021 calendar year in paragraph (2) and shall be adjusted by the department for inflation.",
    "(4) Beginning January 1, 2023, the rates imposed for the previous calendar year shall be adjusted by the department annually for inflation.",
    "(l) The Department of Cannabis Control is not responsible for enforcing any provisions of the cultivation tax."]
  -- CA:34012@RTC34012.20225623
  | .commercialSchedule34012B =>
    ["(a) (1) Effective January 1, 2018, and before July 1, 2022, there is hereby imposed a cultivation tax on all harvested cannabis that enters the commercial market upon all cultivators. The tax shall be due after the cannabis is harvested and enters the commercial market.",
    "(A) The tax for cannabis flowers shall be nine dollars and twenty-five cents ($9.25) per dry-weight ounce.",
    "(B) The tax for cannabis leaves shall be set at two dollars and seventy-five cents ($2.75) per dry-weight ounce.",
    "(2) Notwithstanding paragraph (1), the cultivation tax imposed by this subdivision shall not apply to harvested cannabis that enters the commercial market and no tax collection is required pursuant to subdivision (h) if any of the following apply:",
    "(A) The harvested cannabis was first sold or transferred by a cultivator to a manufacturer on or after July 1, 2022.",
    "(B) The harvested cannabis was first sold or transferred by a cultivator to a distributor on or after July 1, 2022.",
    "(C) The harvested cannabis, or cannabis products containing that harvested cannabis, was first sold or transferred by a microbusiness to a distributor or manufacturer that arranges for laboratory testing pursuant to subdivision (a) of Section 26110 of the Business and Professions Code on or after July 1, 2022.",
    "(3) It is the intent of the Legislature that the suspension of the cultivation tax imposed by paragraph (2) apply only to cannabis that is ultimately subject, at retail sale as either cannabis or as cannabis products containing the harvested cannabis, to the cannabis excise tax imposed pursuant to Section 34011.2.",
    "(b) The department may adjust the tax rate for cannabis leaves annually to reflect fluctuations in the relative price of cannabis flowers to cannabis leaves.",
    "(c) The department may from time to time establish other categories of harvested cannabis, categories for unprocessed or frozen cannabis or immature plants, or cannabis that is shipped directly to manufacturers. These categories shall be taxed at their relative value compared with cannabis flowers.",
    "(d) The department may prescribe by regulation a method and manner for payment of the cultivation tax that utilizes tax stamps or state-issued product bags that indicate that all required tax has been paid on the product to which the tax stamp is affixed or in which the cannabis is packaged.",
    "(e) The tax stamps and product bags shall be of the designs, specifications, and denominations as may be prescribed by the department and may be purchased by any licensee under Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(f) Subsequent to the establishment of a tax stamp program, the department may by regulation provide that cannabis shall not be removed from a licensed cultivation facility or transported on a public highway unless in a state-issued product bag bearing a tax stamp in the proper denomination.",
    "(g) The tax stamps and product bags shall be capable of being read by a scanning or similar device and must be traceable utilizing the track and trace system pursuant to Section 26068 of the Business and Professions Code.",
    "(h) Cultivators shall be responsible for payment of the tax pursuant to regulations adopted by the department. A cultivator’s liability for the tax is not extinguished until the tax has been paid to this state except that an invoice, receipt, or other document from a distributor or manufacturer given to the cultivator pursuant to paragraph (3) is sufficient to relieve the cultivator from further liability for the tax to which the invoice, receipt, or other document refers. Cannabis shall not be sold unless the tax has been paid as provided in this part.",
    "(1) A distributor shall collect the cultivation tax from a cultivator on all harvested cannabis that enters the commercial market. This paragraph shall not apply where a cultivator is not required to send, and does not send, the harvested cannabis to a distributor.",
    "(2) (A) A manufacturer shall collect the cultivation tax from a cultivator on the first sale or transfer of unprocessed cannabis by a cultivator to a manufacturer. The manufacturer shall remit the cultivation tax collected on the cannabis product sold or transferred to a distributor for quality assurance, inspection, and testing, as described in Section 26110 of the Business and Professions Code. This paragraph shall not apply where a distributor collects the cultivation tax from a cultivator pursuant to paragraph (1).",
    "(B) Notwithstanding subparagraph (A), the department may prescribe a substitute method and manner for collection and remittance of the cultivation tax under this paragraph, including a method and manner for collection of the cultivation tax by a distributor.",
    "(3) A distributor or manufacturer shall provide to the cultivator, and a distributor that collects the cultivation tax from a manufacturer pursuant to paragraph (2) shall provide to the manufacturer, an invoice, receipt, or other similar document that identifies the licensee receiving the product, the cultivator from which the product originates, including the associated unique identifier, the amount of cultivation tax, and any other information deemed necessary by the department. The department may authorize other forms of documentation under this paragraph.",
    "(4) The department may adopt regulations prescribing procedures for the refund of cultivation tax collected on cannabis or cannabis product that fails quality assurance, inspection, and testing as described in Section 26110 of the Business and Professions Code.",
    "(i) All cannabis removed from a cultivator’s premises, except for plant waste or medicinal cannabis or medicinal cannabis products designated for donation, shall be presumed to be sold and thereby taxable under this section, except as otherwise exempt pursuant to Section 34012.2.",
    "(j) The tax imposed by this section shall be imposed on all cannabis cultivated in the state pursuant to rules and regulations promulgated by the department, but shall not apply to cannabis cultivated for personal use under Section 11362.1 of the Health and Safety Code or cultivated by a qualified patient or primary caregiver in accordance with the Compassionate Use Act of 1996 (Proposition 215), found in Section 11362.5 of the Health and Safety Code.",
    "(k) (1) For the 2020 calendar year, the rates set forth in subdivisions (a), (b), and (c) shall be adjusted by the department for inflation.",
    "(2) For the 2021 calendar year, the rates shall be those imposed for the 2020 calendar year in paragraph (1) and shall not be adjusted for inflation unless the adjustment is for an inflation rate that is less than zero.",
    "(3) For the 2022 calendar year, until July 1, 2022, the rates shall be those imposed for the 2021 calendar year in paragraph (2) and shall be adjusted by the department for inflation.",
    "(l) The Department of Cannabis Control is not responsible for enforcing any provisions of the cultivation tax."]
  -- CA:34012.1@RTC34012.1.201983712
  | .commercialSchedule34012_1 =>
    ["(a) Notwithstanding Section 34012, on and after the operative date of the act adding this section, the cultivation tax shall not be imposed on medicinal cannabis designated for donation by a cultivator in the track and trace system.",
    "(b) A person licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code that certifies in writing that medicinal cannabis or a medicinal cannabis product will be donated to a medicinal cannabis patient and sells or uses the medicinal cannabis or medicinal cannabis product in some manner or for some purpose other than donation, shall be liable for the taxes under this part. The certification in writing shall relieve the cultivator that donates the medicinal cannabis from liability for the taxes imposed and shall relieve the distributor from liability for the taxes required to be collected under this part, only if the certification is taken in good faith.",
    "(c) A distributor or manufacturer shall not collect or remit the cultivation tax for medicinal cannabis or medicinal cannabis products designated for donation by a cultivator.",
    "(d) A cultivator shall keep records of any medicinal cannabis or medicinal cannabis products designated for donation.",
    "(e) Nothing in this part shall be construed to impose a cultivation tax upon medicinal cannabis or medicinal cannabis products designated for donation.",
    "(f) For purposes of this section, “medicinal cannabis” and “medicinal cannabis product” shall mean cannabis and cannabis product, as defined in Section 26001 of the Business and Professions Code, intended for use pursuant to the Compassionate Use Act of 1996 (Proposition 215), found in Section 11362.5 of the Health and Safety Code, by a medicinal cannabis patient.",
    "(g) (1) This section shall become operative upon completion of the necessary changes to the track and trace program in order to implement the act adding this section, as determined by the Department of Food and Agriculture, or on March 1, 2020, whichever occurs first.",
    "(2) This section shall remain in effect only until five years after it becomes operative, and as of that date is repealed."]
  -- CA:34012.2@RTC34012.2.202170114
  | .commercialSchedule34012_2 =>
    ["(a) On and after January 1, 2022, there is exempt from the cultivation tax imposed pursuant to Section 34012 the cultivation of all harvested cannabis that will be, or has been, designated a trade sample pursuant to Section 26153.1 of the Business and Professions Code and all harvested cannabis that is used to manufacture a cannabis product that is designated a trade sample pursuant to Section 26153.1 of the Business and Professions Code.",
    "(b) The department shall adopt regulations prescribing the procedures for how the exemption provided in subdivision (a) shall be implemented.",
    "(c) A person licensed under Division 10 (commencing with Section 26000) of the Business and Professions Code that sells cannabis exempt from the cultivation tax pursuant to subdivision (a) or sells any cannabis product that is manufactured with cannabis exempt from the cultivation tax pursuant to subdivision (a) shall be liable for the cultivation tax imposed by Section 34012 as if the person were a cultivator of the cannabis at the time of sale.",
    "(d) Notwithstanding any other law, the department may adopt and readopt emergency regulations to implement this section. The provisions of this section shall be applicable to emergency regulations adopted or readopted pursuant to this section. The emergency regulations authorized by this section shall be deemed an emergency and necessary for the immediate preservation of public peace, health, safety or general welfare."]
  -- CA:34012.3@RTC34012.3.20225624
  | .commercialSchedule34012_3 =>
    ["(a) The cannabis excise tax required to be collected by a cannabis retailer, and any amount not returned to the purchaser that is not tax but was collected from the purchaser under the representation by the cannabis retailer that it was tax, constitutes debt owed by the cannabis retailer to this state.",
    "(b) This section shall become operative on January 1, 2023."]
  -- CA:34012.5@RTC34012.5.20225625
  | .commercialSchedule34012_5 =>
    ["(a) The cultivation tax and cannabis excise tax imposed pursuant to Section 34011 required to be collected by the distributor, or required to be collected by the manufacturer pursuant to paragraph (2) of subdivision (h) of Section 34012, and any amount unreturned to the cultivator or cannabis retailer that is not tax but was collected from the cultivator or cannabis retailer under the representation by the distributor or the manufacturer that it was tax constitute debts owed by the distributor or the manufacturer to this state.",
    "(b) A distributor or manufacturer that has collected any amount of tax in excess of the amount of tax imposed by this part and actually due from a cultivator or cannabis retailer, may refund such amount to the cultivator or cannabis retailer, even though such tax amount has already been paid over to the department and no corresponding credit or refund has yet been secured. The distributor or manufacturer may claim credit for that overpayment against the amount of tax imposed by this part that is due upon any other quarterly return, providing that credit is claimed in a return dated no later than three years from the date of overpayment.",
    "(c) Any tax collected from a cultivator, cannabis retailer, or purchaser that has not been remitted to the department shall be deemed a debt owed to the State of California by the person required to collect and remit the tax."]
end TaxLaw.BusinessCreditsAnnualVehicleLicensesLaw
