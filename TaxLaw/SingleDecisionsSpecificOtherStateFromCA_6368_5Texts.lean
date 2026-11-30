import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Law
open Lean

inductive Code where
  | byCA_6368_5
  | byCA_6368_7
  | byCA_6369_1
  | byCA_6369_2
  | byCA_6369_5
  | byCA_6374
  | byCA_6375
  | byCA_6376_5
  | byCA_6379_5
  | byCA_6379
  | byCA_18003
  | byCA_18011
  | byCA_17131_3
  | byCA_24303
  | byCA_17151_1
  | byCA_17151_2
  | byCA_17156_1
  | byCA_17016
  | byCA_17142
  | byCA_17952
  | byCA_17953
  | byCA_17936
  | byCA_17946
  | byCA_17948_2
  | byCA_19907
  | byCA_17954
  | byCA_6271
  | byCA_6274
  | byCA_6284
  | byCA_17743
  | byCA_17744
  | byCA_17779
  | byCA_19120
  | byCA_19295_2
  | byCA_19295
  | byCA_19178
  | byCA_19542_3
  | byCA_19706
  | byUS_7201
  | byUS_7203
  | byUS_7483
  | byUS_7486
  | byUS_6407
  | byCA_4656_5
  | byCA_2504
  | byCA_2611_4
  | byCA_2635_5
  | byCA_2635
  | byCA_2927
  | byCA_2955
  | byCA_214_3
  | byCA_747
  | byCA_1367
  | byCA_414
  | byCA_4841
  | byCA_4988
  | byCA_5073
  | byCA_5086_1
  | byUS_5275
  | byUS_5111
  | byCA_30176_2
  | byCA_30178_2
  | byCA_30003
  | byCA_30101
  | byCA_31003
  | byCA_44005
  | byCA_55363
  | byCA_50108_1
  | byCA_3802
  | byCA_3950
  | byCA_3962
  | byCA_3964
  | byCA_3966
  | byCA_3967
  | byCA_3969
  | byCA_4116
  | byCA_6451
  | byCA_6454
  | byCA_6457
  | byCA_6594
  | byCA_6811
  | byCA_6813
  | byCA_6826
  | byCA_6831
  | byCA_6832_6
  | byCA_6067
  | byCA_6070
  | byCA_6152
  | byCA_6154
  | byCA_6156
  | byCA_6162
  | byCA_6172
  | byCA_6051_6
  | byCA_6201_6
  | byCA_6206
  | byCA_6249
  | byCA_6007_5
  | byCA_6008
  | byCA_6009_1
  | byCA_6041_1
  | byCA_6042
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .byCA_6368_5 => "6368.5"
  | .byCA_6368_7 => "6368.7"
  | .byCA_6369_1 => "6369.1"
  | .byCA_6369_2 => "6369.2"
  | .byCA_6369_5 => "6369.5"
  | .byCA_6374 => "6374"
  | .byCA_6375 => "6375"
  | .byCA_6376_5 => "6376.5"
  | .byCA_6379_5 => "6379.5"
  | .byCA_6379 => "6379"
  | .byCA_18003 => "18003"
  | .byCA_18011 => "18011"
  | .byCA_17131_3 => "17131.3"
  | .byCA_24303 => "24303"
  | .byCA_17151_1 => "17151.1"
  | .byCA_17151_2 => "17151.2"
  | .byCA_17156_1 => "17156.1"
  | .byCA_17016 => "17016"
  | .byCA_17142 => "17142"
  | .byCA_17952 => "17952"
  | .byCA_17953 => "17953"
  | .byCA_17936 => "17936"
  | .byCA_17946 => "17946"
  | .byCA_17948_2 => "17948.2"
  | .byCA_19907 => "19907"
  | .byCA_17954 => "17954"
  | .byCA_6271 => "6271"
  | .byCA_6274 => "6274"
  | .byCA_6284 => "6284"
  | .byCA_17743 => "17743"
  | .byCA_17744 => "17744"
  | .byCA_17779 => "17779"
  | .byCA_19120 => "19120"
  | .byCA_19295_2 => "19295.2"
  | .byCA_19295 => "19295"
  | .byCA_19178 => "19178"
  | .byCA_19542_3 => "19542.3"
  | .byCA_19706 => "19706"
  | .byUS_7201 => "US:7201"
  | .byUS_7203 => "US:7203"
  | .byUS_7483 => "US:7483"
  | .byUS_7486 => "US:7486"
  | .byUS_6407 => "US:6407"
  | .byCA_4656_5 => "4656.5"
  | .byCA_2504 => "2504"
  | .byCA_2611_4 => "2611.4"
  | .byCA_2635_5 => "2635.5"
  | .byCA_2635 => "2635"
  | .byCA_2927 => "2927"
  | .byCA_2955 => "2955"
  | .byCA_214_3 => "214.3"
  | .byCA_747 => "747"
  | .byCA_1367 => "1367"
  | .byCA_414 => "414"
  | .byCA_4841 => "4841"
  | .byCA_4988 => "4988"
  | .byCA_5073 => "5073"
  | .byCA_5086_1 => "5086.1"
  | .byUS_5275 => "US:5275"
  | .byUS_5111 => "US:5111"
  | .byCA_30176_2 => "30176.2"
  | .byCA_30178_2 => "30178.2"
  | .byCA_30003 => "30003"
  | .byCA_30101 => "30101"
  | .byCA_31003 => "31003"
  | .byCA_44005 => "44005"
  | .byCA_55363 => "55363"
  | .byCA_50108_1 => "50108.1"
  | .byCA_3802 => "3802"
  | .byCA_3950 => "3950"
  | .byCA_3962 => "3962"
  | .byCA_3964 => "3964"
  | .byCA_3966 => "3966"
  | .byCA_3967 => "3967"
  | .byCA_3969 => "3969"
  | .byCA_4116 => "4116"
  | .byCA_6451 => "6451"
  | .byCA_6454 => "6454"
  | .byCA_6457 => "6457"
  | .byCA_6594 => "6594"
  | .byCA_6811 => "6811"
  | .byCA_6813 => "6813"
  | .byCA_6826 => "6826"
  | .byCA_6831 => "6831"
  | .byCA_6832_6 => "6832.6"
  | .byCA_6067 => "6067"
  | .byCA_6070 => "6070"
  | .byCA_6152 => "6152"
  | .byCA_6154 => "6154"
  | .byCA_6156 => "6156"
  | .byCA_6162 => "6162"
  | .byCA_6172 => "6172"
  | .byCA_6051_6 => "6051.6"
  | .byCA_6201_6 => "6201.6"
  | .byCA_6206 => "6206"
  | .byCA_6249 => "6249"
  | .byCA_6007_5 => "6007.5"
  | .byCA_6008 => "6008"
  | .byCA_6009_1 => "6009.1"
  | .byCA_6041_1 => "6041.1"
  | .byCA_6042 => "6042"

def Code.words : Code → List String
  -- CA:6368.5@RTC6368.5.1963749
  | .byCA_6368_5 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this State of rail freight cars for use in interstate or foreign commerce."]
  -- CA:6368.7@RTC6368.7.198415103
  | .byCA_6368_7 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale and the storage, use, or other consumption of passenger transportation vehicles, including, but not limited to, rail passenger cars, locomotives, other rail vehicles, bus and van fleets, and ferryboats, sold or leased to the Department of Transportation by a person who received title to the property from the Department of Transportation pursuant to Article 4 (commencing with Section 14060) of Chapter 1 of Part 5 of Division 3 of Title 2 of the Government Code."]
  -- CA:6369.1@RTC6369.1.19721336
  | .byCA_6369_1 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale, and the storage, use or other consumption, in this state of hemodialysis products supplied to a patient on order of a licensed physician and surgeon pursuant to Section 4050.7 or 4227 of the Business and Professions Code and which constitute medicines as defined in Section 6369."]
  -- CA:6369.2@RTC6369.2.19926221
  | .byCA_6369_2 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of wheelchairs, crutches, canes, quad canes, white canes used by the legally blind, and walkers, and replacement parts for these devices, when sold to an individual for the personal use of that individual as directed by a physician."]
  -- CA:6369.5@RTC6369.5.198414501
  | .byCA_6369_5 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale, and the storage, use, or other consumption, in this state of any medical oxygen delivery system, including, but not limited to, liquid oxygen containers, high pressure cylinders, and regulators, when sold, leased, or rented to an individual for the personal use of that individual as directed by a physician."]
  -- CA:6374@RTC6374.1972877
  | .byCA_6374 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage use or other consumption in this state, of meals and food products for human consumption furnished or served to low-income elderly persons at or below cost by a nonprofit organization or governmental agency under a program funded by this state or the United States for such purposes."]
  -- CA:6375@RTC6375.198914471
  | .byCA_6375 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of, tangible personal property made, prepared, assembled, or manufactured by organizations formed and operated for charitable purposes qualifying for the exemption provided by Section 214 known as the “welfare exemption,” which are engaged in the relief of poverty and distress, and make the sales and donations as a matter of assistance to the purchasers and donees."]
  -- CA:6376.5@RTC6376.5.19806451
  | .byCA_6376_5 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of meals and food products for human consumption furnished to and consumed by persons 62 years of age or older residing in a condominium and who own equal shares in a common kitchen facility; provided, that the meals and food products are served to such persons on a regular basis."]
  -- CA:6379.5@RTC6379.5.198615151
  | .byCA_6379_5 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of catalogs, letters, circulars, brochures, and pamphlets consisting substantially of printed sales messages for goods and services printed to the special order of the purchaser and mailed or delivered by the seller, the seller’s agent, or a mailing house, acting as the agent for the purchaser, through the United States Postal Service or by common carrier to any other person at no cost to that person who becomes the owner thereof."]
  -- CA:6379@RTC6379.198630814
  | .byCA_6379 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of any used mobilehome, as defined in Section 18014 of the Health and Safety Code, which is subject to property tax pursuant to Part 13 (commencing with Section 5800) of Division 1, or any used floating home, defined and subject to tax pursuant to Section 229."]
  -- CA:18003@RTC18003.1959321
  | .byCA_18003 =>
    ["For the purpose of this chapter an estate or trust is considered a resident of the state which taxes the income of the estate or trust irrespective of whether the income is derived from sources within that state."]
  -- CA:18011@RTC18011.1957215
  | .byCA_18011 =>
    ["The credit against the taxes imposed by this part for net income taxes paid to another state shall not be allowed to any taxpayer or any class of taxpayers if the allowance of the credit will result in an invalid or illegal discrimination against another taxpayer or another class of taxpayers."]
  -- CA:17131.3@RTC17131.3.20101411
  | .byCA_17131_3 =>
    ["Any grant made in any taxable year by the Secretary of the Treasury under Section 1603 of the American Recovery and Reinvestment Tax Act of 2009 (Public Law 111-5) to a person that places in service specified energy property shall not be includable in the gross income or the alternative minimum taxable income of the taxpayer, but shall be taken into account in determining the basis of the property to which that grant relates, except that the basis of that property shall be reduced using rules prescribed under Section 50(c) of the Internal Revenue Code in the same manner as a credit allowed under Section 48(a) of the Internal Revenue Code, and adjusted in accordance with rules applied by the Secretary of the Treasury under Section 1603(f) of the American Recovery and Reinvestment Tax Act of 2009 (Public Law 111-5)."]
  -- CA:24303@RTC24303.20101464
  | .byCA_24303 =>
    ["Any grant made in any taxable year by the Secretary of the Treasury under Section 1603 of the American Recovery and Reinvestment Tax Act of 2009 (Public Law 111-5) to a person that places in service specified energy property shall not be includable in the gross income or the alternative minimum taxable income of the taxpayer, but shall be taken into account in determining the basis of the property to which that grant relates, except that the basis of that property shall be reduced using rules prescribed under Section 50(c) of the Internal Revenue Code in the same manner as a credit allowed under Section 48(a) of the Internal Revenue Code, and adjusted in accordance with rules applied by the Secretary of the Treasury under Section 1603(f) of the American Recovery and Reinvestment Tax Act of 2009 (Public Law 111-5)."]
  -- CA:17151.1@RTC17151.1.2026854
  | .byCA_17151_1 =>
    ["For taxable years beginning on or after January 1, 2026, Section 128 of the Internal Revenue Code, relating to employer contributions to 530A accounts, added by Section 70204(b)(1) of Public Law 119-21, shall apply."]
  -- CA:17151.2@RTC17151.2.2026855
  | .byCA_17151_2 =>
    ["For taxable years beginning on or after January 1, 2026, Section 139J of the Internal Revenue Code, relating to certain contributions to 530A accounts, added by Section 70204(c)(1) of Public Law 119-21, shall apply."]
  -- CA:17156.1@RTC17156.1.20262368
  | .byCA_17156_1 =>
    ["Section 139F of the Internal Revenue Code, relating to certain amounts received by wrongfully incarcerated individuals, shall apply."]
  -- CA:17016@RTC17016.1955939
  | .byCA_17016 =>
    ["Every individual who spends in the aggregate more than nine months of the taxable year within this State shall be presumed to be a resident. The presumption may be overcome by satisfactory evidence that the individual is in the State for a temporary or transitory purpose."]
  -- CA:17142@RTC17142.198814655
  | .byCA_17142 =>
    ["Sections 111(b) and 111(c) of the Internal Revenue Code, relating to credits and treatment of credit carryovers, shall be applicable with respect to credits allowable under this part."]
  -- CA:17952@RTC17952.200192020
  | .byCA_17952 =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, income of nonresidents from stocks, bonds, notes, or other intangible personal property is not income from sources within this state unless the property has acquired a business situs in this state, except that if a nonresident buys or sells such property in this state or places orders with brokers in this state to buy or sell such property so regularly, systematically, and continuously as to constitute doing business in this state, the profit or gain derived from such activity is income from sources within this state irrespective of the situs of the property."]
  -- CA:17953@RTC17953.200192022
  | .byCA_17953 =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, income of estates and trusts distributed or distributable to nonresident beneficiaries is income from sources within this state only if distributed or distributable out of income of the estate or trust derived from sources within this state. For the purposes of this section, the nonresident beneficiary shall be deemed to be the owner of intangible personal property from which the income of the estate or trust is derived."]
  -- CA:17936@RTC17936.199760410
  | .byCA_17936 =>
    ["A limited partnership shall not be subject to the taxes imposed by this chapter if the limited partnership did no business in this state during the taxable year and the taxable year was 15 days or less."]
  -- CA:17946@RTC17946.199695219
  | .byCA_17946 =>
    ["A limited liability company shall not be subject to the taxes and fees imposed by this chapter if the limited liability company did no business in this state during the taxable year and the taxable year was 15 days or less."]
  -- CA:17948.2@RTC17948.2.199695220
  | .byCA_17948_2 =>
    ["A registered limited liability partnership or foreign limited liability partnership shall not be subject to the taxes and fees imposed by this chapter if the registered limited liability partnership or foreign limited liability partnership did no business in this state during the taxable year and the taxable year was 15 days or less."]
  -- CA:19907@RTC19907.202523174
  | .byCA_19907 =>
    ["Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto, as enacted on the specified date for the applicable taxable year as defined in paragraph (1) of subdivision (a) of Section 17024.5."]
  -- CA:17954@RTC17954.200192023
  | .byCA_17954 =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, except as provided in Section 25141, gross income from sources within and without this state shall be allocated and apportioned under rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:6271@RTC6271.19652
  | .byCA_6271 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this chapter."]
  -- CA:6274@RTC6274.198215899
  | .byCA_6274 =>
    ["“Aircraft” means any contrivance designed for powered navigation in the air except a rocket or missile."]
  -- CA:6284@RTC6284.1982158911
  | .byCA_6284 =>
    ["If a person is engaged in the business of selling vehicles, mobilehomes, commercial coaches, vessels or aircraft he or she shall not be excused from the requirements of Article 2 (commencing with Section 6066) of Chapter 2 of this part, by reason of the exemptions provided in Sections 6282 and 6283."]
  -- CA:17743@RTC17743.198348859
  | .byCA_17743 =>
    ["Where the taxability of income under this chapter depends on the residence of the fiduciary and there are two or more fiduciaries for the trust, the income taxable under Section 17742 shall be apportioned according to the number of fiduciaries resident in this state pursuant to rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:17744@RTC17744.198348859
  | .byCA_17744 =>
    ["Where the taxability of income under this chapter depends on the residence of the beneficiary and there are two or more beneficiaries of the trust, the income taxable under Section 17742 shall be apportioned according to the number and interest of beneficiaries resident in this state pursuant to rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:17779@RTC17779.198348859
  | .byCA_17779 =>
    ["Sections 665 to 668, inclusive, of the Internal Revenue Code shall not apply to distributions described in subdivision (b) of Section 17745."]
  -- CA:19120@RTC19120.20034553
  | .byCA_19120 =>
    ["Any portion of any amount that has been erroneously refunded and that is recoverable by suit pursuant to Section 19411 shall bear interest at the adjusted annual rate established pursuant to Section 19521 from the date of the payment of the refund. Abatement of interest under this section is governed by subdivision (c) of Section 19104."]
  -- CA:19295.2@RTC19295.2.20227365
  | .byCA_19295_2 =>
    ["This article shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:19295@RTC19295.202173
  | .byCA_19295 =>
    ["This article shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:19178@RTC19178.19933126
  | .byCA_19178 =>
    ["A penalty shall be imposed for aiding and abetting understatement of tax liability. The penalty shall be determined in accordance with Section 6701 of the Internal Revenue Code."]
  -- CA:19542.3@RTC19542.3.200634718
  | .byCA_19542_3 =>
    ["Any person who willfully divulges or makes known software, as defined in paragraph (1) of subdivision (d) of Section 19504.5, to any person in violation of Section 19504.5 is punishable by imprisonment in a county jail for not more than one year, or in the state prison, at the discretion of the court, by a fine of not more than five thousand dollars ($5,000), or by both that fine and imprisonment, at the discretion of the court, together with the costs of investigation and prosecution."]
  -- CA:19706@RTC19706.199760544
  | .byCA_19706 =>
    ["Any person or any officer or employee of any corporation who, within the time required by or under the provisions of this part, willfully fails to file any return or to supply any information with intent to evade any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), or who, willfully and with like intent, makes, renders, signs, or verifies any false or fraudulent return or statement or supplies any false or fraudulent information, is punishable by imprisonment in the county jail not to exceed one year, or in the state prison, or by fine of not more than twenty thousand dollars ($20,000), or by both the fine and imprisonment, at the discretion of the court, together with the costs of investigation and prosecution."]
  -- US:7201
  | .byUS_7201 =>
    ["Any person who willfully attempts in any manner to evade or defeat any tax imposed by this title or the payment thereof shall, in addition to other penalties provided by law, be guilty of a felony and, upon conviction thereof, shall be fined not more than $100,000 ($500,000 in the case of a corporation), or imprisoned not more than 5 years, or both, together with the costs of prosecution."]
  -- US:7203
  | .byUS_7203 =>
    ["Any person required under this title to pay any estimated tax or tax, or required by this title or by regulations made under authority thereof to make a return, keep any records, or supply any information, who willfully fails to pay such estimated tax or tax, make such return, keep such records, or supply such information, at the time or times required by law or regulations, shall, in addition to other penalties provided by law, be guilty of a misdemeanor and, upon conviction thereof, shall be fined not more than $25,000 ($100,000 in the case of a corporation), or imprisoned not more than 1 year, or both, together with the costs of prosecution. In the case of any person with respect to whom there is a failure to pay any estimated tax, this section shall not apply to such person with respect to such failure if there is no addition to tax under section 6654 or 6655 with respect to such failure. In the case of a willful violation of any provision of section 6050I, the first sentence of this section shall be applied by substituting “felony” for “misdemeanor” and “5 years” for “1 year”."]
  -- US:7483
  | .byUS_7483 =>
    ["Review of a decision of the Tax Court shall be obtained by filing a notice of appeal with the clerk of the Tax Court within 90 days after the decision of the Tax Court is entered. If a timely notice of appeal is filed by one party, any other party may take an appeal by filing a notice of appeal within 120 days after the decision of the Tax Court is entered."]
  -- US:7486
  | .byUS_7486 =>
    ["In cases where assessment or collection has not been stayed by the filing of a bond, then if the amount of the deficiency determined by the Tax Court is disallowed in whole or in part by the court of review, the amount so disallowed shall be credited or refunded to the taxpayer, without the making of claim therefor, or, if collection has not been made, shall be abated."]
  -- US:6407
  | .byUS_6407 =>
    ["The date on which the Secretary first authorizes the scheduling of an overassessment in respect of any internal revenue tax shall be considered as the date of allowance of refund or credit in respect of such tax."]
  -- CA:4656.5@RTC4656.5.1986142025
  | .byCA_4656_5 =>
    ["All redemption fees collected for property tax-defaulted prior to January 1, 1984, shall be distributed 50 percent to the State of California for deposit in the General Fund and 50 percent to the county that is the situs of the tax-defaulted property for deposit in its general fund. Redemption fees collected for property tax defaulted on and after January 1, 1984, shall be distributed five dollars ($5) to the State of California for deposit in the General Fund and ten dollars ($10) to the county that is the situs of the tax-defaulted property for deposit in its general fund."]
  -- CA:2504@RTC2504.20073403
  | .byCA_2504 =>
    ["As used in this division, “negotiable paper” means checks, drafts, and money orders."]
  -- CA:2611.4@RTC2611.4.199252315
  | .byCA_2611_4 =>
    ["Any county department, officer or employee may refrain from collecting any tax, assessment, penalty or cost, license fees or money owing to the county where the amount to be collected is twenty dollars ($20) or less. Nothing in this section shall be construed as releasing any person from the payment of any tax, assessment, penalty or cost, license fee or any other money which is due and owing to the county."]
  -- CA:2635.5@RTC2635.5.20121611
  | .byCA_2635_5 =>
    ["Notwithstanding any other law, the tax collector may apply any refund due a taxpayer, or the taxpayer’s agent, to any delinquent taxes due for the same property for which the same taxpayer, or his or her agent, is liable."]
  -- CA:2635@RTC2635.20192583
  | .byCA_2635 =>
    ["When the amount of taxes paid exceeds the amount due by more than twenty dollars ($20), the tax collector shall send notice of the overpayment to the taxpayer. The notice shall be mailed to the taxpayer’s last known address and shall state the amount of overpayment and that a refund claim may be filed pursuant to Chapter 5 (commencing with Section 5096) of Part 9."]
  -- CA:2927@RTC2927.1961489
  | .byCA_2927 =>
    ["The collector of taxes on unsecured property shall prepare a delinquent roll or abstract list of unpaid items from the unsecured roll."]
  -- CA:2955@RTC2955.1982517362
  | .byCA_2955 =>
    ["If the assessee prevails in the special proceeding for a writ under Section 2954, the assessee is entitled to recover from the county all costs, including attorney’s fees, incurred by virtue of the seizure and subsequent actions, and the tax collector shall bear the costs of seizure and any fees and expenses of keeping the seized property. If, however, subsequent to the date the taxes in question become delinquent, the taxes are not paid in full and it becomes necessary for the tax collector to seize property of the assessee in payment of the taxes or to commence an action against the assessee for recovery of the taxes, in addition to all taxes and delinquent penalties, the assessee shall reimburse the county for all costs incurred at the time of the original seizure and all other costs charged to the tax collector or the county as a result of the original seizure and any subsequent actions."]
  -- CA:214.3@RTC214.3.19874985
  | .byCA_214_3 =>
    ["In the event that any property described in paragraph (6) of subdivision (a) of Section 214 shall have been used solely for charitable or hospital purposes for a minimum period of 30 years, the “welfare exemption” granted by Section 214 shall extend to such property irrespective of any reversionary provisions in the title of the property respecting liquidation, dissolution or abandonment, if the ownership, operation, use and dedication of the property are otherwise within the purview of Section 214."]
  -- CA:747@RTC747.1976877
  | .byCA_747 =>
    ["A petition for correction of an allocated assessment shall be in writing and state the specific grounds upon which it is claimed a correction or adjustment in the allocation is founded. The value of the total unitary property of an assessee may not be brought into issue in a petition for correction of an allocated assessment."]
  -- CA:1367@RTC1367.1979242
  | .byCA_1367 =>
    ["Every county assessor shall ascertain the total assessed value of homes receiving the homeowners’ property tax exemption described in Section 218 and shall report to the board during each fiscal year, commencing with the 1979–80 fiscal year, the total valuation of properties receiving such exemption each year."]
  -- CA:414@RTC414.1970973
  | .byCA_414 =>
    ["Upon request of the assessor of the county in which an implement of husbandry is located, the owner shall file with him a statement setting forth the make, model and year of manufacture of the implement."]
  -- CA:4841@RTC4841.1939154
  | .byCA_4841 =>
    ["If any error or defect has been carried into any publication, the publication may be republished as amended, or notice of the correction may be given in a supplementary publication."]
  -- CA:4988@RTC4988.1939154
  | .byCA_4988 =>
    ["Where real property is assessed by the assessors of two or more counties for the same year the owner may file an action in the superior court of one of these counties against the conflicting claimants, discharge the obligation by paying the largest amount of taxes levied on the property by any of the counties into court, and compel the counties to interplead and litigate their several claims among themselves under section 386 of the Code of Civil Procedure."]
  -- CA:5073@RTC5073.1955476
  | .byCA_5073 =>
    ["The board of supervisors shall report the cancellation of the liens to the State Lands Commission and to the county auditor."]
  -- CA:5086.1@RTC5086.1.19856503
  | .byCA_5086_1 =>
    ["The auditor shall cancel taxes on the date of apportionment provided in the notice required by Section 5082.1."]
  -- US:5275
  | .byUS_5275 =>
    ["Every person procuring or using distilled spirits withdrawn under section 5214(a)(2) or (3), or procuring, dealing in, or using specially denatured distilled spirits, or recovering specially denatured or completely denatured distilled spirits, shall keep such records and file such reports of the receipt and use of distilled spirits withdrawn free of tax, of the receipt, disposition, use, and recovery of denatured distilled spirits, the manufacture and disposition of articles, and such other information as the Secretary may be regulations require. The Secretary may require any person reprocessing, bottling or repackaging articles, or dealing in completely denatured distilled spirits or articles, to keep such records, submit such reports, and comply with such other requirements as he may by regulations prescribe. Records required to be kept under this section and a copy of all reports required to be filed shall be preserved as regulations shall prescribe and shall be kept available for inspection by any internal revenue officer during business hours. Such officer may also inspect and take samples of distilled spirits, denatured distilled spirits, or articles (including any substances for use in the manufacture thereof), to which such records or reports relate."]
  -- US:5111
  | .byUS_5111 =>
    ["Any person using distilled spirits on which the tax has been determined, in the manufacture or production of medicines, medicinal preparations, food products, flavors, flavoring extracts, or perfume, which are unfit for beverage purposes shall be eligible for drawback at the time when such distilled spirits are used in the manufacture of such products as provided for in this subpart."]
  -- CA:30176.2@RTC30176.2.20014264
  | .byCA_30176_2 =>
    ["The board shall, pursuant to regulations prescribed by it, refund or credit to a distributor the tax imposed on tobacco products pursuant to Article 2 (commencing with Section 30121) and Article 3 (commencing with Section 30131) of Chapter 2 that is paid on the distribution of tobacco products that were returned by a customer, when the distributor refunds the entire amount the customer paid for the tobacco products either in cash or credit. For purposes of this section, refund or credit of the entire amount shall be deemed to be given when the purchase price, less rehandling and restocking costs, is refunded or credited to the customer. The amount withheld for rehandling and restocking costs may be a percentage of the sales price determined by the average cost of rehandling and restocking returned merchandise during the previous accounting cycle."]
  -- CA:30178.2@RTC30178.2.20014266
  | .byCA_30178_2 =>
    ["In lieu of the refund of the tax on tobacco products pursuant to Section 30176.1 or Section 30176.2, a distributor eligible for that refund may elect to claim a credit against taxes imposed pursuant to this part equal to the amount which would have been refunded if a claim had been made pursuant to Section 30176.1 or Section 30176.2."]
  -- CA:30003@RTC30003.19591040
  | .byCA_30003 =>
    ["“Cigarette” means any roll for smoking, made wholly or in part of tobacco, irrespective of size or shape and irrespective of whether the tobacco is flavored, adulterated or mixed with any other ingredient, where such roll has a wrapper or cover made of paper or any other material, except where such wrapper is wholly or in the greater part made of tobacco and such roll weighs over three pounds per thousand."]
  -- CA:30101@RTC30101.1994146210
  | .byCA_30101 =>
    ["Every distributor shall pay a tax upon his or her distributions of cigarettes at the rate of one and one-half mills ($0.0015) for the distribution after 4:00 a.m. on July 1, 1959, of each cigarette until 12:01 a.m. on August 1, 1967, at the rate of three and one-half mills ($0.0035) for the distribution of each cigarette on and after August 1, 1967, until 12:01 a.m. on October 1, 1967, at the rate of five mills ($0.005) on and after 12:01 a.m. on October 1, 1967, until 12:01 a.m. on January 1, 1994, and at the rate of six mills ($0.006) on and after 12:01 a.m. on January 1, 1994."]
  -- CA:31003@RTC31003.20214893
  | .byCA_31003 =>
    ["For each retail sale of an electronic cigarette, a retailer shall provide a purchaser with a receipt or other document that sets out and separately identifies the “California Electronic Cigarette Excise Tax” and the amount paid by the purchaser."]
  -- CA:44005@RTC44005.2021432159
  | .byCA_44005 =>
    ["Except as authorized in Section 44006, the fee imposed on owners or operators of vessels pursuant to Section 71215 of the Public Resources Code is due and payable to the department 30 days from the date of assessment by the department or the department’s agent."]
  -- CA:55363@RTC55363.201115594
  | .byCA_55363 =>
    ["Any person who willfully evades or attempts in any manner to evade or defeat the payment of the fee imposed by this part is guilty of a felony punishable by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code for 16 months, two, or three years and a fine of not more than five thousand dollars ($5,000)."]
  -- CA:50108.1@RTC50108.1.199563972
  | .byCA_50108_1 =>
    ["Every person who is an owner of an underground storage tank for which a permit is required pursuant to Section 25284 of the Health and Safety Code containing petroleum shall register with the board on forms provided by the board."]
  -- CA:3802@RTC3802.198531638
  | .byCA_3802 =>
    ["The agreement shall become effective no sooner than 5:01 p.m. on the 21st day after the first publication of the notice of agreement."]
  -- CA:3950@RTC3950.198531641
  | .byCA_3950 =>
    ["Whenever tax-defaulted property has been purchased at tax sale, including purchases made under Chapter 8 (commencing with Section 3771), and all subsequent taxes levied and payable have been paid, the purchaser, or any person claiming through the purchaser, may bring an action to determine adverse claims to or clouds upon that property. The complaint shall be verified and shall aver the matters above enumerated."]
  -- CA:3962@RTC3962.1943897
  | .byCA_3962 =>
    ["No decree quieting title or establishing the rights of any of the defendants as to the property shall be granted on default of the defendant, unless the court requires proof of the facts alleged."]
  -- CA:3964@RTC3964.19451126
  | .byCA_3964 =>
    ["If the court determines that any of the defendants have any right, title, interest, lien or estate in or to the parcel of property involved, the court shall render its decree establishing these rights and may order the sale of the property or the partition thereof."]
  -- CA:3966@RTC3966.1943897
  | .byCA_3966 =>
    ["If the right, title, interest, lien or estate of a known or unknown defendant established by the decree of the court, is based upon a special assessment or arises from a special assessment, the decree establishing such rights shall direct the treasurer to cancel the special assessments on his records."]
  -- CA:3967@RTC3967.1943897
  | .byCA_3967 =>
    ["If the court determines that none of the defendants have any right, title, interest, lien or estate in the property, the court shall render its final decree quieting the plantiff’s title under the tax deed and, if any of the defendants claims to be the owner of or have an interest in a special assessment, which special assessment the court determines to be invalid or inferior to plaintiff’s title, the decree shall direct that the treasurer cancel the assessment on his records."]
  -- CA:3969@RTC3969.1943897
  | .byCA_3969 =>
    ["After the judgment has become final, a certified copy thereof shall be delivered to the treasurer. Upon receipt of the copy, he shall cause to be canceled the special assessments described in the decree. The treasurer shall, upon his records, mark the special assessment as follows: “Canceled by judgment of court, superior court case number (here give number).”"]
  -- CA:4116@RTC4116.1978430
  | .byCA_4116 =>
    ["Any redemption deficiency on account of which the notice or bill required by Section 4114 is not mailed within 4 years after the date of the original insufficient payment shall not be collectible and shall, on order of the board of supervisors and with the written consent of the county legal advisor, be cancelled."]
  -- CA:6451@RTC6451.1947567
  | .byCA_6451 =>
    ["The taxes imposed by this part are due and payable to the board quarterly on or before the last day of the month next succeeding each quarterly period."]
  -- CA:6454@RTC6454.19998652
  | .byCA_6454 =>
    ["Except as provided in Sections 6479.3 and 6479.31, a person required to file the return shall deliver the return together with a remittance of the amount of the tax due to the office of the board."]
  -- CA:6457@RTC6457.19652
  | .byCA_6457 =>
    ["Section 6453 shall not be applicable with respect to a lease of tangible personal property, but the lessor shall report the rentals paid by the lessee during the preceding reporting period; a lessee shall report the rentals payable in the preceding reporting period upon which tax has not been paid to his lessor required to collect the tax. The return shall also show the amount of the taxes for the period covered by the return and such other information as the board deems necessary for the proper administration of this part."]
  -- CA:6594@RTC6594.1981714403
  | .byCA_6594 =>
    ["Notwithstanding any other provision of this part, no interest or penalties shall be assessed against any person for failure to make payments of any taxes on leases of personal property to the United States government while the board is enjoined from collecting such taxes by order of the United States District Court for the Central District of California in the case of United States of America v. California State Board of Equalization, No. CV 79-03359-R, provided that payment of any applicable taxes is made within 60 days after the board is no longer enjoined from collecting such taxes."]
  -- CA:6811@RTC6811.1963613
  | .byCA_6811 =>
    ["If any person liable for any amount under this part sells out his business or stock of goods or quits the business, his successors or assigns shall withhold sufficient of the purchase price to cover such amount until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:6813@RTC6813.1978827
  | .byCA_6813 =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board. Such security is not subject to the limitations contained in Section 6701."]
  -- CA:6826@RTC6826.194136
  | .byCA_6826 =>
    ["The board shall report to the Controller the amount of collections under this part, and he shall keep a record thereof."]
  -- CA:6831@RTC6831.199610034.5
  | .byCA_6831 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for a seller’s permit, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:6832.6@RTC6832.6.200010524
  | .byCA_6832_6 =>
    ["In the case of liability for use tax arising from the board’s auxiliary collection provisions pursuant to Article 3 (commencing with Section 6291) of Chapter 3.5, or use tax liability arising from purchases described in Section 6405, the board shall provide notice to purchasers in simple and nontechnical language of its authorization under Section 6832 to enter into an agreement to accept the payment of use tax in installments. The notice shall be mailed to purchasers concurrently with the mailing of the return, notice of determination, or notice of redetermination."]
  -- CA:6067@RTC6067.2006538614
  | .byCA_6067 =>
    ["After compliance with Sections 6066 and 6701 by the applicant, and after giving the applicant the notice required by Section 6066.5, the board shall grant and issue to each applicant a separate permit for each place of business within the state. A permit is not assignable and is valid only for the person in whose name it is issued and for the transaction of business at the place designated therein. It shall at all times be conspicuously displayed at the place for which issued."]
  -- CA:6070@RTC6070.19665
  | .byCA_6070 =>
    ["Whenever any person fails to comply with any provision of this part relating to the sales tax or any rule or regulation of the board relating to the sales tax prescribed and adopted under this part, the board upon hearing, after giving the person 10 days’ notice in writing specifying the time and place of hearing and requiring him to show cause why his permit or permits should not be revoked, may revoke or suspend any one or more of the permits held by the person. The board shall give to the person written notice of the suspension or revocation of any of his permits. The notices herein required may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination. The board shall not issue a new permit after the revocation of a permit unless it is satisfied that the former holder of the permit will comply with the provisions of this part relating to the sales tax and the regulations of the board."]
  -- CA:6152@RTC6152.20107257
  | .byCA_6152 =>
    ["For the efficient administration of this article and the collection of tax from providers, a seller shall register with the board, collect the tax from the provider, and report and pay the tax to the board."]
  -- CA:6154@RTC6154.20107257
  | .byCA_6154 =>
    ["For the efficient administration of this article and the collection of tax from providers, Article 1.1 (commencing with Section 6470) of Chapter 5, pertaining to prepayment of taxes, shall not apply to sellers until no later than three months after the date that federal approval is obtained pursuant to subdivision (c) of Section 12306.6 of the Welfare and Institutions Code."]
  -- CA:6156@RTC6156.20107257
  | .byCA_6156 =>
    ["A seller shall file with the board an application pursuant to Section 6066, which shall state that the applicant will actively engage in arranging for the retail sale of support services."]
  -- CA:6162@RTC6162.20107257
  | .byCA_6162 =>
    ["For purposes of Section 6486, a seller is a retailer."]
  -- CA:6172@RTC6172.20107257
  | .byCA_6172 =>
    ["This article shall remain in effect only until the January 1 following the date the tax extended by this article becomes inoperative pursuant to subdivision (b) of Section 6170, and as of that date is repealed."]
  -- CA:6051.6@RTC6051.6.2003134
  | .byCA_6051_6 =>
    ["There are exempted from the taxes imposed by Section 6051.5 the gross receipts derived from the sale of tangible personal property, other than fuel or petroleum products, to operators of aircraft to be used or consumed principally outside the county in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government."]
  -- CA:6201.6@RTC6201.6.2003136
  | .byCA_6201_6 =>
    ["There are exempted from the taxes imposed by Section 6201.5 the storage, use, or other consumption in this state of tangible personal property, other than fuel or petroleum products, by operators of aircraft to be used or consumed principally outside the county in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government."]
  -- CA:6206@RTC6206.194136
  | .byCA_6206 =>
    ["The tax required to be collected by the retailer from the purchaser shall be displayed separately from the list price, the price advertised in the premises, the marked price, or other price on the sales check or other proof of sales."]
  -- CA:6249@RTC6249.19631858
  | .byCA_6249 =>
    ["A member of the armed services on active duty who purchases a vehicle prior to the effective date of his discharge shall not be subject to the presumption established by Section 6248. He shall not be deemed to have purchased the vehicle for storage, use or other consumption in this State unless at the time of purchase he intended to use it in this State, such intent resulting from his own determination, rather than from official orders received as a member of the armed services transferring him to this State."]
  -- CA:6007.5@RTC6007.5.1955795
  | .byCA_6007_5 =>
    ["A sale of tangible personal property to a contractor or subcontractor for use in the performance of contracts with the United States for the construction of improvements on or to real property in this State is a retail sale. The gross receipts from such a sale or the sales price of property so sold shall be included in the measure of the taxes imposed by this part."]
  -- CA:6008@RTC6008.194136
  | .byCA_6008 =>
    ["“Storage” includes any keeping or retention in this State for any purpose except sale in the regular course of business or subsequent use solely outside this State of tangible personal property purchased from a retailer."]
  -- CA:6009.1@RTC6009.1.19805461
  | .byCA_6009_1 =>
    ["“Storage” and “use” do not include the keeping, retaining or exercising any right or power over tangible personal property for the purpose of subsequently transporting it outside the state for use thereafter solely outside the state, or for the purpose of being processed, fabricated, or manufactured into, attached to or incorporated into, other tangible personal property to be transported outside the state and thereafter used solely outside the state."]
  -- CA:6041.1@RTC6041.1.2019342
  | .byCA_6041_1 =>
    ["Newspapers, internet websites, and other entities that advertise tangible personal property for sale, refer purchasers to the seller by telephone, internet link, or other similar means to complete the sale, and do not participate further in the sale are not facilitating a sale under this chapter."]
  -- CA:6042@RTC6042.20214213
  | .byCA_6042 =>
    ["A marketplace facilitator shall be considered the seller, retailer, and dealer for each sale facilitated through its marketplace for purposes of determining whether the marketplace facilitator is required to register with the department under Chapter 2 (commencing with Section 6051), Chapter 3 (commencing with Section 6201), or under any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001), in addition to each sale for which the marketplace facilitator is the seller, retailer, dealer, or any combination of the three, under Chapter 1 (commencing with Section 6001), or any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001)."]
end TaxLaw.SingleDecisionsSpecificOtherStateFromCA_6368_5Law
