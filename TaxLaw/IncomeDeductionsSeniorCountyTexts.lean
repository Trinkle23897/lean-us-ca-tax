import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.IncomeDeductionsSeniorCountyLaw
open Lean

inductive Code where
  | secCA_20802_RTC20802_20113693
  | secCA_20803_RTC20803_20113693
  | secCA_20804_RTC20804_20113693
  | secCA_20808_RTC20808_20113693
  | secCA_20811_RTC20811_20113693
  | secCA_20812_RTC20812_20113693
  | secCA_20813_RTC20813_20113693
  | secCA_20814_RTC20814_20113693
  | secCA_20815_RTC20815_20113693
  | secCA_20816_RTC20816_20113693
  | secCA_20817_RTC20817_20113693
  | secCA_20821_RTC20821_20113693
  | secCA_20823_RTC20823_20113693
  | secCA_22000_RTC22000_20262329
  | secCA_7280_RTC7280_20049361_5
  | secCA_7281_RTC7281_19711
  | secCA_7280_5_RTC7280_5_19876653
  | secCA_7283_5_RTC7283_5_20049362
  | secCA_7284_RTC7284_19904666
  | secCA_7284_1_RTC7284_1_19966922
  | secCA_7284_3_RTC7284_3_20122133
  | secCA_7284_5_RTC7284_5_20192381
  | secCA_7284_6_RTC7284_6_2021615413
  | secCA_7284_7_RTC7284_7_2021615414
  | secCA_7284_9_RTC7284_9_2018611
  | secCA_7284_12_RTC7284_12_2018611
  | secCA_7284_15_RTC7284_15_2018611
  | secCA_7284_10_RTC7284_10_2021615415
  | secCA_7284_10_RTC7284_10_2021615416
  | secCA_7287_RTC7287_199014111
  | secCA_7287_2_RTC7287_2_199014111
  | secCA_7287_6_RTC7287_6_199014111
  | secCA_7287_10_RTC7287_10_199014111
  | secCA_7288_1_RTC7288_1_199110242
  | secCA_7288_2_RTC7288_2_199110242
  | secCA_7288_3_RTC7288_3_20012517
  | secCA_7288_4_RTC7288_4_199110242
  | secCA_7288_6_RTC7288_6_199110242
  | secCA_7202_RTC7202_200324_16
  | secCA_7203_1_RTC7203_1_200461010
  | secCA_7203_RTC7203_200324_18
  | secCA_7205_1_RTC7205_1_200277542
  | secCA_7204_03_RTC7204_03_20053911
  | secCA_7213_RTC7213_20248421
  | secCA_7231_RTC7231_19976526
  | secCA_7232_RTC7232_2007661
  | secCA_7234_RTC7234_1996104248
  | secCA_7235_RTC7235_20135002
  | secCA_7236_RTC7236_20135004
  | secCA_7204_2_RTC7204_2_19928025
  | secCA_253_5_RTC253_5_19741107
  | secCA_255_RTC255_19979413
  | secCA_255_2_RTC255_2_19916464
  | secCA_255_1_RTC255_1_1971147
  | secCA_275_RTC275_19979417
  | secCA_256_RTC256_1976681
  | secCA_256_5_RTC256_5_1966147
  | secCA_256_6_RTC256_6_20036044
  | secCA_257_RTC257_20022143
  | secCA_257_1_RTC257_1_19833123
  | secCA_258_RTC258_1963244
  | secCA_259_10_RTC259_10_1974186
  | secCA_256_7_RTC256_7_20036045
  | secCA_282_RTC282_1967148
  | secCA_285_RTC285_199549912
  | secCA_287_RTC287_20255494
  | secCA_327_RTC327_2023131204
  | secCA_252_RTC252_1969143
  | secCA_277_RTC277_20214301
  | secCA_273_5_RTC273_5_19979416
  | secCA_276_RTC276_2010328211
  | secCA_276_1_RTC276_1_20101501
  | secCA_276_2_RTC276_2_20113519
  | secCA_276_3_RTC276_3_200277524
  | secCA_279_RTC279_20112022
  | secCA_279_5_RTC279_5_198041110
  | secCA_230_RTC230_20006012
  | secCA_231_RTC231_200347112
  | secCA_232_RTC232_19741405
  | secCA_236_RTC236_198812961
  | secCA_236_5_RTC236_5_20016091
  | secCA_251_RTC251_198812714
  | secCA_241_RTC241_20011611
  | secCA_242_RTC242_202480119
  | secCA_254_5_RTC254_5_20183756
  | secCA_254_6_RTC254_6_20183757
  | secCA_261_RTC261_198467816
  | secCA_270_RTC270_200277517
  | secCA_272_RTC272_200347112_5
  | secCA_271_RTC271_2025723
  | secCA_271_RTC271_20033162
  | secCA_271_5_RTC271_5_2025724
  | secCA_271_5_RTC271_5_20113518
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .secCA_20802_RTC20802_20113693 => "CA:20802@RTC20802.20113693"
  | .secCA_20803_RTC20803_20113693 => "CA:20803@RTC20803.20113693"
  | .secCA_20804_RTC20804_20113693 => "CA:20804@RTC20804.20113693"
  | .secCA_20808_RTC20808_20113693 => "CA:20808@RTC20808.20113693"
  | .secCA_20811_RTC20811_20113693 => "CA:20811@RTC20811.20113693"
  | .secCA_20812_RTC20812_20113693 => "CA:20812@RTC20812.20113693"
  | .secCA_20813_RTC20813_20113693 => "CA:20813@RTC20813.20113693"
  | .secCA_20814_RTC20814_20113693 => "CA:20814@RTC20814.20113693"
  | .secCA_20815_RTC20815_20113693 => "CA:20815@RTC20815.20113693"
  | .secCA_20816_RTC20816_20113693 => "CA:20816@RTC20816.20113693"
  | .secCA_20817_RTC20817_20113693 => "CA:20817@RTC20817.20113693"
  | .secCA_20821_RTC20821_20113693 => "CA:20821@RTC20821.20113693"
  | .secCA_20823_RTC20823_20113693 => "CA:20823@RTC20823.20113693"
  | .secCA_22000_RTC22000_20262329 => "CA:22000@RTC22000.20262329"
  | .secCA_7280_RTC7280_20049361_5 => "CA:7280@RTC7280.20049361.5"
  | .secCA_7281_RTC7281_19711 => "CA:7281@RTC7281.19711"
  | .secCA_7280_5_RTC7280_5_19876653 => "CA:7280.5@RTC7280.5.19876653"
  | .secCA_7283_5_RTC7283_5_20049362 => "CA:7283.5@RTC7283.5.20049362"
  | .secCA_7284_RTC7284_19904666 => "CA:7284@RTC7284.19904666"
  | .secCA_7284_1_RTC7284_1_19966922 => "CA:7284.1@RTC7284.1.19966922"
  | .secCA_7284_3_RTC7284_3_20122133 => "CA:7284.3@RTC7284.3.20122133"
  | .secCA_7284_5_RTC7284_5_20192381 => "CA:7284.5@RTC7284.5.20192381"
  | .secCA_7284_6_RTC7284_6_2021615413 => "CA:7284.6@RTC7284.6.2021615413"
  | .secCA_7284_7_RTC7284_7_2021615414 => "CA:7284.7@RTC7284.7.2021615414"
  | .secCA_7284_9_RTC7284_9_2018611 => "CA:7284.9@RTC7284.9.2018611"
  | .secCA_7284_12_RTC7284_12_2018611 => "CA:7284.12@RTC7284.12.2018611"
  | .secCA_7284_15_RTC7284_15_2018611 => "CA:7284.15@RTC7284.15.2018611"
  | .secCA_7284_10_RTC7284_10_2021615415 => "CA:7284.10@RTC7284.10.2021615415"
  | .secCA_7284_10_RTC7284_10_2021615416 => "CA:7284.10@RTC7284.10.2021615416"
  | .secCA_7287_RTC7287_199014111 => "CA:7287@RTC7287.199014111"
  | .secCA_7287_2_RTC7287_2_199014111 => "CA:7287.2@RTC7287.2.199014111"
  | .secCA_7287_6_RTC7287_6_199014111 => "CA:7287.6@RTC7287.6.199014111"
  | .secCA_7287_10_RTC7287_10_199014111 => "CA:7287.10@RTC7287.10.199014111"
  | .secCA_7288_1_RTC7288_1_199110242 => "CA:7288.1@RTC7288.1.199110242"
  | .secCA_7288_2_RTC7288_2_199110242 => "CA:7288.2@RTC7288.2.199110242"
  | .secCA_7288_3_RTC7288_3_20012517 => "CA:7288.3@RTC7288.3.20012517"
  | .secCA_7288_4_RTC7288_4_199110242 => "CA:7288.4@RTC7288.4.199110242"
  | .secCA_7288_6_RTC7288_6_199110242 => "CA:7288.6@RTC7288.6.199110242"
  | .secCA_7202_RTC7202_200324_16 => "CA:7202@RTC7202.200324.16"
  | .secCA_7203_1_RTC7203_1_200461010 => "CA:7203.1@RTC7203.1.200461010"
  | .secCA_7203_RTC7203_200324_18 => "CA:7203@RTC7203.200324.18"
  | .secCA_7205_1_RTC7205_1_200277542 => "CA:7205.1@RTC7205.1.200277542"
  | .secCA_7204_03_RTC7204_03_20053911 => "CA:7204.03@RTC7204.03.20053911"
  | .secCA_7213_RTC7213_20248421 => "CA:7213@RTC7213.20248421"
  | .secCA_7231_RTC7231_19976526 => "CA:7231@RTC7231.19976526"
  | .secCA_7232_RTC7232_2007661 => "CA:7232@RTC7232.2007661"
  | .secCA_7234_RTC7234_1996104248 => "CA:7234@RTC7234.1996104248"
  | .secCA_7235_RTC7235_20135002 => "CA:7235@RTC7235.20135002"
  | .secCA_7236_RTC7236_20135004 => "CA:7236@RTC7236.20135004"
  | .secCA_7204_2_RTC7204_2_19928025 => "CA:7204.2@RTC7204.2.19928025"
  | .secCA_253_5_RTC253_5_19741107 => "CA:253.5@RTC253.5.19741107"
  | .secCA_255_RTC255_19979413 => "CA:255@RTC255.19979413"
  | .secCA_255_2_RTC255_2_19916464 => "CA:255.2@RTC255.2.19916464"
  | .secCA_255_1_RTC255_1_1971147 => "CA:255.1@RTC255.1.1971147"
  | .secCA_275_RTC275_19979417 => "CA:275@RTC275.19979417"
  | .secCA_256_RTC256_1976681 => "CA:256@RTC256.1976681"
  | .secCA_256_5_RTC256_5_1966147 => "CA:256.5@RTC256.5.1966147"
  | .secCA_256_6_RTC256_6_20036044 => "CA:256.6@RTC256.6.20036044"
  | .secCA_257_RTC257_20022143 => "CA:257@RTC257.20022143"
  | .secCA_257_1_RTC257_1_19833123 => "CA:257.1@RTC257.1.19833123"
  | .secCA_258_RTC258_1963244 => "CA:258@RTC258.1963244"
  | .secCA_259_10_RTC259_10_1974186 => "CA:259.10@RTC259.10.1974186"
  | .secCA_256_7_RTC256_7_20036045 => "CA:256.7@RTC256.7.20036045"
  | .secCA_282_RTC282_1967148 => "CA:282@RTC282.1967148"
  | .secCA_285_RTC285_199549912 => "CA:285@RTC285.199549912"
  | .secCA_287_RTC287_20255494 => "CA:287@RTC287.20255494"
  | .secCA_327_RTC327_2023131204 => "CA:327@RTC327.2023131204"
  | .secCA_252_RTC252_1969143 => "CA:252@RTC252.1969143"
  | .secCA_277_RTC277_20214301 => "CA:277@RTC277.20214301"
  | .secCA_273_5_RTC273_5_19979416 => "CA:273.5@RTC273.5.19979416"
  | .secCA_276_RTC276_2010328211 => "CA:276@RTC276.2010328211"
  | .secCA_276_1_RTC276_1_20101501 => "CA:276.1@RTC276.1.20101501"
  | .secCA_276_2_RTC276_2_20113519 => "CA:276.2@RTC276.2.20113519"
  | .secCA_276_3_RTC276_3_200277524 => "CA:276.3@RTC276.3.200277524"
  | .secCA_279_RTC279_20112022 => "CA:279@RTC279.20112022"
  | .secCA_279_5_RTC279_5_198041110 => "CA:279.5@RTC279.5.198041110"
  | .secCA_230_RTC230_20006012 => "CA:230@RTC230.20006012"
  | .secCA_231_RTC231_200347112 => "CA:231@RTC231.200347112"
  | .secCA_232_RTC232_19741405 => "CA:232@RTC232.19741405"
  | .secCA_236_RTC236_198812961 => "CA:236@RTC236.198812961"
  | .secCA_236_5_RTC236_5_20016091 => "CA:236.5@RTC236.5.20016091"
  | .secCA_251_RTC251_198812714 => "CA:251@RTC251.198812714"
  | .secCA_241_RTC241_20011611 => "CA:241@RTC241.20011611"
  | .secCA_242_RTC242_202480119 => "CA:242@RTC242.202480119"
  | .secCA_254_5_RTC254_5_20183756 => "CA:254.5@RTC254.5.20183756"
  | .secCA_254_6_RTC254_6_20183757 => "CA:254.6@RTC254.6.20183757"
  | .secCA_261_RTC261_198467816 => "CA:261@RTC261.198467816"
  | .secCA_270_RTC270_200277517 => "CA:270@RTC270.200277517"
  | .secCA_272_RTC272_200347112_5 => "CA:272@RTC272.200347112.5"
  | .secCA_271_RTC271_2025723 => "CA:271@RTC271.2025723"
  | .secCA_271_RTC271_20033162 => "CA:271@RTC271.20033162"
  | .secCA_271_5_RTC271_5_2025724 => "CA:271.5@RTC271.5.2025724"
  | .secCA_271_5_RTC271_5_20113518 => "CA:271.5@RTC271.5.20113518"

def Code.words : Code → List String
  -- CA:20802@RTC20802.20113693
  | .secCA_20802_RTC20802_20113693 =>
    ["(a) “Claimant” means an owner of a residential dwelling, as defined in Section 20808, who applies to a participating county for deferment of property taxes pursuant to this chapter and meets all of the following requirements:",
    "(1) Has an annual household income, as defined in subdivision (a) of Section 20803, that does not exceed thirty-five thousand five hundred dollars ($35,500).",
    "(2) (A) Has attained eligibility for full social security benefits as of the last day of the filing period for that fiscal year, or (B) is blind or disabled, as defined in Section 12050 of the Welfare and Institutions Code, except in the case of retroactive deferment, as provided for in Section 20810, in which the age eligibility shall be 62 years old.",
    "(3) Has equity value of at least 20 percent. For purposes of this subdivision, “equity value” means the amount by which the fair market value of the residential dwelling exceeds the total amount of any liens or other obligations against the residential dwelling. A participating county may require a claimant to provide an appraisal by a licensed or certified appraiser in support of his or her application. If an alternate appraisal method is used, a claimant whose application is denied for insufficient equity, may provide an appraisal by a licensed or certified appraiser in support of his or her application for consideration by the county.",
    "(b) Only one claimant per residential dwelling may have property taxes deferred under this chapter at any one time.",
    "(c) A claimant shall apply to participate in the program in each year that he or she seeks to defer property taxes under the program.",
    "(d) The county treasurer, or county tax collector, may require a claimant to furnish evidence of the claimant’s ongoing eligibility in order to continue participation in the program in a subsequent year.",
    "(e) If the claimant fails or refuses to furnish any information requested in writing by the county pursuant to this chapter, or files a fraudulent claim for deferment under this chapter, the claimant’s application to defer property taxes under this chapter shall be null and void, any record of a deferment payment on the tax roll shall be canceled, the tax or assessment shall be a lien as though no payment had been made, and the amount of the lien shall be increased by any penalties or interest resultant from property tax delinquency."]
  -- CA:20803@RTC20803.20113693
  | .secCA_20803_RTC20803_20113693 =>
    ["(a) “Household income” means all income, as defined in subdivision (b), received by any member of a household while that member is or was a member of that household.",
    "(b) “Income” means adjusted gross income, as defined in Section 17072, plus all of the following cash items:",
    "(1) Amounts contributed on behalf of the contributor to a tax-sheltered retirement plan or deferred compensation plan.",
    "(2) Annual winnings from the California Lottery in excess of six hundred dollars ($600) in the current calendar year.",
    "(3) Exempt interest received from any source.",
    "(4) Gifts and inheritances in excess of three hundred dollars ($300), other than transfers between members of the household. Gifts and inheritances shall include noncash items.",
    "(5) Life insurance proceeds to the extent that the proceeds exceed the expenses incurred for the last illness and funeral of the deceased spouse of the claimant. “Expenses incurred for the last illness” shall include unreimbursed expenses paid or incurred during the income calendar year and any expenses paid or incurred thereafter up until the day the claim is filed. For purposes of this paragraph, funeral expenses shall not exceed five thousand dollars ($5,000).",
    "(6) Nontaxable amount of any pensions and annuities.",
    "(7) Nontaxable gain from the sale of a residence, as defined in Section 121 of the Internal Revenue Code.",
    "(8) Nontaxable military compensation as defined in Section 112 of the Internal Revenue Code.",
    "(9) Nontaxable scholarship and fellowship grants as defined in Section 117 of the Internal Revenue Code.",
    "(10) Public assistance and relief.",
    "(11) Railroad retirement benefits.",
    "(12) Sick leave payments.",
    "(13) Social Security benefits (not including Medicare benefits).",
    "(14) Temporary workers’ compensation payments.",
    "(15) Unemployment insurance payments.",
    "(16) Veterans’ benefits.",
    "(17) If an alternative minimum tax is required to be paid pursuant to Chapter 2.1 (commencing with Section 17062) of Part 10, the amount of the alternative minimum taxable income, regardless of whether or not that amount is held in cash, in excess of the regular taxable income otherwise applicable.",
    "(c) Net business loss, net rental loss, net capital loss, or other net losses, amounts deducted for depreciation, or other noncash expenses shall not be deducted in calculating adjusted gross income for purposes of this section.",
    "(d) For purposes of this chapter, income shall be determined for the calendar year immediately preceding the fiscal year for which deferment is claimed pursuant to this chapter."]
  -- CA:20804@RTC20804.20113693
  | .secCA_20804_RTC20804_20113693 =>
    ["(a) “Owner of a residential dwelling” includes all of the following:",
    "(1) An individual with an ownership interest of a vendee, who is in possession of the residential dwelling under a land sale contract, provided that the contract or memorandum thereof is recorded, and only from the date of recordation of the contract or memorandum thereof in the office of the county recorder of a participating county in which the residential dwelling is located.",
    "(2) An individual with an ownership interest of a holder of a life estate in the residential dwelling, provided that the instrument creating the life estate is recorded, and only from the date of recordation of that instrument in the office of the county recorder of a participating county in which the residential dwelling is located.",
    "(3) If the residential dwelling is located within a participating county, an individual with a joint-tenant or tenant-in-common ownership interest in the residential dwelling, or the interest of a tenant where title is held in tenancy by the entirety or as community property.",
    "(4) An individual with an ownership interest in the residential dwelling and the title to the residential dwelling, located within a participating county, is held in trust.",
    "(5) For purposes of this chapter, an individual who is the registered owner of a mobilehome attached to a permanent foundation and assessed as real property.",
    "(b) An ownership interest described in subdivision (a) shall be required to be evidenced by a duly recorded instrument in the office of the county recorder of a participating county in which the residential dwelling is located."]
  -- CA:20808@RTC20808.20113693
  | .secCA_20808_RTC20808_20113693 =>
    ["(a) (1) “Residential dwelling” means a dwelling, and the land surrounding that dwelling as is reasonably necessary for the use of the dwelling as a home, occupied by the claimant as his or her principal place of residence, and owned by any of the following:",
    "(A) The claimant.",
    "(B) The claimant and the claimant’s spouse.",
    "(C) The claimant and his or her parents, children (whether natural or adopted), or grandchildren of either the claimant or the claimant’s spouse.",
    "(D) The claimant and the spouse of any parent, child (whether natural or adopted), or grandchild of either the claimant or the claimant’s spouse.",
    "(E) The claimant and another individual who resides in this state and is eligible for deferment under this chapter.",
    "(2) “Residential dwelling” shall also include all of the following:",
    "(A) A condominium that is assessed as real property for local property tax purposes.",
    "(B) A portion of a multidwelling or multipurpose building and the portion of land upon which it is built.",
    "(C) A mobilehome that is permanently attached to a permanent foundation and assessed as real property for local property tax purposes.",
    "(b) “Residential dwelling” shall not include any of the following:",
    "(1) Any dwelling in which the claimant does not have an equity value of 20 percent, as described in paragraph (3) of subdivision (a) of Section 20802.",
    "(2) Any dwelling in which the claimant’s interest is a life estate or is held pursuant to a contract of sale, unless the claimant obtains the written consent of the holder of the reversionary interest subject to the life estate, or the vendor under the contract of sale, for the claimant to participate in the program with respect to the dwelling.",
    "(3) Any dwelling for which the claimant does not receive a secured tax bill.",
    "(4) Any dwelling in which the claimant’s interest is held as a possessory interest, except a life estate as described in paragraph (2).",
    "(5) Any houseboat or floating home."]
  -- CA:20811@RTC20811.20113693
  | .secCA_20811_RTC20811_20113693 =>
    ["(a) A claimant shall use the application form of a county to initiate participation in the program pursuant to Section 20810.",
    "(b) Upon a participating county’s receipt of a claim for property tax deferment under the program, submitted within the filing period specified in Section 20812, the county treasurer or county tax collector shall review the claimant’s application for program eligibility, consistent with the requirements specified in Section 20802.",
    "(c) If the claimant is eligible to participate in the program, and if there are sufficient funds within the county’s Property Tax Deferral Fund, established pursuant to Section 20822, to defer property taxes on the claimant’s residential dwelling for that fiscal year, the county treasurer or county tax collector, may do all of the following:",
    "(1) Defer the property taxes due on the claimant’s residential dwelling and owing for that fiscal year.",
    "(2) Issue a subvention payment, equivalent to the amount of the deferred property taxes, from the county’s Property Tax Deferral Fund to the county to be processed in the same manner as all other property tax payments.",
    "(3) Direct the county auditor to apportion that subvention payment in the same manner as if the property taxes had been paid.",
    "(4) Provide a letter or other written confirmation to the claimant, noting the relevant fiscal year of participation, for use as written confirmation of program participation.",
    "(d) If the claimant’s property taxes are deferred under the program, the participating county shall not charge the claimant any penalties, or undertake any collections actions with respect to taxes deferred under this chapter.",
    "(e) (1) The amount of property taxes deferred, plus any interest accrued thereon, shall be secured by a judgment lien, against the claimant’s residential dwelling for which the property taxes are deferred.",
    "(2) In the case of a residential dwelling that is part of a larger parcel taxed as a unit, including, but not limited to, a duplex, farm, or multidwelling or multipurpose building, the lien shall be against the entire tax parcel.",
    "(f) The lien shall be evidenced by a notice of lien for deferred property taxes executed by the county, and shall secure all sums deferred and owing under this chapter, including amounts deferred subsequent to the initial deferment. The notice of lien shall include, but not be limited to, all of the following:",
    "(1) The names of all record owners of the real property for which the county has deferred property taxes under the program.",
    "(2) A description of the real property for which property taxes have been deferred.",
    "(g) The county recorder shall index the lien according to the names of each record owner and the county."]
  -- CA:20812@RTC20812.20113693
  | .secCA_20812_RTC20812_20113693 =>
    ["(a) The filing period for a claimant to apply to a participating county for deferment under the program shall be from October 1 to December 10 of each year.",
    "(b) A participating county may require any information necessary to process the claimant’s application for deferment under the program, whether through the county’s application form or forms or otherwise.",
    "(c) Any form filed by a claimant under this chapter shall not be under oath, but shall contain, or be verified by, a written declaration that the information therein was provided under the penalty of perjury.",
    "(d) All forms supplied to the claimant shall include a statement of the interest rate that will apply to the property taxes deferred under the program.",
    "(e) A county may grant a reasonable extension for filing a claim if it determines that good cause for the extension exists. However, no extension shall be granted beyond the termination of the fiscal year for which deferment is requested."]
  -- CA:20813@RTC20813.20113693
  | .secCA_20813_RTC20813_20113693 =>
    ["(a) Upon receipt of a notice of lien for deferred property taxes from the county treasurer, the county assessor, or county tax collector shall immediately do all of the following:",
    "(1) Enter on the notice of lien a description of the real property for which the taxes have been deferred.",
    "(2) Enter on the notice of lien the names of all record owners of the real property, as disclosed by the county assessor’s records.",
    "(3) Enter on the assessment records applicable to the property, the fact that the taxes on the property have been deferred.",
    "(b) Upon entry of the information required by subdivision (a), the county assessor shall immediately forward the notice of lien to the county recorder, who shall record the notice of lien.",
    "(c) When the record reveals a change in the ownership status of the real property subsequent to the date of entry of the deferral information thereon, the county assessor shall notify the county treasurer or county tax collector, as appropriate, of the change in the ownership status in the manner prescribed by the county treasurer or county tax collector."]
  -- CA:20814@RTC20814.20113693
  | .secCA_20814_RTC20814_20113693 =>
    ["(a) A participating county shall reduce the amount secured by the lien provided for in subdivision (e) of Section 20811 by the amount of any payment received for that purpose. Payments shall be applied to the oldest deferral amount in order of lien recordation date until paid in full.",
    "(b) A participating county shall increase the amount secured by that lien to reflect the accrual of interest on the property taxes deferred, or any subsequent deferral of property taxes made with respect to that residential dwelling pursuant to a claim of that claimant.",
    "(c) A participating county shall annually adjust the lien as described in this section."]
  -- CA:20815@RTC20815.20113693
  | .secCA_20815_RTC20815_20113693 =>
    ["If at any time the amount of the obligation secured by the lien for deferred property taxes is paid in full or is otherwise discharged, the county treasurer or county tax collector shall do all of the following:",
    "(a) Execute and cause to be recorded by the county recorder a release of the associated lien conclusively evidencing the satisfaction of all amounts secured by the lien. The cost of recording the release of the lien shall be added to, and become part of the obligation secured by, the lien being released.",
    "(b) Direct the county tax collector, or other appropriate county official, to remove from the secured roll the information required to be entered thereon by paragraph (1) of subdivision (a) of Section 2514 with respect to the real property described in the lien.",
    "(c) Direct the county tax collector, or other appropriate county official, to remove the information required to be entered into the county assessment records by Section 2515 from the assessment records applicable to the real property described in the lien."]
  -- CA:20816@RTC20816.20113693
  | .secCA_20816_RTC20816_20113693 =>
    ["(a) If property taxes are deferred for a claimant and that claimant subsequently dies, all amounts owed by that claimant pursuant to this chapter shall become due as of the end of the next application period, unless another eligible claimant for the same residential dwelling successfully applies to the county for deferment pursuant to this chapter for the next fiscal year.",
    "(b) All amounts owed by the claimant pursuant to this chapter shall become due immediately if any of the following occurs:",
    "(1) The claimant ceases to own the residential dwelling by sale, conveyance, or condemnation.",
    "(2) The claimant ceases to reside permanently at the residential dwelling.",
    "(3) The claimant’s equity in the residential dwelling falls below the amount necessary to be eligible to participate in the program, as provided by paragraph (3) of subdivision (a) of Section 20802 and subdivision (b) of Section 20808.",
    "(4) The claimant refinances an existing mortgage or deed of trust on the residential dwelling causing his or her equity value in the residential dwelling to decline by 5 percent or more.",
    "(5) Deferment was granted erroneously because eligibility requirements were not actually met."]
  -- CA:20817@RTC20817.20113693
  | .secCA_20817_RTC20817_20113693 =>
    ["(a) The county treasurer or county tax collector shall maintain a record of all residential dwellings against which a notice of lien for deferred property taxes has been recorded pursuant to this chapter. With respect to each residential dwelling, the record shall include, but not be limited to, the name of the claimant, a description of the real property against which the lien is recorded, the identification number of the notice of lien or book and page number of the recording, and the amount of the lien.",
    "(b) Information and records of the program not required to be disclosed shall be maintained in the same manner as described in Section 408."]
  -- CA:20821@RTC20821.20113693
  | .secCA_20821_RTC20821_20113693 =>
    ["(a) A participating county shall charge claimants interest on the amount of property taxes deferred pursuant to this part. The effective annual interest rate shall be 7 percent, or the effective annual yield earned in the prior fiscal year by the Pooled Money Investment Account plus 2 percent, whichever is higher, rounded to the nearest full percent.",
    "(b) The interest rate provided for by subdivision (a) shall be applied as of the first day of the month in which a deferment payment is made pursuant to this chapter and every day of the month thereafter until the lien is discharged. In the event that any payment is applied, in any month, to reduce the amount owed under the lien, the interest rate shall be applied to the balance of the amount owed beginning on the first day of the following month.",
    "(c) In computing interest in accordance with this section, fractions of a cent shall be disregarded."]
  -- CA:20823@RTC20823.20113693
  | .secCA_20823_RTC20823_20113693 =>
    ["(a) The deferment of property taxes pursuant to this chapter shall not affect the obligation of a borrower to continue to make payments to a lender with respect to an impound account, trust, or other type of account described in Section 2954 of the Civil Code which was established prior to the effective date of the act that added this section.",
    "(b) (1) No lender shall require a borrower to maintain an impound, trust, or other similar type of account with regard to property taxes once the borrower has deferred these taxes pursuant to this chapter and submits to the lender evidence of tax deferment under this part, except in the following circumstances:",
    "(A) Federal law, regulation, rule, or program requires the borrower to maintain an impound, trust, or other similar type of account with regard to property taxes.",
    "(B) The borrower is required to make payments to a lender using the type of account described in Section 2954 of the Civil Code for a loan that is made, guaranteed, or insured by a federal government lending or insuring agency.",
    "(C) The prohibition would impair the express obligations of a loan agreement.",
    "(2) If not previously used in payment or partial payment of property taxes, any payment made by a borrower to an impound, trust, or other similar type of account prior to the time of submission of evidence of tax deferment pursuant to this part shall be refunded to the borrower within 30 days thereafter.",
    "(c) No lender or other person authorized to take sale on real property shall file a notice of default based solely on a borrower’s failure to pay property taxes if the borrower provides evidence of participation in the property tax deferment program established pursuant to this part. A borrower who is a claimant shall provide evidence of participation to each lender upon a participating county’s approval of the claimant’s application to participate in the program.",
    "(d) A letter or other written confirmation from the county identifying an individual as a participant in the program, provided pursuant to paragraph (4) of subdivision (c) of Section 20811, shall be considered as evidence of participation for purposes of this section."]
  -- CA:22000@RTC22000.20262329
  | .secCA_22000_RTC22000_20262329 =>
    ["(a) Notwithstanding any other law, for taxable years beginning on or after January 1, 2026, and before January 1, 2030, there shall be imposed on a taxpayer, a tax equal to 100 percent of any settlement fund payment received by the taxpayer during the taxable year.",
    "(b) (1) For purposes of this part, the following definitions shall apply:",
    "(A) “Member of the family” means the following:",
    "(i) The spouse of an individual.",
    "(ii) An individual who bears a relationship to an individual which is described in subparagraphs (A) to (G) of Section 152(d)(2) of the Internal Revenue Code, relating to relationship.",
    "(B) “Settlement fund payment” means any payment, distribution, or monetary transfer received by a taxpayer during the taxable year, from either of the following:",
    "(i) The Anti-Weaponization Fund established by the Department of Justice in relation to President Donald J. Trump v. Internal Revenue Service, Case No. 1:26-cv-20609 (S.D. Fla. 2026), or any subsequent fund, settlement, or agreement.",
    "(ii) Any fund, trust, or account, the assets of which are derived from the outcome, whether by settlement, verdict, or otherwise, of any civil action that was filed by a specified person, who is not the taxpayer, against the United States, or any agency or instrumentality thereof, or against any state and its political subdivisions.",
    "(C) “Specified person” means any of the following:",
    "(i) An individual who served, or is currently serving, as President of the United States.",
    "(ii) A member of the family of an individual who served, or is currently serving, as President of the United States.",
    "(iii) A person controlled, based on principles specified in Section 52(b) of the Internal Revenue Code, by one or more individuals described in clause (i) or (ii).",
    "(D) “Taxpayer” has the same meaning as Sections 17004 and 23037.",
    "(2) Unless the context otherwise requires, the definitions set forth in this part and those in Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001) shall apply to this part.",
    "(c) Any specified settlement fund payment that is taxed under subdivision (a) shall be excluded from the gross income under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) for the taxable year that the specified settlement fund payment is subject to tax.",
    "(d) The tax imposed under subdivision (a) shall not be reduced by any deduction or credit allowed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(e) The tax imposed under subdivision (a) shall be in addition to, and not in place of, any other tax or fee that is due and payable under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), and shall not change any filing requirements for those taxes and fees.",
    "(f) (1) The tax imposed by this part shall be due and payable on or before the due date of the original return that the taxpayer is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return for the taxable year of the imposition of tax imposed under subdivision (a).",
    "(2) All taxes paid pursuant to this section shall be made in the form and manner as prescribed by the Franchise Tax Board.",
    "(3) The tax imposed under this part shall be assessed and collected pursuant to Part 10.2 (commencing with Section 18401), except Articles 6 (commencing with Section 19101) and 7 (commencing with Section 19131) of Chapter 4 of Part 10.2 shall not apply.",
    "(g) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this part.",
    "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this part.",
    "(h) This part shall remain in effect until December 1, 2030, and as of that date is repealed."]
  -- CA:7280@RTC7280.20049361.5
  | .secCA_7280_RTC7280_20049361_5 =>
    ["(a) The legislative body of any city, county, or city and county may levy a tax on the privilege of occupying a room or rooms, or other living space, in a hotel, inn, tourist home or house, motel, or other lodging unless the occupancy is for a period of more than 30 days. The tax, when levied by the legislative body of a county, applies only to the unincorporated areas of the county.",
    "(b) For purposes of this section, the term “the privilege of occupying a room or rooms, or other living space, in a hotel, inn, tourist home or house, motel, or other lodging” does not include the right of an owner of a time-share estate in a room or rooms in a time-share project, or the owner of a membership camping contract in a camping site at a campground, or the guest of the owner, to occupy the room, rooms, camping site, or other real property in which the owner retains that interest.",
    "For purposes of this subdivision:",
    "(1) “Time-share estate” means a time-share estate, as defined by paragraph (1) of subdivision (x) of Section 11212 of the Business and Professions Code.",
    "(2) “Membership camping contract” means a right or license as defined by subdivision (b) of Section 1812.300 of the Civil Code.",
    "(3) “Guest of that owner” means a person who does either of the following:",
    "(A) Occupies real property accompanied by the owner of either of the following:",
    "(i) A time-share estate in that real property.",
    "(ii) A camping site in a campground pursuant to a right or license under a membership camping contract.",
    "(B) Exercises that owner’s right of occupancy without payment of any compensation to the owner.",
    "(C) “Guest of that owner” specifically includes a person occupying a time-share unit or a camping site in a campground pursuant to any form of exchange program.",
    "(c) For purposes of this section, “other lodging” includes, but is not limited to, a camping site or a space at a campground or recreational vehicle park, but does not include any of the following:",
    "(1) Any facilities operated by a local government entity.",
    "(2) Any lodging excluded pursuant to subdivision (b).",
    "(3) Any campsite excluded from taxation pursuant to Section 7282.",
    "(d) Subdivision (b) does not affect or apply to the authority of any city, county, or city and county to collect a transient occupancy tax from time-share projects that were in existence as of May 1, 1985, and which time-share projects were then subject to a transient occupancy tax imposed by an ordinance duly enacted prior to May 1, 1985, pursuant to this section. Chapter 257 of the Statutes of 1985 may not be construed to affect any litigation pending on or prior to December 31, 1985.",
    "(e) (1) (A) If the legislative body of a city, county, or city and county elects to exempt from a tax imposed pursuant to this section any of the following persons whose occupancy is for the official business of their employers, the legislative body shall create a standard form to claim this exemption and the officer or employee claiming the exemption shall sign the form under penalty of perjury:",
    "(i) An employee or officer of a government outside the United States.",
    "(ii) An employee or officer of the United States government.",
    "(iii) An employee or officer of the state government or of the government of a political subdivision of the state.",
    "(B) The standard form described in subparagraph (A) shall contain a requirement that the employee or officer claiming the exemption provide to the property owner one of the following, as determined by the legislative body of the city, county, or city and county imposing the tax, as conclusive evidence that his or her occupancy is for the official business of his or her employer:",
    "(i) Travel orders from his or her government employer.",
    "(ii) A government warrant issued by his or her employer to pay for the occupancy.",
    "(iii) A government credit card issued by his or her employer to pay for the occupancy.",
    "(C) The standard form described in subparagraph (A) shall contain a requirement that the officer or employee provide photo identification, proof of his or her governmental employment as an employee or officer as described in clause (i), (ii), or (iii) of subparagraph (A), and proof, consistent with the provisions of subparagraph (B), that his or her occupancy is for the official business of his or her governmental employer.",
    "(2) There shall be a rebuttable presumption that a property owner is not liable for the tax imposed pursuant to this section with respect to any government employee or officer described in clause (i), (ii), or (iii) of subparagraph (A) of paragraph (1) for whom the property owner retains a signed and dated copy of a standard form that complies with the provisions of subparagraphs (B) and (C) of paragraph (1).",
    "(f) The provisions of subdivision (e) are not intended to preclude a city, county, or city and county from electing to exempt any other class of persons from the tax imposed pursuant to this section."]
  -- CA:7281@RTC7281.19711
  | .secCA_7281_RTC7281_19711 =>
    ["The legislative body of any city or county may levy a tax on the privilege of renting a mobilehome, as defined in Section 18008 of the Health and Safety Code, which is located outside a mobilehome park for occupancy on a transient basis unless such occupancy is for any period of more than 30 days. Such tax when levied by the legislative body of a county shall apply only to the unincorporated areas of the county.",
    "This section does not authorize any city or county to levy a tax on the privilege of renting any mobilehome when the tenant is an employee of the owner or operator of the mobilehome."]
  -- CA:7280.5@RTC7280.5.19876653
  | .secCA_7280_5_RTC7280_5_19876653 =>
    ["(a) The redevelopment agency of any city which has levied a transient occupancy tax pursuant to Section 7280 or 7281 may also, by ordinance, levy a transient occupancy tax in accordance with this part, if the city’s ordinance entitles any person subject to a transient occupancy tax under the city’s ordinance to credit the amount of transient occupancy taxes due to the redevelopment agency of that city pursuant to this section against the payment of taxes due under the city’s ordinance.",
    "(b) An ordinance of a redevelopment agency imposing a transient occupancy tax pursuant to this section shall contain an enacting clause which states as follows:",
    "“The redevelopment agency of the City of ____ does ordain as follows:”",
    "The ordinance shall be signed by the chairperson of the agency and attested by the clerk or secretary of the agency, and shall take effect immediately upon its final passage, but shall become operative on the first day of the first calendar quarter commencing more than 180 days after adoption of the ordinance. In all other respects, the ordinance shall be introduced and passed, and notice given by publication, in the manner provided by law for general law cities.",
    "(c) Any redevelopment agency adopting an ordinance pursuant to this section shall not levy a transient occupancy tax in excess of the rate of transient occupancy tax levied by its city, and the tax shall be levied only on accommodations located in a redevelopment project area for which the taxes are pledged pursuant to subdivision (e) of Section 33641 of the Health and Safety Code.",
    "(d) Any pledge pursuant to Section 33641 of the Health and Safety Code made with respect to taxes imposed under this section for the payment of principal and interest on bonds of a redevelopment agency shall constitute the obligation of a contract between the redevelopment agency and the holder of the bonds and shall be protected from impairment by the United States and California Constitutions. The provisions of this section which authorize the imposition of the taxes may not be repealed during the time that any of the bonds remain outstanding."]
  -- CA:7283.5@RTC7283.5.20049362
  | .secCA_7283_5_RTC7283_5_20049362 =>
    ["(a) (1) A purchaser, transferee, or other person or entity attempting to obtain ownership of a property, the owner of which is required to collect the tax imposed pursuant to this chapter, may request the city, county, or city and county in which that property is located to issue a tax clearance certificate under this section.",
    "(2) A city, county, or city and county that issues a tax clearance certificate under this section may charge an administrative fee to cover its costs in issuing the certificate.",
    "(b) Within 90 days of receiving a request described in subdivision (a), a city, county, or city and county shall do either of the following:",
    "(1) Issue the tax clearance certificate.",
    "(2) (A) Request the current owner of the property to make available that owner’s transient occupancy tax records for the purpose of conducting an audit regarding transient occupancy taxes that may be due and owing from the owner of the property.",
    "(B) (i) Complete the audit described in subparagraph (A) on or before 90 days after the date that the current or former owner’s records are made available to the auditing jurisdiction and issue a tax clearance certificate within 30 days of completing the audit.",
    "(ii) If, after completing the audit, the city, county, or city and county makes a determination that the current owner’s records are insufficient to make a determination of whether transient occupancy taxes may be due and owing, the city, county, or city and county is not required to issue a tax clearance certificate as otherwise required by this subdivision. The city, county, or city and county shall, within 30 days of making that determination, notify the purchaser, transferee, or other person or entity that made the request that it will not issue a tax clearance certificate due to the insufficiency of the prior owner’s records.",
    "(c) If a city, county, or city and county does not comply with subdivision (b), the purchaser, transferee, or other person or entity that obtains ownership of the property shall not be liable for any transient occupancy tax obligations incurred prior to the purchase or transfer of the property.",
    "(d) For a tax clearance certificate issued under this section, all of the following apply:",
    "(1) The certificate shall state the amount of tax due and owing for the subject property, if any.",
    "(2) The certificate shall state the period of time for which it is valid.",
    "(3) The purchaser, transferee, or other person or entity who obtains ownership of the property may rely upon the tax clearance certificate as conclusive evidence of the tax liability associated with the property as of the date specified on the certificate.",
    "(e) Any purchaser, transferee, or other person or entity described in subdivision (a) who does not obtain a tax clearance certificate under this section, or who obtains a tax clearance certificate that indicates that tax is due and fails to withhold, for the benefit of the city, county, or city and county, sufficient funds in the escrow account for the purchase of the property to satisfy the transient occupancy tax liability, shall be held liable for the amount of tax due and owing on the property.",
    "(f) This section may not be construed to relieve a property owner of transient occupancy tax obligations incurred when that owner owned the property."]
  -- CA:7284@RTC7284.19904666
  | .secCA_7284_RTC7284_19904666 =>
    ["(a) The board of supervisors of any county may license, for revenue and regulation, and fix the license tax upon, every kind of lawful business transacted in the unincorporated area of the county, including shows, exhibitions, and games. The board may provide for collection of the license tax by suit or otherwise.",
    "(b) Any board which imposes a license tax pursuant to subdivision (a) upon a business operating both within and outside the board’s taxing jurisdiction shall levy the tax so that the measure of tax fairly reflects that proportion of the taxed activity actually carried on within the taxing jurisdiction."]
  -- CA:7284.1@RTC7284.1.19966922
  | .secCA_7284_1_RTC7284_1_19966922 =>
    ["(a) No license tax or fee levied by a charter or general law county, city and county, or city, or by a district or any other local agency, that is measured by the licensee’s income or gross receipts, nor any flat business license tax or flat business license fee, shall apply to any minister, clergyman, Christian Science practitioner, rabbi, or priest of any religious organization that has been granted an exemption from federal income tax as an organization described in Section 501(c)(3) of the Internal Revenue Code or a successor to that section.",
    "(b) No charter or general law county, city and county, or city, nor any district or any other local agency, may impose any business license tax or business license fee on any nonprofit organization that is exempted from taxes by Section 23701d and is an organization described in Section 501(c)(3) of the Internal Revenue Code or the successor to that section.",
    "(c) Nothing in this section shall prohibit a charter or general law county, city and county, or city, or district or any other local agency from imposing a fee to cover the costs of a program or service."]
  -- CA:7284.3@RTC7284.3.20122133
  | .secCA_7284_3_RTC7284_3_20122133 =>
    ["(a) For the purposes of this section:",
    "(1) “Local jurisdiction” means any city, county, city and county, including any chartered city, county, or city and county, district, or public or municipal corporation.",
    "(2) “Public transit operator” means a local or regional transit agency or a joint powers agency operating bus transportation service as described pursuant to Article 1 (commencing with Section 99200) of Chapter 4 of Part 11 of Division 10 of the Public Utilities Code.",
    "(b) There is exempt from any utility user tax, imposed by any local jurisdiction, a local agency’s or public transit operator’s consumption of compressed natural gas dispensed by a gas compressor, within a local jurisdiction, that is separately metered and is dedicated to providing compressed natural gas as a motor vehicle fuel for use by the local agency or public transit operator.",
    "(c) There is exempt from any utility user tax on the consumption of electricity, imposed by any local jurisdiction, a local agency’s or public transit operator’s consumption of electricity used to charge electric bus propulsion batteries, within a local jurisdiction, that is separately metered and is dedicated to providing electricity as a motor vehicle fuel for use by an electric public transit bus."]
  -- CA:7284.5@RTC7284.5.20192381
  | .secCA_7284_5_RTC7284_5_20192381 =>
    ["(a) For the purposes of this section:",
    "(1) “Local jurisdiction” means any city, county, city and county, including any chartered city, county, or city and county, district, or public or municipal corporation.",
    "(2) “Clean energy resource” means either of the following:",
    "(A) A device or technology used for a renewable electrical generation facility, as set forth in paragraph (1) of subdivision (a) of Section 25741 of the Public Resources Code.",
    "(B) A technology that meets all of the following requirements:",
    "(i) The emissions standards adopted by the State Air Resources Board pursuant to the distributed generation certification program requirements of Article 3 (commencing with Section 94200) of Subchapter 8 of Chapter 1 of Division 3 of Title 17 of the California Code of Regulations.",
    "(ii) Produces de minimis emissions of sulfur oxides and nitrogen oxides.",
    "(iii) The greenhouse gases emission performance standard established by the Public Utilities Commission pursuant to Section 8341 of the Public Utilities Code.",
    "(iv) Has a total electrical efficiency of no less than 45 percent.",
    "(v) Is sized to meet the generator’s onsite electrical demand.",
    "(vi) Has parallel operation to the electrical distribution grid.",
    "(vii) Utilizes renewable or nonrenewable fuel.",
    "(viii) Pays any applicable utility users tax for nonrenewable fuels used in electricity generation.",
    "(b) (1) There is exempt from any utility user tax on the consumption of electricity, imposed by any local jurisdiction, a customer’s consumption of electricity generated by a clean energy resource that is located on the customer’s premises and used solely for the customer or the customer’s tenants.",
    "(2) This section does not exempt from any utility users tax imposed by any local jurisdiction any electricity or gas, not described in paragraph (1), that is provided to a customer by an electrical corporation, publicly owned utility, electrical cooperative, or irrigation district.",
    "(c) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:7284.6@RTC7284.6.2021615413
  | .secCA_7284_6_RTC7284_6_2021615413 =>
    ["(a) It is unlawful for any local jurisdiction, including any employee, officer, authorized agent, or contractor of the local jurisdiction, to permit any utility user’s tax return or copy thereof, or any records of any payment of utility user’s tax, to be seen or examined by, or disclosed to, any person who is not one of the following:",
    "(1) An employee, officer, authorized agent, or contractor of the local jurisdiction with administrative or compliance responsibilities relating to the utility user’s tax ordinance.",
    "(2) An employee of the utility or other company that is required to report or pay a utility user’s tax to the local jurisdiction, and that furnished the records or information.",
    "(b) Notwithstanding subdivision (a), this section does not prohibit a local jurisdiction from doing any of the following:",
    "(1) Disclosing to a taxpayer information derived from the records of a utility or other utility service provider, if the information is used to calculate the utility user’s tax of that taxpayer; or, disclosing that information in a tax collection action, provided that that information is subject to a protective order issued by a court.",
    "(2) Disclosing to a tax officer of the state or federal government, pursuant to a written reciprocal agreement, information derived from the records of a utility or other utility service provider, if the information is used to calculate the local utility user’s tax.",
    "(3) Disclosing the gross utility user’s tax revenues collected from the customers of a utility that is owned or operated by the local jurisdiction that imposes the utility user’s tax.",
    "(c) For purposes of this section:",
    "(1) “Local jurisdiction” means any city, county, city and county, including any chartered city or city and county, district, or public or municipal corporation.",
    "(2) “District” means any agency of the state, formed pursuant to general law or a special act, for the local performance of governmental or proprietary functions within limited boundaries.",
    "(d) Any violation of this section is a misdemeanor and is punishable by a fine not exceeding one thousand dollars ($1,000), by imprisonment in a county jail not exceeding one year, or by both, in the discretion of the court.",
    "(e) This section shall not be construed to prohibit the divulging of information to the State Board of Equalization for the purposes of its administration of the Energy Resources Surcharge Law (Part 19 (commencing with Section 40001) of Division 2).",
    "(f) Any information subject to subdivision (a) shall be exempt from disclosure under the California Public Records Act (Division 10 (commencing with Section 7920.000) of Title 1 of the Government Code), except that nothing in this section shall be construed to prohibit the disclosure of records pursuant to Section 7927.410 of the Government Code."]
  -- CA:7284.7@RTC7284.7.2021615414
  | .secCA_7284_7_RTC7284_7_2021615414 =>
    ["(a) It is unlawful for any employee, officer, authorized agent, or contractor of a local jurisdiction levying a utility user’s tax, that obtains access to information contained in utility user tax records of a local jurisdiction, to disclose any information obtained from the records of a utility or other company required to report or pay a utility user’s tax to the local jurisdiction as a result of an audit, or any other information obtained in the course of an on-site audit, to any person who is not an employee, officer, authorized agent, or contractor of the local jurisdiction with administrative or compliance responsibilities relating to the utility user’s tax ordinance.",
    "(b) Any violation of this section is a misdemeanor and is punishable by a fine not exceeding one thousand dollars ($1,000), by imprisonment in a county jail not exceeding one year, or by both, in the discretion of the court.",
    "(c) This section shall not be construed to prohibit the divulging of information to the State Board of Equalization for the purposes of its administration of the Energy Resources Surcharge Law (Part 19 (commencing with Section 40001) of Division 2).",
    "(d) Notwithstanding subdivisions (a) and (b), this section shall not be construed to prohibit an employee, officer, authorized agent, or contractor of a local jurisdiction levying a utility user’s tax from doing any of the following:",
    "(1) Disclosing to a taxpayer information derived from the records of a utility or other utility service provider, if the information is used to calculate the utility user’s tax of that taxpayer; or, disclosing that information in a tax collection action, provided that the information is subject to a protective order issued by a court.",
    "(2) Disclosing to a tax officer of the state or federal government, pursuant to a written reciprocal agreement, information obtained from the records of a utility or other utility service provider, if the information is used to calculate the local utility user’s tax.",
    "(3) Disclosing the gross utility user’s tax revenues collected from the customers of a utility that is owned or operated by the local jurisdiction that imposes the utility user’s tax.",
    "(e) For purposes of this section:",
    "(1) “Local jurisdiction” means any city, county, city and county, including any chartered city or city and county, district, or public or municipal corporation.",
    "(2) “District” means any agency of the state, formed pursuant to general law or a special act, for the local performance of governmental or proprietary functions within limited boundaries.",
    "(f) Nothing in this section shall be construed to create an exemption from disclosure under Section 7927.705 of the Government Code, or to prohibit the disclosure of records pursuant to Section 7925.000 or 7927.410 of the Government Code."]
  -- CA:7284.9@RTC7284.9.2018611
  | .secCA_7284_9_RTC7284_9_2018611 =>
    ["The Legislature finds and declares all of the following:",
    "(a) It is the intent of the Legislature to regulate the imposition and collection of taxes and other charges on groceries comprehensively and to occupy the field to the exclusion of local action except as specifically provided in this chapter.",
    "(b) That the promotion of uniformity in the taxation of groceries is a matter of statewide concern and, therefore, is not a municipal affair as that term is used in Section 5 of Article XI of the California Constitution."]
  -- CA:7284.12@RTC7284.12.2018611
  | .secCA_7284_12_RTC7284_12_2018611 =>
    ["(a) Notwithstanding any other law, and except as provided in this section, on or after the effective date of this chapter, a local agency shall not impose, increase, levy and collect, or enforce any tax, fee, or other assessment on groceries.",
    "(b) A local agency may continue to levy and collect, enforce, or reauthorize any tax, fee, or other assessment on groceries imposed, extended, or increased on or before January 1, 2018.",
    "(c) Any tax, fee, or other assessment on groceries imposed by a local agency after January 1, 2018, and before the effective date of this section shall become inoperative as of the effective date of this section and shall cease to be imposed, levied and collected, and enforced as of that date.",
    "(d) This section does not prohibit the imposition, extension, increase, levy and collection, or enforcement of a tax, fee, or other assessment on groceries if both of the following apply:",
    "(1) The tax, fee, or other assessment is generally applicable to a broad range of businesses, business activity, or products.",
    "(2) The tax, fee, or other assessment does not establish or rely on a classification related to or involving groceries or a subset of groceries for purposes of establishing or otherwise resulting in a higher tax rate due to that classification.",
    "(e) This section does not prohibit or limit any tax levied by a local agency pursuant to, or in accordance with, the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(f) The California Department of Tax and Fee Administration shall not administer and shall terminate its contract to administer any sales or use tax ordinance of a local agency under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) if that local agency imposes, increases, levies and collects, or enforces any tax, fee, or other assessment on groceries, as defined in subdivision (g) of Section 7284.10, for which a court of competent jurisdiction has determined both of the following:",
    "(1) The tax, fee, or other assessment is in conflict with the prohibition set forth in subdivision (a), and is not a tax, fee, or other assessment described in subdivision (b) or (d).",
    "(2) The tax, fee, or other assessment is a valid exercise of a city’s authority under Section 5 of Article XI of the California Constitution with respect to the municipal affairs of that city."]
  -- CA:7284.15@RTC7284.15.2018611
  | .secCA_7284_15_RTC7284_15_2018611 =>
    ["(a) A civil action with respect to the application of this chapter to a tax, fee, or other assessment shall be given preference over all other civil actions before the court in the matter of setting the same for hearing or trial, and in hearing the same, to the end that the action shall be speedily heard and determined.",
    "(b) Venue for a civil action given preference in subdivision (a) shall be exclusively in Sacramento County."]
  -- CA:7284.10@RTC7284.10.2021615415
  | .secCA_7284_10_RTC7284_10_2021615415 =>
    ["For the purposes of this chapter, all of the following definitions shall apply:",
    "(a) “Alcoholic beverages” has the same meaning as that term is defined in Section 23004 of the Business and Professions Code.",
    "(b) “Cannabis products” has the same meaning as that term is defined in Section 11018.1 of the Health and Safety Code.",
    "(c) “Cigarettes” has the same meaning as that term is defined in Section 30121.",
    "(d) “Electronic cigarettes” has the same meaning as that term is defined in Section 30121.",
    "(e) (1) “Groceries” means any raw or processed food or beverage including its packaging, wrapper, or container, or any ingredient thereof, intended for human consumption, including, but is not limited to, meat, poultry, fish, fruits, vegetables, grains, bread, milk, cheese and other dairy products, carbonated and noncarbonated nonalcoholic beverages, kombucha with less than 0.5 percent alcohol by volume, condiments, spices, cereals, seasonings, leavening agents, eggs, cocoa, teas, and coffees whether raw or processed, including its packaging, wrapper, or container.",
    "(2) “Groceries” does not include alcoholic beverages, cannabis products, cigarettes, tobacco products, and electronic cigarettes.",
    "(f) “Local agency” has the same meaning as provided in Section 7920.510 of the Government Code, and includes the electorate of a local agency in exercising the initiative power.",
    "(g) “Tax, fee, or other assessment on groceries” includes, but is not limited to, a sales tax, gross receipts tax, business and occupation tax, business license tax, excise tax, privilege tax, surcharge, or any other similar levy, charge, or exaction of any kind on groceries or the manufacture, supply, distribution, sale, acquisition, possession, ownership, transfer, transportation, delivery, use, or consumption thereof.",
    "(h) “Tobacco products” has the same meaning as that term is defined in Section 30121."]
  -- CA:7284.10@RTC7284.10.2021615416
  | .secCA_7284_10_RTC7284_10_2021615416 =>
    ["For the purposes of this chapter, all of the following definitions shall apply:",
    "(a) “Alcoholic beverages” has the same meaning as that term is defined in Section 23004 of the Business and Professions Code.",
    "(b) “Cannabis” has the same meaning as that term is defined in Section 26001 of the Business and Professions Code.",
    "(c) “Cannabis products” has the same meaning as that term is defined in Section 26001 of the Business and Professions Code.",
    "(d) “Cigarettes” has the same meaning as that term is defined in Section 30121.",
    "(e) “Electronic cigarettes” has the same meaning as that term is defined in Section 30121.",
    "(f) (1) “Groceries” means any raw or processed food or beverage including its packaging, wrapper, or container, or any ingredient thereof, intended for human consumption, including, but is not limited to, meat, poultry, fish, fruits, vegetables, grains, bread, milk, cheese and other dairy products, carbonated and noncarbonated nonalcoholic beverages, kombucha with less than 0.5 percent alcohol by volume, condiments, spices, cereals, seasonings, leavening agents, eggs, cocoa, teas, and coffees whether raw or processed, including its packaging, wrapper, or container.",
    "(2) “Groceries” does not include alcoholic beverages, cannabis, cannabis products, cigarettes, tobacco products, and electronic cigarettes.",
    "(g) “Local agency” has the same meaning as provided in Section 7920.510 of the Government Code, and includes the electorate of a local agency in exercising the initiative power.",
    "(h) “Tax, fee, or other assessment on groceries” includes, but is not limited to, sales and use taxes, a gross receipts tax, business and occupation tax, business license tax, excise tax, privilege tax, surcharge, or any other similar levy, charge, or exaction of any kind on groceries or the manufacture, supply, distribution, sale, acquisition, possession, ownership, transfer, transportation, delivery, use, or consumption thereof.",
    "(i) “Tobacco products” has the same meaning as that term is defined in Section 30121."]
  -- CA:7287@RTC7287.199014111
  | .secCA_7287_RTC7287_199014111 =>
    ["(a) The legislative body of any city or county, or city and county, may levy a tax by an ordinance approved by two-thirds of the electors voting on the measure, in addition to any other tax authorized by this division, on the privilege of selling at retail within its jurisdiction aerosol paint containers, containers of any other marking substance, felt tip markers which have a flat or angled writing surface of one-half inch or greater, or any other marking instruments, at the rate of no more than ten cents ($0.10) per aerosol paint container or container of other marking substance, and no more than five cents ($0.05) per felt tip marker or other marking instrument.",
    "(b) For purposes of this chapter, “aerosol paint container” means any aerosol container, regardless of the material from which it is made, which is adapted or made for the purpose of spraying paint capable of defacing property.",
    "(c) For purposes of this chapter, “felt tip marker” means any broad-tipped indelible marker or similar implement containing an ink that is not water-soluble.",
    "(d) For purposes of this chapter, “marking substance” and “marking instrument” means any substance or instrument, other than aerosol paint containers and felt tip markers, which could be used to draw, spray, paint, or mark, including, but not limited to, shoe polish applicators."]
  -- CA:7287.2@RTC7287.2.199014111
  | .secCA_7287_2_RTC7287_2_199014111 =>
    ["Any ordinance levying a tax pursuant to this chapter shall provide for the following:",
    "(a) That the city or county, or city and county, shall contract prior to the effective date of the ordinance with the State Board of Equalization to perform all functions incident to the administration or operation of the ordinance for as long as the city or county, or city and county, has an operative ordinance enacted pursuant to this chapter.",
    "(b) That the ordinance is repealed no later than five years after its effective date."]
  -- CA:7287.6@RTC7287.6.199014111
  | .secCA_7287_6_RTC7287_6_199014111 =>
    ["All revenues collected pursuant to a tax authorized by this chapter shall be remitted to the State Board of Equalization and allocated by the board as follows:",
    "(a) First, for reimbursement to the board, pursuant to the contract between the board and the city or county, or city and county, of the reasonable costs of administering and enforcing the ordinance on behalf of the local entity.",
    "(b) Second, for transmission not later than March 15 of each calendar year to each city or county, or city and county, which has an operative ordinance enacted pursuant to this chapter, in an amount corresponding to the amount of revenues derived within that jurisdiction from a tax levied by that ordinance.",
    "Moneys transmitted to a city or county, or city and county, pursuant to this section shall only be expended by that local entity for purposes of the removal and prevention of graffiti, or for educational programs for at-risk youth to combat graffiti vandalism in all its forms."]
  -- CA:7287.10@RTC7287.10.199014111
  | .secCA_7287_10_RTC7287_10_199014111 =>
    ["(a) The return and payment of the tax imposed by this chapter is due and payable to the board annually on or before February 15 following the end of the calendar year during which the tax was collected.",
    "(b) For purposes of computing interest due on any amount of tax not paid when due, interest shall be computed to the 15th day of each succeeding month.",
    "(c) Except in the case of fraud, intent to evade this chapter or accompanying rules and regulations, or failure to make a return, every notice of a deficiency determination shall be mailed within three years after the 15th day of the second month following the one-year period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires later. In the case of failure to make a return, every notice of determination shall be mailed within eight years after the 15th day of the second month following the one-year period for which the amount is proposed to be determined.",
    "(d) (1) Except as provided in paragraph (2), no refund shall be approved by the board after three years from the 15th day of the second month following the one-year period for which the overpayment was made, or with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 4 (commencing with Section 6536) of Chapter 5 of Part 1, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period, or unless the credit relates to a period for which a waiver has been granted pursuant to Section 6488.",
    "(2) A refund may be approved by the board for any period for which a waiver has been granted under Section 6488 if a claim for refund is filed with the board before the expiration of the waiver period.",
    "(e) In all other instances where the due date specified in subdivision (a) conflicts with a due date specified in Chapter 5 (commencing with Section 6451), Chapter 6 (commencing with Section 6701), Chapter 7 (commencing with Section 6901), and Chapter 8 (commencing with Section 7051) of Part 1, the due date specified in subdivision (a) shall be substituted for any due date specified in those chapters, and periods running from or to, or otherwise based on, the otherwise applicable due date shall be adjusted accordingly."]
  -- CA:7288.1@RTC7288.1.199110242
  | .secCA_7288_1_RTC7288_1_199110242 =>
    ["A local public finance authority shall be established for the purpose of financing drug abuse prevention, crime prevention, health care services, and public education in any county if either, or both, of the following occur:",
    "(a) The county board of supervisors adopts a resolution declaring its intent to propose an increase in the transactions and use tax in the county pursuant to this chapter.",
    "(b) The county superintendent of schools receives resolutions from a majority of the governing boards of the school districts in the county declaring their intent to propose an increase in the transactions and use tax in the county pursuant to this chapter."]
  -- CA:7288.2@RTC7288.2.199110242
  | .secCA_7288_2_RTC7288_2_199110242 =>
    ["The local public finance authority shall be governed by a board of directors. The board of directors shall consist of the following members:",
    "(a) Five members of the county boards of supervisors.",
    "(b) Five members of governing boards of school districts in the county.",
    "(1) Governing board members shall be selected in a manner determined by the county board of education, provided that:",
    "(A) If there are five or more school districts in the county, no school district shall have more than one member on the board of directors.",
    "(B) If there are fewer than five school districts in the county, each school district shall have at least one member on the board of directors.",
    "(2) For purposes of this subdivision, the county office of education shall be deemed to be a school district."]
  -- CA:7288.3@RTC7288.3.20012517
  | .secCA_7288_3_RTC7288_3_20012517 =>
    ["A local public finance authority may adopt an ordinance imposing, for the authority’s general purpose, a transactions and use tax that conforms with Part 1.6 (commencing with Section 7251) at a rate of 0.25 percent, or a multiple thereof, if all of the following requirements are met:",
    "(a) The ordinance specifies how the proceeds of the tax will be allocated among drug abuse prevention, crime prevention, health care services, and public education purposes. Funds allocated for public education purposes shall be governed by Chapter 8 (commencing with Section 42400) of Part 24 of Division 3 of Title 2 of the Education Code.",
    "(b) The ordinance proposing the tax is approved by a two-thirds vote of the board of directors of the authority, provided that the two-thirds majority includes at least three of the members described in subdivision (a) of Section 7288.2, and at least three of the members described in subdivision (b) of Section 7288.2.",
    "(c) The ordinance proposing the tax is approved by two-thirds of the qualified voters of the county voting on the measure."]
  -- CA:7288.4@RTC7288.4.199110242
  | .secCA_7288_4_RTC7288_4_199110242 =>
    ["(a) A local public finance authority may exercise all powers necessary to perform the collection, administration, and allocation duties with respect to the transactions and use tax in a manner consistent with Part 1.6 (commencing with Section 7251).",
    "(b) With respect to the approval by the voters of an ordinance specified in Section 7288.3, if the ordinance so requests, the county shall call a special election for that purpose to be held on a date not less than 88 nor more than 103 days after the ordinance is adopted by the board of directors of the local public finance authority.",
    "(c) The county shall be reimbursed by the local public finance authority for all costs of conducting elections for purposes of imposing a transactions and use tax pursuant to this chapter. In the event the ordinance imposing the tax is adopted by the voters, the costs of conducting the election may be reimbursed from the proceeds of the tax. In the event the ordinance imposing the tax is not adopted by the voters, the costs of conducting the election shall be reimbursed by the local agencies within the county in proportion to the revenues each agency would have received if the ordinance had been adopted, during the first year following adoption of the ordinance.",
    "(d) Notwithstanding any other provision of law, the imposition and collection of any tax approved by the voters at an election held pursuant to this chapter shall commence no sooner than the first day of the first calendar quarter commencing more than 90 days after the election results are certified by the county registrar."]
  -- CA:7288.6@RTC7288.6.199110242
  | .secCA_7288_6_RTC7288_6_199110242 =>
    ["No tax imposed pursuant to this chapter shall become operative before the later of the following dates:",
    "(a) January 1, 1993.",
    "(b) The date that Sections 6051.5 and 6201.5 cease to be operative pursuant to those sections."]
  -- CA:7202@RTC7202.200324.16
  | .secCA_7202_RTC7202_200324_16 =>
    ["The sales tax portion of any sales and use tax ordinance adopted under this part shall be imposed for the privilege of selling tangible personal property at retail, and shall include provisions in substance as follows:",
    "(a) A provision imposing a tax for the privilege of selling tangible personal property at retail upon every retailer in the county at the rate of 11/4 percent of the gross receipts of the retailer from the sale of all tangible personal property sold by that person at retail in the county.",
    "(b) Provisions identical to those contained in Part 1 (commencing with Section 6001), insofar as they relate to sales taxes, except that the name of the county as the taxing agency shall be substituted for that of the state and that an additional seller’s permit shall not be required if one has been or is issued to the seller under Section 6067.",
    "(c) A provision that all amendments subsequent to the effective date of the enactment of Part 1 (commencing with Section 6001) relating to sales tax and not inconsistent with this part, shall automatically become a part of the sales tax ordinance of the county.",
    "(d) A provision that the county shall contract prior to the effective date of the county sales and use tax ordinances with the State Board of Equalization to perform all functions incident to the administration or operation of the sales and use tax ordinance of the county. Any such contract shall contain a provision that the county agrees to comply with the provisions of Article 11 (commencing with Section 29530) of Chapter 2 of Division 3 of Title 3 of the Government Code.",
    "(e) A provision that the ordinance may be made inoperative not less than 60 days, but not earlier than the first day of the calendar quarter, following the county’s lack of compliance with Article 11 (commencing with Section 29530) of Chapter 2 of Division 3 of Title 3 of the Government Code or following an increase by any city within the county of the rate of its sales or use tax above the rate in effect at the time the county ordinance was enacted.",
    "(f) A provision that the amount subject to tax shall not include the amount of any sales tax or use tax imposed by the State of California upon a retailer or consumer.",
    "(g) A provision that there is exempted from the sales tax 80 percent, and on and after July 1, 2004, until the rate modifications in subdivision (a) of Section 7203.1 cease to apply, 75 percent, of the gross receipts from the sale of tangible personal property, other than fuel or petroleum products, to operators of aircraft to be used or consumed principally outside the county in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government.",
    "(h) A provision that any person subject to a sales and use tax under the county ordinance shall be entitled to credit against the payment of taxes due under that ordinance the amount of sales and use tax due to any city in the county; provided that the city sales and use tax is levied under an ordinance including provisions in substance as follows:",
    "(1) A provision imposing a tax for the privilege of selling tangible personal property at retail upon every retailer in the city at the rate of 1 percent or less of the gross receipts of the retailer from the sale of all tangible personal property sold by that person at retail in the city and a use tax of 1 percent or less of purchase price upon the storage, use or other consumption of tangible personal property purchased from a retailer for storage, use or consumption in the city.",
    "(2) Provisions identical to those contained in Part 1 (commencing with Section 6001), insofar as they relate to sales and use taxes, except that the name of the city as the taxing agency shall be substituted for that of the state (but the name of the city shall not be substituted for the word “state” in the phrase “retailer engaged in business in this state” in Section 6203 nor in the definition of that phrase in Section 6203) and that an additional seller’s permit shall not be required if one has been or is issued to the seller under Section 6067.",
    "(3) A provision that all amendments subsequent to the effective date of the enactment of Part 1 (commencing with Section 6001) relating to sales and use tax and not inconsistent with this part, shall automatically become a part of the sales and use tax ordinance of the city.",
    "(4) A provision that the city shall contract prior to the effective date of the city sales and use tax ordinance with the State Board of Equalization to perform all functions incident to the administration or operation of the sales and use tax ordinance of the city which shall continue in effect so long as the county within which the city is located has an operative sales and use tax ordinance enacted pursuant to this part.",
    "(5) A provision that the storage, use or other consumption of tangible personal property, the gross receipts from the sale of which has been subject to sales tax under a sales and use tax ordinance enacted in accordance with this part by any city and county, county, or city in this state, shall be exempt from the tax due under this ordinance.",
    "(6) A provision that the amount subject to tax shall not include the amount of any sales tax or use tax imposed by the State of California upon a retailer or consumer.",
    "(7) A provision that there are exempted from the computation of the amount of the sales tax the gross receipts from the sale of tangible personal property to operators of aircraft to be used or consumed principally outside the city in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government.",
    "(8) A provision that, in addition to the exemptions provided in Sections 6366 and 6366.1, the storage, use, or other consumption of tangible personal property purchased by operators of aircraft and used or consumed by the operators directly and exclusively in the use of the aircraft as common carriers of persons or property for hire or compensation under a certificate of public convenience and necessity issued pursuant to the laws of this state, the United States, or any foreign government is exempt from the use tax."]
  -- CA:7203.1@RTC7203.1.200461010
  | .secCA_7203_1_RTC7203_1_200461010 =>
    ["(a) Notwithstanding any other provision of law, during the revenue exchange period only, the authority of a county or a city under this part to impose a tax rate as specified in an ordinance adopted pursuant to Sections 7202 and 7203 is suspended, and the tax rate to be applied instead during that period under any ordinance as so adopted is the applicable of the following:",
    "(1) In the case of a county, 1 percent.",
    "(2) In the case of a city, three-quarters of 1 percent or less.",
    "(b) For purposes of this section, “revenue exchange period” means the period on and after July 1, 2004, and before the first day of the first calendar quarter commencing more than 90 days following a notification to the board by the Director of Finance pursuant to subdivision (b) of Section 99006 of the Government Code.",
    "(c) Subdivision (a) is a self-executing provision that operates without regard to any decision or act on the part of any local government. A change in a local general tax rate resulting from either the rate limitations applied by subdivision (a) or the end of the revenue exchange period is not subject to voter approval under either statute or Article XIIIC of the California Constitution.",
    "(d) Existing tax exchange or revenue sharing agreements, entered into prior to the operative date of this section, between local agencies or between local agencies and nonlocal agencies shall be deemed to be temporarily modified to account for the reduction in sales and use tax revenues resulting from this section, with those reduced revenues to be replaced as may otherwise be provided by law."]
  -- CA:7203@RTC7203.200324.18
  | .secCA_7203_RTC7203_200324_18 =>
    ["The use tax portion of any sales and use tax ordinance adopted under this part shall impose a complementary tax upon the storage, use or other consumption in the county of tangible personal property purchased from any retailer for storage, use or other consumption in the county. That tax shall be at the rate of 11/4 percent of the sales price of the property whose storage, use or other consumption is subject to the tax and shall include:",
    "(a) Provisions identical to the provisions contained in Part 1 (commencing with Section 6001), other than Section 6201 insofar as those provisions relate to the use tax, except that the name of the county as the taxing agency enacting the ordinance shall be substituted for that of the state (but the name of the county shall not be substituted for the word “state” in the phrase “retailer engaged in business in this state” in Section 6203 nor in the definition of that phrase in Section 6203).",
    "(b) A provision that all amendments subsequent to the date of such ordinance to the provisions of the Revenue and Taxation Code relating to the use tax and not inconsistent with this part shall automatically become a part of the ordinance.",
    "(c) A provision that the storage, use or other consumption of tangible personal property, the gross receipts from the sale of which has been subject to sales tax under a sales and use tax ordinance enacted in accordance with this part by any city and county, county, or city in this state, shall be exempt from the tax due under this ordinance.",
    "(d) A provision that the amount subject to tax shall not include the amount of any sales tax or use tax imposed by the State of California upon a retailer or consumer.",
    "(e) A provision that, in addition to the exemptions provided in Sections 6366 and 6366.1, the storage, use, or other consumption of tangible personal property, other than fuel or petroleum products, purchased by operators of aircraft and used or consumed by the operators directly and exclusively in the use of the aircraft as common carriers of persons or property for hire or compensation under a certificate of public convenience and necessity issued pursuant to the laws of this state, the United States or any foreign government is exempt from 80 percent of the use tax, and on and after July 1, 2004, until the rate modifications in subdivision (a) of Section 7203.1 cease to apply, exempt from 75 percent of the use tax."]
  -- CA:7205.1@RTC7205.1.200277542
  | .secCA_7205_1_RTC7205_1_200277542 =>
    ["(a) Notwithstanding any other provision of law, in connection with any use tax imposed pursuant to this part with respect to the lease (as described in Sections 371 and 372 of the Vehicle Code) of a new or used motor vehicle as defined in subdivision (d), by a dealer or leasing company, the place of use for the reporting and transmittal of the use tax shall be determined as follows:",
    "(1) If the lessor is a California new motor vehicle dealer (as defined in Section 426 of the Vehicle Code), or a leasing company, the place of use of the leased vehicle shall be deemed to be the city in which the lessor’s place of business (as defined in Section 7205 and the regulations promulgated thereunder) is located.",
    "(2) If a lessor, who is not a person described in paragraph (1), purchases the vehicle from a person as so described, the place of use of the leased vehicle shall be deemed to be the city in which the place of business (as defined in Section 7205 and the regulations promulgated thereunder) of the person from whom the lessor purchases the vehicle is located.",
    "(3) The place of use as determined by this subdivision shall be the place of use for the duration of the lease contract, notwithstanding the fact that the lessor may sell the vehicle and assign the lease contract to a third party.",
    "(b) Except as described in subdivision (a), this section shall not apply if the dealer or leasing company entering into the lease agreement is located outside of California.",
    "(c) (1) The provisions of this section that are applicable to a California new motor vehicle dealer shall apply to lease transactions entered into on or after January 1, 1996.",
    "(2) The provisions of this section, applicable to a leasing company, shall apply to lease transactions entered into on or after January 1, 1999.",
    "(d) As used in this section, the following definitions shall apply:",
    "(1) “City” means a city, city and county, or county.",
    "(2) “Motor vehicle” means any self-propelled passenger vehicle (other than a house car) or pickup truck rated less than one ton.",
    "(3) “Leasing company” means a motor vehicle dealer (as defined in Section 285 of the Vehicle Code), that complies with all of the following:",
    "(A) The dealer originates lease contracts, described in subdivision (a), that are continuing sales and purchases.",
    "(B) The dealer does not sell or assign those lease contracts that it originates in accordance with subparagraph (A).",
    "(C) (i) The dealer has annual motor vehicle lease receipts of fifteen million dollars ($15,000,000) or more per location.",
    "(ii) For purposes of this subparagraph, only those periodic payments required by the lease shall be considered in determining whether a lessor has annual receipts of fifteen million dollars ($15,000,000) or more. Amounts received by lessors attributable to capitalized cost reductions or amounts paid by a lessee upon his or her exercising an option shall not be considered in determining whether a lessor has annual lease receipts of fifteen million dollars ($15,000,000) or more.",
    "(e) If the lessor is not a dealer described in paragraph (1) of subdivision (a), or a person who is described in paragraph (2) of subdivision (a) as purchasing from a dealer, the use tax shall be reported to and distributed through the countywide pool of the county in which the lessee resides."]
  -- CA:7204.03@RTC7204.03.20053911
  | .secCA_7204_03_RTC7204_03_20053911 =>
    ["(a) Notwithstanding any other provision of this part, in the case of retail sales of jet fuel that are consummated at the point of delivery of that jet fuel to an aircraft at a multijurisdictional airport, the sales tax revenues collected by the board pursuant to this part with respect to those sales shall be transmitted by the board in accordance with subdivision (b). For purposes of this section, a “multijurisdictional airport” is an airport that is owned or operated by a city, county, or city and county that meets both of the following conditions:",
    "(1) The owning or operating city, county, or city and county imposes a local sales tax pursuant to an ordinance adopted pursuant to this part.",
    "(2) The owning or operating city, county, or city or county is different from the city, county, or city and county in which the airport is located.",
    "(b) (1) Except as provided in paragraph (2), the sales taxes collected by the board pursuant to this part with respect to retail sales of jet fuel described in subdivision (a) shall be transmitted by the board in accordance with the following:",
    "(A) One-half to the county or city and county in which the point of delivery to the aircraft is located, less the amount transmitted to a city pursuant to subparagraph (B), if any; and one-half to the county or city and county that owns or operates the airport or to the county in which the city that owns or operates the airport is located, less the amount transmitted to a city pursuant to subparagraph (C), if any.",
    "(B) If the multijurisdictional airport is located in a city imposing a local sales tax pursuant to an ordinance adopted pursuant to this part, the board shall transmit to that city that amount of sales taxes collected by the board with respect to retail sales of fuel described in subdivision (a) that is based on 50 percent of the rate set by that city’s ordinance.",
    "(C) If the multijurisdictional airport is owned or operated by a city imposing a local sales tax pursuant to an ordinance adopted pursuant to this part, the board shall transmit to that city that amount of sales taxes collected by the board with respect to retail sales of fuel described in subdivision (a) that is based on 50 percent of the rate set by that city’s ordinance.",
    "(2) Notwithstanding paragraph (1), both of the following shall apply:",
    "(A) In the case of retail sales of jet fuel as described in subdivision (a) that are consummated at San Francisco International Airport, one-half of the sales taxes collected by the board pursuant to this part with respect to those sales shall be transmitted by the board to the City and County of San Francisco, and one-half of the sales taxes collected by the board pursuant to this part with respect to those sales shall be transmitted by the board to the County of San Mateo.",
    "(B) In the case of retail sales of jet fuel as described in subdivision (a) that are consummated at Ontario International Airport, the board shall transmit sales taxes collected by the board pursuant to this part with respect to those sales in accordance with both of the following:",
    "(i) All of the sales taxes that are derived from a local sales tax rate imposed by the City of Ontario shall be transmitted to that city.",
    "(ii) All of the sales taxes that are derived from a local sales tax rate imposed by the County of San Bernardino shall be allocated to that county."]
  -- CA:7213@RTC7213.20248421
  | .secCA_7213_RTC7213_20248421 =>
    ["(a) For purposes of this section:",
    "(1) “Local agency” has the same meaning as defined in Section 53084.5 of the Government Code.",
    "(2) “Rebated sales and use tax revenues” means any direct or indirect payment, transfer, diversion, or rebate of any tax revenue resulting from the imposition of a sales and use tax under this chapter to any person pursuant to an agreement.",
    "(b) (1) Notwithstanding Section 7056, a local agency shall publish on its internet website, on or before April 30 of each year, the information submitted to the department pursuant to subdivision (d).",
    "(2) (A) A hyperlink to an internet web page containing the information submitted to the department pursuant to subdivision (d) shall be present and visible on the home page of the local agency’s internet website at all times.",
    "(B) If a local agency maintains an internet web page containing information about the local agency’s economic development subsidies, including, but not limited to, the information required pursuant to Sections 53083 and 53083.1 of the Government Code, the local agency may include the information submitted to the department pursuant to subdivision (d) on that internet web page.",
    "(c) A local agency that has not directly or indirectly paid, transferred, diverted, or rebated any sales and use tax revenues pursuant to an agreement in the immediately preceding fiscal year shall, by April 30, report this fact to the department in a form and manner prescribed by the department and shall be exempt from the posting requirement outlined in subdivision (b).",
    "(d) Notwithstanding Section 7056, on or before April 30 of each year, for each agreement that resulted in rebated sales and use tax revenue during the immediately preceding fiscal year, a local agency shall report to the department, in a form and manner prescribed by the department, the following information:",
    "(1) The name or names of any parties to the agreement.",
    "(2) The total dollar amount of rebated sales and use tax revenues received by each party to the agreement on or after the date of the execution of the agreement through and including June 30 of the fiscal year immediately preceding the date of the report.",
    "(3) The total dollar amount of rebated sales and use tax revenues received by each party to the agreement during the fiscal year immediately preceding the date of the report.",
    "(4) The date on which the agreement was originally executed, and the date on which the agreement terminated or will terminate, absent any renewal.",
    "(5) The percentage of a retailer’s sales and use taxes, if any, used to calculate or otherwise determine the rebated sales and use tax revenues received by each party to the agreement.",
    "(6) The percentage of a retailer’s sales and use taxes, if any, used to calculate or otherwise determine the rebated sales and use tax revenues received by any other person that is not a party to the agreement.",
    "(e) (1) (A) (i) If a local agency fails to timely provide the information required pursuant to subdivision (c) or (d), or fails to publish information to its internet website pursuant to subdivision (b), the department shall notify the local agency by certified mail that it has 45 days from the mailing of the notice to provide or publish the required information or submit a statement to the department, in the form and manner prescribed by the department, explaining why it is unable to provide or publish the required information within the 45-day period.",
    "(ii) (I) If a local agency provides a statement pursuant to clause (i), the department may extend the 45-day period to provide or publish the required information by 30 days if the local agency demonstrates that the failure to timely comply with the applicable requirement was due to reasonable cause and circumstances beyond the local agency’s control, occurred notwithstanding the exercise of ordinary care, and occurred in the absence of willful neglect. The department shall not grant an extension for a local agency based on the local agency’s claim that the information is confidential.",
    "(II) If the department grants an extension pursuant to subclause (I), the department shall notify the local agency by certified mail that it has 30 days to provide or publish the required information commencing on the next business day following the expiration of the 45-day period provided in clause (i).",
    "(III) If the department declines to grant an extension pursuant to subclause (I), the local agency shall provide or publish the required information within 10 days after the department notifies the local agency by certified mail that it has denied the extension.",
    "(iii) The notice shall be addressed to the person authorized to receive confidential data at the local agency’s address as it appears in the department’s records. The mailing of the notice shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(B) If a local agency fails to provide or publish the information within the applicable period determined pursuant to subparagraph (A), the department may impose a penalty for each day after expiration of the applicable period the local agency fails to provide or publish the information, up to 365 days after the expiration of the applicable period, as follows:",
    "(i) For days one to 180, inclusive, one thousand dollars ($1,000) per day.",
    "(ii) For days 181 to 365, inclusive, four thousand dollars ($4,000) per day.",
    "(2) The provisions of Chapter 4 (commencing with Section 55121) of Part 30 apply with respect to the collection of the penalties imposed pursuant to this subdivision.",
    "(3) All amounts required to be paid pursuant to paragraph (1), less adjustments and costs of administration, shall be deposited into the General Fund.",
    "(f) Notwithstanding Section 7056, on or before June 1, 2025, and annually thereafter, the department shall publish on its internet website the information submitted pursuant to subdivision (d).",
    "(g) The department may prescribe, adopt, and enforce regulations relating to the administration and enforcement of this section. Until January 1, 2026, the department may prescribe, adopt, and enforce any emergency regulations as necessary to implement, administer, and enforce its duties under this section. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption and readoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption and may be readopted in accordance with subdivision (h) of Section 11346.1 of the Government Code."]
  -- CA:7231@RTC7231.19976526
  | .secCA_7231_RTC7231_19976526 =>
    ["(a) This chapter may be cited as the Motor Carriers of Property Permit Fee Act.",
    "(b) The Legislature finds and declares that a safe and efficient transportation system is essential to the welfare of the state, and an important part of the system is service rendered by motor carriers of property."]
  -- CA:7232@RTC7232.2007661
  | .secCA_7232_RTC7232_2007661 =>
    ["(a) Every motor carrier of property shall annually pay a permit fee to the Department of Motor Vehicles. The fees contained in this section are due and shall be paid by each carrier at the time of application for an initial motor carrier permit, and upon annual renewal, with the Department of Motor Vehicles, pursuant to the Motor Carriers of Property Permit Act, as set forth in Division 14.85 (commencing with Section 34600) of the Vehicle Code. The Department of Motor Vehicles may, upon initial application for a motor carrier permit, assign an expiration date not less than six months, nor more than 18 months, from date of application, and may charge one-twelfth of the annual fee for each month covered by the initial permit. The fee paid by each motor carrier of property shall be based on the number of commercial motor vehicles operated in California by the motor carrier of property.",
    "(b) As used in this chapter, “motor carrier of property” means any person who operates any commercial motor vehicle as defined in subdivision (d). “Motor carrier of property” does not include a household goods carrier, as defined in Section 5109 of the Public Utilities Code, a household goods carrier transporting used office, store, and institution furniture and fixtures under its household goods carrier permits pursuant to Section 5137 of the Public Utilities Code, persons providing only transportation of passengers, or a passenger stage corporation transporting baggage and express upon a passenger vehicle incidental to the transportation of passengers.",
    "(c) As used in this chapter, “for-hire motor carrier of property” means a motor carrier of property, as defined in subdivision (b), who transports property for compensation.",
    "(d) As used in this chapter, “commercial motor vehicle” means any self-propelled vehicle listed in subdivisions (a), (b), (f), (g), and (k) of Section 34500 of the Vehicle Code, any motor truck of two or more axles that is more than 10,000 pounds gross vehicle weight rating, and any other motor vehicle used to transport property for compensation. “Commercial motor vehicle” does not include vehicles operated by household goods carriers, as defined in Section 5109 of the Public Utilities Code, vehicles operated by household goods carriers to transport used office, store, and institution furniture and fixtures under their household goods carrier permit pursuant to Section 5137 of the Public Utilities Code, pickup trucks as defined in Section 471 of the Vehicle Code, two-axle daily rental trucks with gross vehicle weight ratings less than 26,001 pounds when operated in noncommercial use or a motor truck or two-axle truck trailer operated in noncommercial use with a gross vehicle weight rating (GVWR) of less than 26,001 pounds used solely to tow a camp trailer, trailer coach, fifth wheel travel trailer, or utility trailer.",
    "(e) The “number of commercial motor vehicles operated by the motor carrier of property” as used in this section means all of the commercial motor vehicles owned, registered to, or leased by the carrier. For interstate and foreign motor carriers of property the fees set forth in subdivision (a) shall be apportioned based on the percentage of fleet miles traveled in California in intrastate commerce. In the absence of records to establish intrastate fleet miles, the fees set forth in subdivision (a) shall be apportioned on total fleet miles traveled in California.",
    "(f) For purposes of this chapter, “private carrier” means a motor carrier of property, as defined in subdivision (b), who does not transport any goods or property for compensation.",
    "(g) (1) Fees contained in this chapter shall not apply to a motor carrier of property while engaged solely in interstate or foreign transportation of property by motor vehicle. A motor carrier of property shall not engage in any interstate or foreign transportation of property for compensation by motor vehicle on any public highway in this state without first having registered the operation with the Department of Motor Vehicles or with the carrier’s base registration state, if other than California, as determined in accordance with final regulations issued pursuant to the Federal Unified Carrier Registration Act of 2005 (P.L.109-59). To register with the Department of Motor Vehicles, carriers specified in this subdivision shall comply with the following:",
    "(A) When the operation requires authority from the Federal Motor Carrier Safety Administration under the Federal Unified Carrier Registration Act of 2005 (P.L.109-59), or authority from another federal regulatory agency, a copy of that authority shall be filed with the initial application for registration. A copy of any additions or amendments to the authority shall be filed with the Department of Motor Vehicles.",
    "(B) If the operation does not require authority from the Federal Motor Carrier Safety Administration under the Federal Unified Carrier Registration Act of 2005 (P.L.109-59), or authority from another federal regulatory agency, an affidavit of that exempt status shall be filed with the application for registration.",
    "(2) The Department of Motor Vehicles shall grant registration upon the filing of the application pursuant to applicable law and the payment of any applicable fees, subject to the carrier’s compliance with this chapter.",
    "(3) This subdivision does not apply to household goods carriers, as defined in Section 5109 of the Public Utilities Code, and motor carriers engaged in the transportation of passengers for compensation."]
  -- CA:7234@RTC7234.1996104248
  | .secCA_7234_RTC7234_1996104248 =>
    ["(a) The uniform business license tax fee imposed by this chapter is in lieu of all city, county, or city and county excise or license taxes of any kind, character, or description whatever, upon the transportation business of any for-hire motor carrier of property.",
    "(b) This section does not prohibit the imposition by any city, county, or city and county, of any excise or license tax authorized under Division 2 (commencing with Section 6001)."]
  -- CA:7235@RTC7235.20135002
  | .secCA_7235_RTC7235_20135002 =>
    ["(a) The Safety Fee and Carrier Inspection Fee imposed by this chapter shall be paid by all motor carriers of property, as defined in Section 34601 of the Vehicle Code.",
    "(b) This section shall become operative on January 1, 2016."]
  -- CA:7236@RTC7236.20135004
  | .secCA_7236_RTC7236_20135004 =>
    ["(a) Uniform business license tax fee payments collected by the Department of Motor Vehicles pursuant to Section 7232 shall be deposited in the State Treasury to the credit of the General Fund. All other funds collected by the Department of Motor Vehicles pursuant to Section 7232 shall be deposited in the State Treasury to the credit of the Motor Vehicle Account in the State Transportation Fund. The following fees shall be paid to the department:",
    "(1) For-hire motor carriers of property shall pay, according to the schedule in subdivision (c), fees indicated as the safety fee, Carrier Inspection Fee, and uniform business license tax fee, based on the size of their motor vehicle fleet.",
    "(2) (A) Private carriers of property with a fleet size of 10 or less motor vehicles shall pay a safety fee of thirty-five dollars ($35). Private carriers of property with a fleet size of 11 or more motor vehicles shall pay, according to the schedule in subdivision (c), fees indicated as the safety fee, based on the size of their motor vehicle fleet. Any carrier that does not pay a uniform business license tax fee shall not operate as a for-hire motor carrier.",
    "(B) Private carriers of property shall pay, according to the schedule of fees in subdivision (c), fees indicated as the carrier inspection fee based on the size of the motor vehicle fleet.",
    "(b) “Fleet size” as used in this section, does not include vehicles described in subdivision (e) of Section 34500.",
    "(c) (1) A seasonal permit may be issued to a motor carrier of property upon payment of fees indicated as the safety fee and one-twelfth of the fee indicated as the uniform business license tax fee, rounded to the next dollar, for each month the permit is valid. The original seasonal permit shall be valid for a period of not less than six months, and may be renewed upon payment of a five-dollar ($5) fee, and one-twelfth of the fee indicated as a uniform business license tax fee for each additional month of operation.",
    "Fleet—Size Commercial Vehicles Fee | Safety Fee | Uniform Business License Tax | Carrier Inspection Fee 1 $60 | $60 | $130 2-4 | 75 | 125 | 152 5-10 | 200 | 275 | 252 11-20 | 240 | 470 | 573 21-35 | 325 | 650 | 743 36-50 | 430 | 880 | 961 51-100 | 535 | 1,075 | 1,112 101-200 | 635 | 1,300 | 1,463 201-500 | 730 | 1,510 | 1,512 501-1,000 | 830 | 1,715 | 1,600 1,001-2,000 | 930 | 1,900 | 1,800 2,001-over | 1,030 | 2,000 | 2,114",
    "(2) Notwithstanding the fee schedule in paragraph (1), except for the carrier inspection fee, motor carriers of property with 10 or fewer trucks shall not pay fees higher than they would have paid under the fee schedule applicable as of January 1, 1996.",
    "(d) Failure to pay fees required by this section, within the appropriate timeframe, shall result in additional delinquent fees as follows:",
    "(1) For a delinquency period of more than 30 days and less than one year, the penalty is 60 percent of the required fee.",
    "(2) For a delinquency period of one to two years, the penalty is 80 percent of the required fee.",
    "(3) For a delinquency period of more than two years, the penalty is 160 percent of the required fee.",
    "(e) Funds derived from safety fees, including delinquency fees, shall remain in the Motor Vehicle Account in the State Transportation Fund and shall be available for appropriation by the Legislature to cover costs incurred by the Department of Motor Vehicles and the Department of the California Highway Patrol in regulating and inspecting motor carriers of property pursuant to Division 14.8 (commencing with Section 34500) and Division 14.85 (commencing with Section 34600) of the Vehicle Code.",
    "(f) All Carrier Inspection Fees, including delinquency fees, collected pursuant to this section shall be deposited in the Motor Vehicle Account in the State Transportation Fund. An amount equal to the Carrier Inspection Fees collected shall be made available for appropriation by the Legislature from the Motor Vehicle Account to the department for the purpose of conducting truck terminal inspections and roadside safety inspections required by Section 34514 of the Vehicle Code.",
    "(g) It is the intent of the Legislature that the fee schedule established in subdivision (c) shall not discriminate against small fleet or individual vehicle operators or result in a disproportionate share of those fees being assigned to small fleet or individual vehicle operators. It is further the intent of the Legislature that the amount made available for appropriation pursuant to subdivision (f) shall fully defray the costs of the department for the purposes of the truck terminal inspections conducted pursuant to Section 34501.12 of the Vehicle Code and roadside safety inspections required by Section 34514 of the Vehicle Code.",
    "(h) Commencing January 30, 2017, and every five years thereafter, the Department of the California Highway Patrol shall report to the Department of Motor Vehicles the amount that the Department of the California Highway Patrol expended in the previous fiscal year to conduct the inspections and otherwise administer the requirements of Section 34501.12 and 34514 of the Vehicle Code. The Department of Motor Vehicles shall compare this amount to the revenue it collected, net of its collection costs, during the same fiscal year from carrier inspection fees received pursuant to this section. Based on this comparison, the Department of Motor Vehicles shall, effective July 1, 2017, and every five years thereafter, adjust the carrier inspection fee specified in subdivision (c) to ensure that the net revenues from the carrier inspection fee are sufficient to cover the Department of the California Highway Patrol’s reasonable costs for the activities described in this subdivision.",
    "(i) This section shall become operative on January 1, 2016."]
  -- CA:7204.2@RTC7204.2.19928025
  | .secCA_7204_2_RTC7204_2_19928025 =>
    ["(a)The State Board of Equalization shall continue to negotiate a settlement with the government of the United States relating to the amount and repayment of the sales tax refund liability of the state and local agencies pursuant to the court decision in Aerospace Corporation v. State Board of Equalization, 218 Cal. App. 3d 1300. To the maximum extent possible, the board shall include in the settlement agreement a provision that, upon adoption of the settlement agreement between the board and the government of the United States, the board, the government of the United States, and the aerospace contractors affected by the court’s decision in Aerospace Corporation v. State Board of Equalization shall cease to incur any further costs associated with the audit of claims for sales tax refunds, and the repayment of the sales tax refund by local agencies shall be made on or after July 1, 1993, through deductions in sales and use tax transmittals to cities and counties pursuant to a method to be determined as specified in subdivisions (b) and (c), respectively, or pursuant to the formula determined by the board as specified in subdivision (e).",
    "(b) (1) The State Board of Equalization shall establish a Cities Task Force on Aerospace Refunds. The task force shall be appointed by the League of California Cities. The task force shall meet regularly for the purpose specified in paragraph (2).",
    "(2) The task force shall be responsible for establishing a method for the distribution of the sales tax refund liability among cities in the state arising from the court decision in Aerospace Corporation v. State Board of Equalization, 218 Cal. App. 3d 1300.",
    "(3) On or before April 1, 1993, the task force shall submit to the board its recommendation of the method for the distribution of the sales tax refund liability among cities associated with the Aerospace Corporation case.",
    "(4) The board shall adopt the recommendation of the task force and implement the method contained in the recommendation for making the deduction from city sales and use tax transmittals effective July 1, 1993.",
    "(5) If the task force fails to submit its recommendation to the board as specified in paragraph (3), the board shall implement the formula specified in subdivision (e) to govern the distribution of deductions of sales and use tax transmittals among cities effective July 1, 1993.",
    "(c) (1) The State Board of Equalization shall establish a Counties Task Force on Aerospace Refunds. The task force members shall be appointed by the California State Association of Counties. The task force shall meet regularly for the purpose specified in paragraph (2).",
    "(2) The task force shall be responsible for establishing a method for the distribution of the sales tax refund liability among counties in the state arising from the court decision in Aerospace Corporation v. State Board of Equalization, 218 Cal. App. 3d 1300.",
    "(3) On or before April 1, 1993, the task force shall submit to the board its recommendation of the method for the allocation of the sales tax refund liability among counties associated with the Aerospace Corporation case.",
    "(4) The board shall adopt the recommendation of the task force and implement the method contained in the recommendation for making the deduction from county sales and use tax transmittals effective July 1, 1993.",
    "(5) If the task force fails to submit its recommendation to the board as specified in paragraph (3), the board shall implement the formula as specified in subdivision (e) to govern the distribution of deductions of sales and use tax transmittals among counties effective July 1, 1993.",
    "(d) The deductions from the sales and use tax transmittals pursuant to the methods established pursuant to subdivisions (b) and (c) shall, in the aggregate, equal the amount of the refund required of cities and counties by the Aerospace Corporation court decision.",
    "(e) (1) If, on or before April 1, 1993, the Cities Task Force on Aerospace Refunds or the Counties Task Force on Aerospace Refunds does not submit its recommendation to the board for distributing the deductions from the sales and use tax transmittals among cities and counties, respectively, the board shall use the formula specified in this subdivision to govern the distribution among cities and counties.",
    "(2) With regard to transmittals to each city, county, and city and county pursuant to Section 7204, the board, on or after July 1, 1993, shall deduct from the transmittals those refunds required to be paid as a result of the decision in Aerospace Corporation v. State Board of Equalization. Refunds of local taxes attributable to the Aerospace decision shall be allocated based on the following calculations:",
    "(A) In the case of a contractor with a single business location in this state:",
    "",
    "A=A1(X*L)",
    "B=B1[(X*L)]*Y1",
    "C=C1[(X*L)]*Y2",
    "D=D1[(X*L)]*Y3",
    "",
    "(B) In the case of a contractor with multiple business locations in this state:",
    "",
    "A=A1(X*M)*L",
    "B=B1[(X*M)*L]*Y1",
    "C=C1[(X*M)*L]*Y2",
    "D=D1[(X*M)*L]*Y3",
    "",
    "(3) The formula or formulas specified in this section shall be used if the contractor’s business practice was such that it purchased substantially all of the property, for which it is entitled to be reimbursed as an item of indirect cost on a tax-paid basis. It shall not apply if the contractor’s business practice was such that it purchases that property without payment of tax and reported use tax on a self-accrual basis, in which case the entity where the self-accrued use tax was reported would be allocated the deduction from its sales and use tax transmittals equal to the refund required by this decision.",
    "(4) The following definitions govern the symbols used in this subdivision:",
    "A = Amount of local tax allocated to the jurisdiction of the contractor’s actual business location.",
    "B = Amount of local tax allocated to the city, county, or city and county within the same county of the contractor’s business location.",
    "C = Amount of local tax allocated to the city, county, or city and county adjoining the county of the contractor’s actual business location (adjoining counties share a common border with the county of the contractor’s actual business location).",
    "D = Amount of local tax allocated to the city, county, or city and county in all other counties, excluding amounts allocated to A, B, and C above.",
    "A1 = Percentage of tax overpaid by contractor at business location established pursuant to an analysis of completed Aerospace claims for refund.",
    "B1 = Percentage of tax overpaid by contractor in the county of the business location, excluding A above, established pursuant to an analysis of completed Aerospace claims for refund.",
    "C1 = Percentage of tax overpaid by contractor in adjoining counties of the business location established pursuant to an analysis of completed Aerospace claims for refund.",
    "D1 = Percentage of tax overpaid by contractor in all other counties, excluding B1 and C1 above, established pursuant to an analysis of completed Aerospace claims for refund.",
    "X = Pro rata share of tax plus interest overpaid by contractors based on the agreed-to total refund to the government of the United States. Contractor’s pro rata share shall be computed as follows:",
    "X = The quotient of the contractor’s computed refund divided by the total computed refund (actual and estimated), multiplied by the settlement amount.",
    "L = Local tax rate factor established pursuant to an analysis of tax rates in effect during the period of the contractor’s claim for refund.",
    "Y1 = Percentage of local tax allocated to the city, county, or city and county within the county of the contractor’s business location, excluding A above, during the period of the claim for refund established pursuant to an analysis of the board’s annual reports.",
    "Y2 = Percentage of local tax allocated to the city, county, or city and county in adjoining counties of the contractor’s business location during the period of the claim for refund as established pursuant to an analysis of the board’s annual reports.",
    "Y3 = Percentage of local tax allocated to city, county, or city and county in all other counties, excluding Y1 and Y2 above, of the contractor’s business location during the period of the claim for refund as established pursuant to an analysis of the board’s annual reports.",
    "M = Percentage of tax to be allocated to each location of a contractor with multiple locations within the state as determined by an analysis of reported taxable sales during the period of the claim for refund. This shall be computed as follows:",
    "M = The quotient of taxable sales by location divided by total taxable sales.",
    "(5) Percentages to be applied to elements A1, B1, C1, and D1 as determined by board data analysis shall be as follows:",
    "| Alameda County | Los Angeles County | Orange County A1 | 36.91% | 33.87% | 22.14% B1 | 33.49% | 54.95% | 23.15% C1 | 25.63% | 8.02% | 38.62% D1 | 3.97% | 3.16% | 16.09%",
    "| San Diego County | Santa Barbara County | Santa Clara County | (All Other Counties) A1 | 48.26% | 20.43% | 28.31% | 30.04% B1 | 16.15% | 25.97% | 35.33% | 45.22% C1 | 5.91% | 15.44% | 33.43% | 13.50% D1 | 29.68% | 38.16% | 2.93% | 11.24%",
    "(6) With regard to transmittals to districts pursuant to Section 7271, the board shall deduct from the transmittals those refunds attributable to the court decision in Aerospace Corporation v. State Board of Equalization based on the formula in paragraph (7).",
    "(7) Refunds of transaction taxes attributable to the Aerospace decision shall be allocated based on the following calculation: T=T*X.",
    "The following definitions govern the symbols used in this paragraph:",
    "T = Transit tax rate factor established pursuant to an analysis of the transit tax rates in effect at contractor’s location or locations during the claim for refund period.",
    "X = Pro rata share of tax plus interest overpaid by contractor based on the agreed-to total refund to the government of the United States. Contractor’s pro rata share shall be computed as follows:",
    "X = The quotient of contractor’s computed overpayment divided by the total overpayment (actual and estimated), multiplied by the settlement amount."]
  -- CA:253.5@RTC253.5.19741107
  | .secCA_253_5_RTC253_5_19741107 =>
    ["Any person claiming the homeowners’ property tax exemption shall submit to the assessor an affidavit, giving any information required by the board. Such information shall include, but shall not be limited to, the name of the person claiming the exemption, the address of the property, and a statement to the effect that the claimant owned and occupied the property as his principal place of residence on the lien date, or that he owns and intends to occupy the property as his principal place of residence on the next succeeding lien date.",
    "A claim for the homeowners’ exemption filed by the owner of a dwelling, as defined in Section 218, once granted for the 1974–75 fiscal year or any fiscal year thereafter, shall remain in effect until such time as title to the property changes, the owner does not occupy the home as his principal place of residence on the lien date, or the property is otherwise ineligible pursuant to the provisions of Section 218.",
    "If the exemption is lost by the owner of the property for any reason, he may file a new claim in the same manner as a new owner may file one."]
  -- CA:255@RTC255.19979413
  | .secCA_255_RTC255_19979413 =>
    ["(a) Affidavits required for exemptions named in this article, except the homeowners’ exemption, shall be filed with the assessor between the lien date and 5 p.m. on February 15.",
    "(b) Affidavits for the homeowners’ exemption except as otherwise provided in Sections 255.1, 255.2, and 275, shall be filed with the assessor any time after the claimant becomes eligible but no later than 5 p.m. on February 15.",
    "(c) Notwithstanding the provisions of subdivision (a), any claimant who has been found ineligible for the church exemption or the religious exemption may file an affidavit for a welfare exemption. Affidavits for the welfare exemption filed pursuant to this subdivision shall be filed within 15 days from the date of notification by the assessor of the claimants’ ineligibility for the church exemption or the religious exemption."]
  -- CA:255.2@RTC255.2.19916464
  | .secCA_255_2_RTC255_2_19916464 =>
    ["Notwithstanding Section 255 of the Revenue and Taxation Code, any veteran who is filing for the veteran’s exemption on his or her principal place of residence for the first time or who was found eligible for that exemption on his or her principal place of residence in the immediately preceding year and whose claim is timely filed but disallowed for the current year may, if otherwise qualified for the homeowner’s exemption, file for the homeowner’s exemption as provided herein.",
    "The assessor shall notify those applicants he or she finds ineligible for the veteran’s exemption of his or her finding and shall inform them that they have 15 days from the date of the notice to file for the homeowner’s exemption. The failure of the assessor to provide the notice required by this section shall extend the filing period for those not notified to the next lien date."]
  -- CA:255.1@RTC255.1.1971147
  | .secCA_255_1_RTC255_1_1971147 =>
    ["The assessor, whenever in his judgment good cause exists, may grant a reasonable extension of time for filing a claim for the homeowners’ property tax exemption to any claimant who has filed a timely claim, but the claim is otherwise defective because it lacks either any of the required information or the signature of the claimant.",
    "Only one extension shall be allowed to such claimant for any one filing period. No extension shall be more than six months from the due date provided for filing the claim, unless the assessor does not find and notify the claimant of the defect within a reasonable time to allow resubmission of the defective claim as corrected before the expiration of the six-month extension, in which case the assessor shall extend the permissible period for filing no more than three months from the time the defect or defects are found and the claimant is notified."]
  -- CA:275@RTC275.19979417
  | .secCA_275_RTC275_19979417 =>
    ["(a) If a claimant for the homeowners’ property tax exemption fails to file the required affidavit with the assessor by 5 p.m. on February 15 of the calendar year in which the fiscal year begins, but files that affidavit on or before the following December 10, an exemption of the lesser of five thousand six hundred dollars ($5,600) or 80 percent of the full value of the dwelling shall be granted by the assessor.",
    "(b) On claims filed pursuant to subdivision (a) after November 15, this partial homeowners’ exemption may be applied to the second installment, and if applied to the second installment, the first installment will still become delinquent on December 10 and the delinquent penalty provided for in this division will attach if the tax amount due is not paid.",
    "If this partial homeowners’ exemption is applied to the second installment and if both installments are paid on or before December 10 or if the reduction in taxes from this partial exemption exceeds the amount of taxes due on the second installment, a refund shall be made to the taxpayer upon a claim submitted by the taxpayer to the auditor."]
  -- CA:256@RTC256.1976681
  | .secCA_256_RTC256_1976681 =>
    ["(a) The affidavit for church exemption shall show that:",
    "(1) The building and equipment are used solely for religious worship.",
    "(2) The land claimed as exempt is required for the convenient use of the building.",
    "(b) Each year before the lien date, county assessors shall mail a claim form for the church exemption to all recipients of such exemption in the prior year, except where the prior recipient has transferred title to the property since the prior lien date."]
  -- CA:256.5@RTC256.5.1966147
  | .secCA_256_5_RTC256_5_1966147 =>
    ["The affidavit for the cemetery exemption shall show that:",
    "(a) The property is used or held exclusively for the burial or other permanent deposit of the human dead or for the care, maintenance or upkeep of such property or such dead, and",
    "(b) The property is not used or held for profit."]
  -- CA:256.6@RTC256.6.20036044
  | .secCA_256_6_RTC256_6_20036044 =>
    ["(a) (1) Prior to the lien date, the assessor shall annually mail a notice to every person or entity that received, in the immediately preceding fiscal year, the exemption provided by Section 204.",
    "(2) The board shall prescribe the form for the annual notice described in paragraph (1), which form shall specify the following:",
    "(A) The circumstances under which the property may be disqualified from exemption.",
    "(B) That the person or entity has a duty to inform the assessor if the property no longer qualifies for the exemption.",
    "(b) At the same time the notice described in subdivision (a) is mailed, the assessor shall include with that notice a card that may be returned to the assessor by the person or entity receiving the notice, which card shall be in the following form:",
    "To all persons and entities that have received a nonprofit cemetery exemption for the ____ fiscal year.",
    "QUESTION: Will the property to which the exemption applied in the ____ fiscal year continue to be used or held exclusively for the burial or other permanent deposit of the human dead or for the care, maintenance, or upkeep of that property or those dead in the ____ fiscal year?",
    "___ yes___ no",
    "Signature: ____________ Title: __________",
    "Failure to return this card does not constitute a waiver of this exemption as specified by the California Constitution, but may result in an onsite inspection by the assessor to verify any exempt activity."]
  -- CA:257@RTC257.20022143
  | .secCA_257_RTC257_20022143 =>
    ["(a) Any person claiming the religious exemption shall submit to the assessor an affidavit giving specific information relating to property tax exemption.",
    "(b) The affidavit shall show that:",
    "(1) The building, equipment, and land are used exclusively for religious purposes.",
    "(2) The land claimed as exempt is required for the convenient use of the building.",
    "(3) The property is owned by an entity organized and operating exclusively for religious purposes.",
    "(4) The entity is nonprofit.",
    "(5) No part of the net earnings inures to the benefit of any private individual.",
    "(c) Any exemption granted pursuant to a claim filed in accordance with this section, once granted, shall remain in effect until that time that title to the property changes or the property is no longer used for exempt purposes. Any person who is granted an exemption pursuant to a claim filed in accordance with this section shall notify the assessor by February 15 if the property becomes ineligible for the exemption.",
    "(d) Upon any indication that a religious exemption has been incorrectly allowed, the assessor shall make a redetermination of eligibility for the religious exemption. If the assessor determines that the property or any portion thereof is no longer eligible for the exemption, he or she shall immediately cancel the exemption on so much of the property as is no longer eligible for exemption.",
    "If a religious exemption has been incorrectly allowed, an escape assessment as allowed by Article 4 (commencing with Section 531) of Chapter 3 in the amount of the exemption with interest as provided in Section 506 shall be made, together with a penalty for failure to notify the assessor, where applicable, in the amount of 10 percent of the assessment, but may not exceed two hundred fifty dollars ($250) in tax liability."]
  -- CA:257.1@RTC257.1.19833123
  | .secCA_257_1_RTC257_1_19833123 =>
    ["For the 1983–84 fiscal year and fiscal years thereafter, the assessor shall annually, prior to the lien date, mail a notice to every person who received the religious exemption for the previous fiscal year.",
    "The notice shall be in a form and contain that information which the board may prescribe, and shall set forth the circumstances under which the property may no longer be eligible for exemption and advise the person of the duty to inform the assessor if the property is no longer eligible for exemption.",
    "The notice shall include a card which is to be returned to the assessor by any person who desires to maintain eligibility for the religious exemption. That card shall be in the following form:",
    "To all persons who have received a religious exemption for the ________ fiscal year. QUESTION:Will the property to which the exemption applies in the ________ fiscal year continue to be used exclusively for religious purposes in the ________ fiscal year? Yes ________ No ________ Signature:______________Title: ______________ Failure to return this card does not of itself constitute a waiver of exemption as called for by the California Constitution, but may result in onsite inspection to verify exempt activity."]
  -- CA:258@RTC258.1963244
  | .secCA_258_RTC258_1963244 =>
    ["The affidavit for the college exemption shall show that:",
    "(a) The educational institution is of collegiate grade and is not conducted for profit.",
    "(b) The grounds for which exemption is claimed are those within which its buildings are located.",
    "(c) The property for which exemption is claimed is used exclusively for the purposes of education.",
    "Any additional proof of the facts stated may be required by the assessor.",
    "The exempt grounds need not be contiguous or in one tract."]
  -- CA:259.10@RTC259.10.1974186
  | .secCA_259_10_RTC259_10_1974186 =>
    ["The affidavit for the public schools exemption shall show:",
    "(a) The owner’s name and the name of the school within the public school system that is using the property exclusively for public school purposes.",
    "(b) The terms of the agreement by which the public school obtained the use of the property. When the agreement is in writing, a copy of the document shall accompany the affidavit."]
  -- CA:256.7@RTC256.7.20036045
  | .secCA_256_7_RTC256_7_20036045 =>
    ["(a) Notwithstanding Sections 254, 256.5, and 256.6, an affidavit claiming the cemetery exemption, as provided for in subdivision (g) of Section 3 of Article XIII of the California Constitution and Section 204, is not required to be filed in order to receive the exemption for any cemetery that exists, or is discovered to exist, in the unincorporated area of a county for which the assessor is unable to identify the legal cemetery authority, as defined in Section 7018 of the Health and Safety Code, that may by law claim the exemption for that cemetery, if both of the following apply:",
    "(1) The cemetery was used by residents of the state prior to the year 1900.",
    "(2) The cemetery is no longer used for current or future interments.",
    "(b) Any tax, penalty, or interest imposed upon a cemetery subject to this section shall be canceled pursuant to Article 1 (commencing with Section 4985) of Chapter 4 of Part 9, as if it had been levied or charged erroneously."]
  -- CA:282@RTC282.1967148
  | .secCA_282_RTC282_1967148 =>
    ["If the information is not made available through the assessor, the auditor may make written demand to the veteran or his spouse to appear and testify and to produce papers, including books, accounts, and documents germane to the claimed exemption, for the purpose of verifying entitlement to the exemption.",
    "The auditor shall have access at any reasonable time to all records in the assessor’s office, germane to the audit.",
    "The auditor shall have access at any reasonable time to all records in the assessor’s office, germane to the audit."]
  -- CA:285@RTC285.199549912
  | .secCA_285_RTC285_199549912 =>
    ["The provisions of this article shall not apply in any county unless a resolution is adopted by the board of supervisors declaring this article effective within the county.",
    "Upon adoption of a resolution as so described, this article shall become operative in the county on the lien date next following the date of adoption. It shall remain effective within the county unless repealed by resolution of the board of supervisors."]
  -- CA:287@RTC287.20255494
  | .secCA_287_RTC287_20255494 =>
    ["(a) For property impacted by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, or the 2024 Mountain Fire or Franklin Fire, for which the Governor proclaimed a state of emergency, if the property received an exemption under this chapter for the 2025 calendar year and is no longer being utilized exclusively for the exempt purposes due to the damage or destruction of the property from the fires, the property shall be deemed to be used exclusively for the exempt purposes in compliance with this chapter if all of the following conditions are met:",
    "(1) The property has not changed ownership since the commencement date of the applicable disaster.",
    "(2) The claimant demonstrates intent to reconstruct the property and resume the preexisting exempt purpose, as reflected in documented plans, permit submissions, financial commitments, or other documentation that can be reviewed by the assessor to confirm project viability.",
    "(3) The claimant submits, along with any applicable annual filings required under this chapter, documentation that demonstrates that the claimant is proceeding with the intent of reconstructing the property.",
    "(4) The claimant demonstrates that they are in the course of beginning the process of reconstruction of the property for the preexisting exempt purpose by December 31, 2033.",
    "(b) (1) This section shall remain operative only for lien dates on or before January 1, 2033.",
    "(2) This section shall be repealed as of December 31, 2033."]
  -- CA:327@RTC327.2023131204
  | .secCA_327_RTC327_2023131204 =>
    ["Where any county or county officer possesses a complete, accurate map of any land in the county, or whenever such a complete, accurate map has been made in compliance with Sections 27556 to 27560, inclusive, of the Government Code, the assessor may number or letter the parcels in a manner approved by the board of supervisors. The assessor may renumber or reletter the parcels or prepare new map pages for any portion of such map to show combinations or divisions of parcels in a manner approved by the board of supervisors, so long as an inspection of such map will readily disclose precisely what land is covered by any particular parcel number or letter in the current or any prior fiscal year. This map or copy shall at all times be publicly displayed in the office of the assessor.",
    "Land may be described by a reference to this map except that land shall not be described in any deed or conveyance by a reference to any such map unless such map has been filed for record in the office of the county recorder of the county in which such land is located.",
    "All such maps in the possession of county assessors on August 27, 1937, and used for assessment purposes only, are deemed to have been numbered or lettered and approved properly."]
  -- CA:252@RTC252.1969143
  | .secCA_252_RTC252_1969143 =>
    ["When making the first claim any person claiming the veterans’ exemption, or the spouse, legal guardian, or conservator of such person, or one who has been granted a power of attorney by such person, shall appear before the assessor, shall give all information required and answer all questions in an affidavit prescribed by the State Board of Equalization, and shall subscribe and swear to the affidavit before the assessor. The assessor may require other proof of the facts stated before allowing the exemption. In subsequent years the person claiming the veterans’ exemption, or the spouse, legal guardian, or conservator of such person, or one who has been granted a power of attorney by such person, may file the affidavit under penalty of perjury by mail.",
    "Where a claim is filed by a legal guardian or conservator of a person claiming the veterans’ exemption, or one who has been granted a power of attorney by such claimant, the person filing the affidavit shall declare that he has sufficient knowlege of the financial affairs of the claimant to give all information required and answer all questions in the affidavit under penalty of perjury."]
  -- CA:277@RTC277.20214301
  | .secCA_277_RTC277_20214301 =>
    ["(a) Any person claiming the disabled veterans’ property tax exemption shall file a claim with the assessor giving any information required by the board. This information shall include, but shall not be limited to, the name of the person claiming the exemption, the person’s social security number or another personal identifying number, the address of the property, and a statement to the effect that the claimant owned and occupied the property as the claimant’s principal place of residence on the lien date, or that the claimant intends to own and occupy the property as the claimant’s principal place of residence on the next succeeding lien date, and proof of disability as defined by Section 205.5.",
    "(b) The executor, administrator, or personal legal representative of the claimant’s estate may file a claim with the assessor pursuant to subdivision (a).",
    "(c) The trustee of the deceased claimant’s trust assets may file a claim with the assessor pursuant to subdivision (a)."]
  -- CA:273.5@RTC273.5.19979416
  | .secCA_273_5_RTC273_5_19979416 =>
    ["(a) If a claimant for the veterans’ exemption for the 1976–77 fiscal year or any year thereafter fails to file the required affidavit with the assessor by 5 p.m. on February 15 of the calendar year in which the fiscal year begins, but files that claim on or before the following December 10, an exemption of the lesser of three thousand two hundred dollars ($3,200) or 80 percent of the full value of the property shall be granted by the assessor.",
    "(b) On those claims filed pursuant to subdivision (a) after November 15, this exemption may be applied to the second installment, and if applied to the second installment, the first installment will still become delinquent on December 10, and the delinquent penalty provided for in this division will attach if the tax amount due is not paid.",
    "If this exemption is applied to the second installment and if both installments are paid on or before December 10, or if the reduction in taxes from this exemption exceeds the amount of taxes due on the second installment, a refund shall be made to the taxpayer upon a claim submitted by the taxpayer to the auditor."]
  -- CA:276@RTC276.2010328211
  | .secCA_276_RTC276_2010328211 =>
    ["(a) Except as otherwise provided by subdivision (b), for property for which the disabled veterans’ exemption described in Section 205.5 was available, but for which a timely claim was not filed, a partial exemption shall be applied in accordance with whichever of the following is applicable:",
    "(1) Ninety percent of any tax, including any interest or penalty thereon, levied upon that portion of the assessed value of the property that would have been exempt under a timely and appropriate claim shall be canceled or refunded, provided that an appropriate claim for exemption is filed after 5 p.m. on February 15 of the calendar year in which the fiscal year begins but on or before the following December 10.",
    "(2) If an appropriate claim for exemption is filed after the time period specified in paragraph (1), 85 percent of that portion of any tax, including any interest or penalty thereon, that was levied upon that portion of the assessed value of the property that would have been exempt under a timely and appropriate claim, shall be canceled or refunded. Cancellations made under this paragraph are subject to the provisions of Article 1 (commencing with Section 4985) of Chapter 4. Refunds issued under this paragraph are subject to the limitations periods on refunds as described in Article 1 (commencing with Section 5096) of Chapter 5.",
    "(b) If a late-filed claim for the one-hundred-fifty-thousand-dollar ($150,000) exemption is filed in conjunction with a timely filed claim for the one-hundred-thousand-dollar ($100,000) exemption, the amount of any exemption allowed under the late-filed claim under subdivision (a) shall be determined on the basis of that portion of the exemption amount, otherwise available under subdivision (a), that exceeds one hundred thousand dollars ($100,000).",
    "(c) For those claims filed pursuant to subdivision (a) after November 15, the exemption under that subdivision may be applied to the second installment. If that exemption is so applied, the first installment is still delinquent on December 10, and is subject to delinquent penalties provided for in this division if that installment is not timely paid. A refund shall be made to the taxpayer upon a claim submitted to the auditor if the exemption is applied to the second installment and either of the following is true:",
    "(1) Both installments are paid on or before December 10.",
    "(2) The reduction in taxes resulting from the exemption exceeds the amount of taxes due on the second installment."]
  -- CA:276.1@RTC276.1.20101501
  | .secCA_276_1_RTC276_1_20101501 =>
    ["(a) For property for which the disabled veterans’ exemption described in Section 205.5 would have been available but the taxpayer had not yet received a disability rating from the United States Department of Veterans Affairs (USDVA), there shall be canceled or refunded the amount of any taxes, including any interest and penalties thereon, subject to the provisions regarding cancellations in Article 1 (commencing with Section 4985) of Chapter 4 and the limitations periods on refunds as described in Article 1 (commencing with Section 5096) of Chapter 5, levied on that portion of the assessed value of the property that would have been exempt under a timely and appropriate claim, provided that the claimant files an appropriate claim for the disabled veterans’ exemption described in Section 205.5 the later of 90 days of receipt of the disability rating from the USDVA or on or before the next following lien date.",
    "(b) Subject to the provisions regarding cancellations and the limitations periods on refunds, the disabled veterans’ exemption shall apply beginning on the effective date, as determined by the USDVA, of a disability rating that qualifies the claimant for the exemption."]
  -- CA:276.2@RTC276.2.20113519
  | .secCA_276_2_RTC276_2_20113519 =>
    ["(a) If property becomes eligible for the disabled veterans’ exemption as described in Section 205.5 after the lien date, and an appropriate application for that exemption is filed on the later of 90 days after the date on which the property became eligible or on or before the next following lien date, there shall be canceled or refunded the amount of any taxes, including any interest and penalties thereon, levied on that portion of the assessed value of the property that would have been exempt under a timely and appropriate application.",
    "(b) The entire amount of the exemption applies to any property tax assessment, including a supplemental and escape assessment, that was made and that served as a lien against the property. The exemption amount shall be appropriately prorated from the date the property became eligible for the exemption."]
  -- CA:276.3@RTC276.3.200277524
  | .secCA_276_3_RTC276_3_200277524 =>
    ["(a) In the event that property receiving a disabled veterans’ exemption as described in Section 205.5 is sold or otherwise transferred to a person who is not eligible for that exemption, the exemption shall cease to apply on the date of that sale or transfer.",
    "(b) In the event that property receiving a disabled veterans’ exemption as described in Section 205.5 is no longer used by a claimant as his or her principal place of residence, the exemption shall cease to apply on the date the claimant terminates his or her residency at that location.",
    "(c) Termination of the exemption under this section shall result in an escape assessment of the property pursuant to Section 531.1."]
  -- CA:279@RTC279.20112022
  | .secCA_279_RTC279_20112022 =>
    ["(a) Subject to the provisions regarding cancellations and the limitation periods on refunds, property becomes eligible for the disabled veterans’ property tax exemption, as described in Section 205.5, as of:",
    "(1) The effective date of a disability rating, as determined by the United States Department of Veterans Affairs, that qualifies the claimant for the exemption.",
    "(2) The date a qualified claimant purchases a property that constitutes the principal place of residence, provided residency is established within 90 days of purchase.",
    "(3) The date a qualified claimant establishes residency at a property owned by the claimant or the spouse, as specified in subdivision (a) of Section 205.5.",
    "(4) The date the veteran died, as a result of a service-connected injury or disease, in the case where the unmarried surviving spouse is the claimant.",
    "(b) A claim for the disabled veterans’ property tax exemption filed by a qualified claimant, once granted, shall remain in continuous effect unless any of the following occurs:",
    "(1) Title to the property changes.",
    "(2) The owner does not occupy the dwelling as his or her principal place of residence.",
    "(A) If the claimant is confined to a hospital or other care facility but principally resided at a dwelling immediately prior to that confinement, the claimant will be deemed to occupy that same dwelling as his or her principal place of residence on the lien date, provided that the dwelling has not been rented or leased as described in Section 205.5.",
    "(B) If a person receiving the disabled veterans’ exemption is not occupying the dwelling because the dwelling was damaged in a misfortune or calamity, the person will be deemed to occupy that same dwelling as his or her principal place of residence, provided the person’s absence from the dwelling is temporary and the person intends to return to the dwelling when possible to do so. Except as provided in subparagraph (C), when a dwelling has been totally destroyed, and thus no dwelling exists, the exemption provided by Section 205.5 is not applicable until the structure has been replaced and is occupied as a dwelling.",
    "(C) A dwelling that was totally destroyed in a disaster for which the Governor proclaimed a state of emergency, that qualified for the exemption provided by Section 205.5 and has not changed ownership since the disaster, will be deemed occupied by the person receiving a disabled veterans’ exemption provided the person intends to reconstruct a dwelling on the property and occupy the dwelling as his or her principal place of residence when it is possible to do so.",
    "(3) The property is altered so that it is no longer a dwelling.",
    "(4) The veteran is no longer disabled as defined in Section 205.5.",
    "(5) The unmarried surviving spouse claimant remarries.",
    "(c) The assessor of each county shall verify the continued eligibility of each person receiving a disabled veterans’ exemption, and shall provide for a periodic audit of, and establish a control system to monitor, disabled veterans’ exemption claims."]
  -- CA:279.5@RTC279.5.198041110
  | .secCA_279_5_RTC279_5_198041110 =>
    ["The taxpayer who has filed a claim for the disabled veterans’ exemption, once granted, is responsible for notifying the assessor when the property is no longer eligible for the exemption.",
    "Upon any indication that a disabled veterans’ exemption has been incorrectly allowed, the assessor shall make a redetermination of eligibility for the disabled veterans’ exemption. If the assessor determines that the property is no longer eligible for the exemption, he shall immediately cancel the exemption on the property.",
    "If a disabled veterans’ exemption has been incorrectly allowed, an escape assessment as allowed by Section 531.1 in the amount of the exemption with interest as provided in Section 506 shall be made, except where the exemption was allowed as the result of the assessor’s error, in which case the amount of interest shall be forgiven. If the exemption was incorrectly allowed because of erroneous or incorrect information submitted by the claimant with knowledge that such information was erroneous or incomplete or because the claimant failed to notify the assessor in a timely manner that the property was no longer eligible for the exemption, the penalty provided in Section 504 shall be added to the assessment. If the property subject to this paragraph has been transferred or conveyed to a bona fide purchaser for value during the period commencing with the lien date and ending July 1 of the fiscal year for which such exemption was incorrectly allowed, and the claimant is not the purchaser, any amount of penalty provided by Section 504 or any amount of interest provided by Section 506 imposed pursuant to the escape assessment due to such incorrect disabled veterans’ exemption shall be forgiven. If the property subject to this paragraph has been transferred or conveyed to a bona fide purchaser for value after July 1 of the fiscal year for which the exemption was incorrectly allowed, and the claimant is not the purchaser, the escape assessment shall be levied in accordance with Section 531.2."]
  -- CA:230@RTC230.20006012
  | .secCA_230_RTC230_20006012 =>
    ["(a) With regard to taxes that attach as a lien on or after January 1, 2001, wooden vessels of historical significance, and all personal property thereon used in their operation, are exempt from taxation. This exemption applies if all of the following conditions are satisfied:",
    "(1) The owner and operator is a nonprofit organization that has qualified for exemption under either Section 23701d of this code or under Section 501(c)(3) of the Internal Revenue Code.",
    "(2) No part of the net earnings of the owner inures to the benefit of any private shareholder or individual.",
    "(3) The vessel is used primarily as, or as a part of, a maritime museum that is regularly open to the public.",
    "(4) Income from fundraising use and use for charter activities does not exceed 40 percent of operating revenues of the vessel, and all net earnings are used to further the exempt activity of the museum.",
    "(b) When claiming an exemption pursuant to this section, a claiming organization shall give all information required and answer all questions in an affidavit, to be furnished by the assessor, that is signed by the claimant under penalty of perjury. The assessor may require other proof of the facts stated in the affidavit before allowing the exemption. A claimant for an exemption pursuant to this section is subject to Sections 255 and 260.",
    "(c) For purposes of this section, the following definitions apply:",
    "(1) “Wooden vessel of historical significance” means any wooden vessel that is a refurbished original, wooden inland waters vessel of 47 feet or larger, built in California during or prior to 1910, that continuously thereafter has remained in California waters, and that has been designated a California State Historical Landmark.",
    "(2) “Regularly open to the public” means that the museum was open to the public not less than 20 hours per week for not less than 35 weeks of the 12-month period immediately preceding the lien date for the year for which the exemption is claimed."]
  -- CA:231@RTC231.200347112
  | .secCA_231_RTC231_200347112 =>
    ["(a) Property that is owned by a nonprofit corporation and leased to, and used exclusively by, government for its interest and benefit shall be exempt from taxation within the meaning of “charitable purposes” in subdivision (b) of Section 4 and Section 5 of Article XIII of the California Constitution if:",
    "(1) All of the provisions of Section 214 are complied with, except paragraph (6) of subdivision (a). For purposes of paragraph (6) of subdivision (a) of Section 214, irrevocable dedication to charitable purpose shall be deemed to exist if the lease provides that the property shall be transferred in fee to the entity of government leasing the same upon the sooner of either the liquidation, dissolution, or abandonment of the owner or at the time the last rental payment is made under the provisions of the lease.",
    "(2) All of the provisions of Section 254.5 relating to owners are complied with, commencing during calendar year 1969.",
    "(3) All of the provisions of Section 214.01 are complied with by March 15, 1970.",
    "(b) As used in this section “property” means:",
    "(1) Any building or structure of a kind or nature which is uniquely of a governmental character and includes, but is not limited to, the following:",
    "(A) City halls.",
    "(B) Courthouses.",
    "(C) Administration buildings.",
    "(D) Police stations, jails, or detention facilities.",
    "(E) Fire stations.",
    "(F) Parks, playgrounds, or golf courses.",
    "(G) Hospitals.",
    "(H) Water systems and waste water facilities.",
    "(I) Toll bridges.",
    "(2) Any other property required for the use and occupation of the buildings and leased to government.",
    "(3) Any possessory interest of the nonprofit corporation in property and in the land upon which the property was constructed and so much of the surrounding land that is required for the use and occupation of the property.",
    "(4) Any building and its equipment in the course of construction on or after the first Monday of March, 1954, together with the land on which it is located as may be required for the use and occupation of the building when the building and equipment is being constructed for the sole purpose of being leased to government to lessen its burden.",
    "“Uniquely of a governmental character” means the property, except hospitals, water systems, waste water facilities, golf courses, and toll bridges, is not intended to produce income or revenue in the form of rents or admission, user or service fees, or charges.",
    "(c) As used in this section “property” does not include any possessory interest of any person or organization not exempt from taxation.",
    "(d) As used in this section “nonprofit corporation” means a community chest, fund, foundation or corporation, not conducted for profit, and no part of the net earnings of which inures to the benefit of any private shareholder or individual and that nonprofit corporation is organized and operated for the sole purpose of leasing property to government and to lessen the burden of government and, in fact, only leases property to government. That nonprofit corporation shall qualify as an exempt organization either under Section 23701f or 23701u of this code or Section 501(c)(4) of the Internal Revenue Code of 1986. This subdivision is not intended to enlarge the “welfare exemption” to apply to organizations qualified under Section 501(c)(4) of the Internal Revenue Code of 1986 but not otherwise qualified for the “welfare exemption” under this section. Nonprofit corporations that meet the tests of this subdivision are deemed to be organized and operated for charitable purposes.",
    "(e) As used in this section “government” means the State of California, a city, city and county, county, public corporation, and a hospital district.",
    "(f) The exemption provided for in this section shall be deemed to be within the “welfare exemption” for purposes of Section 251.",
    "(g) For leases first entered into by and between government and a nonprofit corporation on or after January 1, 1969, all requirements of this section shall be met for the property and the nonprofit corporation to qualify for the exemption provided by this section.",
    "(h) For leases first entered into by and between government and a nonprofit corporation on or before December 31, 1968, all requirements of this section shall be met except that the last unnumbered paragraph of subdivision (b) shall not apply and for the purposes of subdivision (b)(1) the list of real property qualifying for this exemption includes community recreation buildings or facilities, golf courses, airports, water, sewer and drainage facilities, music centers and their related facilities, and public parking incidental to and in connection with one of the buildings or structures set forth in this section.",
    "(i) Property exempt under this section shall be located within the boundaries of the entity of government leasing the same.",
    "(j) Where the construction has commenced on or after January 1, 1969, improvements shall be advertised and put to competitive bid to qualify for the exemption provided by this section.",
    "(k) For purposes of subdivision (d), a nonprofit corporation shall not be deemed to be qualified as an exempt organization unless the organization files with the assessor a valid organizational clearance certificate issued pursuant to Section 254.6."]
  -- CA:232@RTC232.19741405
  | .secCA_232_RTC232_19741405 =>
    ["All cargo containers principally used for the transportation of cargo by vessels in ocean commerce shall be exempt from property taxation.",
    "Any tax exemption created by this section shall not apply to a cargo-carrying vehicle subject to the registration provisions of Section 4000 of the Vehicle Code.",
    "The term “container” means a receptacle:",
    "(a) Of a permanent character and accordingly strong enough to be suitable for repeated use;",
    "(b) Specially designed to facilitate the carriage of goods, by one or more modes of transport, one of which shall be by vessels, without intermediate reloading;",
    "(c) Fitted with devices permitting its ready handling, particularly its transfer from one mode of transport to another;",
    "(d) So designed to be easy to fill and empty; and",
    "(e) Having a cubic displacement of 1,000 cubic feet or more."]
  -- CA:236@RTC236.198812961
  | .secCA_236_RTC236_198812961 =>
    ["Property leased for a term of 35 years or more or any transfer of property leased with a remaining term of 35 years or more where the lessor is not otherwise qualified for a tax exemption pursuant to Section 214, which is used exclusively and solely for rental housing and related facilities for tenants who are persons of low income (as defined in Section 50093 of the Health and Safety Code), and is leased and operated by religious, hospital, scientific, or charitable funds, foundations or corporations, public housing authorities, public agencies, or limited partnerships in which the managing general partner has received a determination that it is a charitable organization under Section 501(c)(3) of the Internal Revenue Code and is operating the property in accordance with its exempt purpose is exempt from taxation on the possessory interest and the fee interest in the property throughout the term of the lease.",
    "Low- and moderate-income has the same meaning as the term “persons and families of low- and moderate-income” as defined by Section 50093 of the Health and Safety Code."]
  -- CA:236.5@RTC236.5.20016091
  | .secCA_236_5_RTC236_5_20016091 =>
    ["Any otherwise taxable interest in real property, leased for an original term of 35 years or more and used exclusively by the lessee for the operation of a public park that is uniquely of a governmental character, as described in paragraph (4) of subdivision (b) of Section 231, is, during the term of the lease, within the exemption provided for in subdivision (b) of Section 4 and Section 5 of Article XIII of the California Constitution, if all of the following conditions are met:",
    "(a) The lessee is a charitable foundation that has received a determination that it is a charitable organization as described in Section 501(c)(3) of the Internal Revenue Code.",
    "(b) The operation of the public park by the lessee is within the tax exempt purposes of the lessee.",
    "(c) The lessee acquired the leasehold in the property by means of a charitable donation.",
    "(d) Under the terms of the lease, the lessee will acquire the entire ownership interest in the property on or before the end of the lease term."]
  -- CA:251@RTC251.198812714
  | .secCA_251_RTC251_198812714 =>
    ["(a) The board shall prescribe all procedures and forms required to carry into effect any property tax exemption enacted by statute or constitutional amendment.",
    "(b) (1) The procedures prescribed pursuant to subdivision (a) shall be deemed satisfied by a qualified lessor by submission to the assessor within 120 days of the commencement date of the lease, or 120 days after the effective date of the act adding this subdivision to this section with respect to any existing lease, whichever is later, information which may be requested by the board with respect to the lease.",
    "(2) For purposes of this subdivision, “a qualified lessor” is a lessor under a contract designated as a lease between that lessor and an entity using property which qualifies for the property tax exemption provided for by subdivision (d) or (e) of Section 3 of Article XIII of the California Constitution under which the lessee has the option at the end of the lease term of acquiring the property described in the lease for one dollar ($1), or any other nominal sum.",
    "(3) No filing or application for exemption shall thereafter be required by a qualified lessor with respect to that lease unless the option terms of the lease change."]
  -- CA:241@RTC241.20011611
  | .secCA_241_RTC241_20011611 =>
    ["(a) The first fifty thousand dollars ($50,000) of personal property that consists of hand tools owned and supplied by an employee that are required as a condition of that employee’s employment are exempt from taxation.",
    "(b) For purposes of this section:",
    "(1) “Hand tools” means hand-held implements and equipment, including hand-held power tools, of which any one may be transported to and from the workplace and which are necessary for the ordinary and regular performance of the employee’s work, and also means the appropriate storage containers used to store those implements and that equipment.",
    "(2) “Hand tools owned and supplied by an employee” means only those hand tools that are either owned by the employee prior to the employment or acquired and paid for by the employee during the employment, that the employee will continue to own after termination of the employment.",
    "(3) “Employee” means any individual who is employed by an employer that directly or indirectly supervises that person and exercises control over the wages and working conditions of individual workers. “Employee” does not include a self-employed individual or an independent contractor."]
  -- CA:242@RTC242.202480119
  | .secCA_242_RTC242_202480119 =>
    ["(a) There is exempted from the taxes imposed by this part qualified property for use in space flight.",
    "(b) For purposes of this section:",
    "(1) “Qualified property” means any of the following:",
    "(A) Tangible personal property, whether raw materials, work in process or finished goods, that has, or upon manufacture, assembly, or installation has, space flight capacity, including, but not limited to, an orbital space facility, space propulsion system, space vehicle, launch vehicle, satellite, or space station of any kind, and any component thereof, regardless of whether that property is to be ultimately returned to this state.",
    "(B) Fuel of a quality that is not adaptable for use in ordinary motor vehicles, but is produced, sold, and used exclusively for space flight.",
    "(2) “Space flight” means any flight designed for suborbital, orbital, or interplanetary travel by a space vehicle, satellite, space facility, or space station of any kind.",
    "(c) The exemption established by this section shall not be denied by reason of failure, postponement, or cancellation of a launch of a space vehicle, satellite, space facility, or space station of any kind, or the destruction of any launch vehicle or any component thereof, but the exemption shall not apply to any material that is not intended to be launched into space.",
    "(d) This section shall be operative from the January 1, 2014, lien date to, and including, the January 1, 2029, lien date, and is inoperative for any lien date thereafter.",
    "(e) A taxpayer shall provide, upon request of the assessor, evidence that the qualified property exempted from the taxes imposed by this part pursuant to this section has been or will be used as described in subparagraph (A) of paragraph (1) of subdivision (b).",
    "(f) The exemption provided by this section from the taxes imposed by this part shall be limited to taxpayers that have a primary business purpose in space flight activities.",
    "(g) For purposes of complying with Section 41, with respect to the exemption set forth in this section, as amended by the act adding this subdivision (hereafter “the exemption”), the Legislature finds and declares all of the following:",
    "(1) The specific goal, purpose, and objective that the exemption will achieve includes increasing employment and investment in the space flight industry in California relative to other states with comparable infrastructure and capacity to support this industry.",
    "(2) The detailed performance indicators for the Legislature to use in determining whether the exemption meets the goal, purpose, and objective specified in paragraph (1) are:",
    "(A) The change in the number of employees in the space flight industry in California resulting from the exemption.",
    "(B) The change in the compensation amounts of employees in the space flight industry in California resulting from the exemption.",
    "(C) The change in the amount of investment made in space flight facilities in California resulting from the exemption.",
    "(3) (A) By January 1, 2028, the Legislative Analyst’s Office shall provide to the Assembly Committee on Revenue and Taxation, the Senate Committee on Governance and Finance, and the public a report that summarizes its findings regarding the performance indicators described in paragraph (2). The findings in the report shall be provided in an aggregated data format that anonymizes all information in the report. In researching the report, the Legislative Analyst’s Office may request and receive information from county assessors, the State Board of Equalization, taxpayers benefiting from the exemption, trade associations, or other individuals or entities. The Legislative Analyst’s Office may also request and receive information from the Employment Development Department in a nonconfidential form, as described in subdivision (c) of Section 1094 of the Unemployment Insurance Code.",
    "(B) County assessors, the State Board of Equalization, the Employment Development Department, and taxpayers claiming the exemption shall provide information specified by the Legislative Analyst’s Office as needed to research the report required by this paragraph.",
    "(C) Notwithstanding any law, records received by and in the custody of the Legislative Analyst’s Office in accordance with this subdivision shall be deemed confidential and shall not be subject to disclosure under the Legislative Open Records Act (Article 3.5 (commencing with Section 9070) of Chapter 1.5 of Part 1 of Division 2 of Title 2 of the Government Code).",
    "(h) This section shall remain in effect only until July 1, 2030, and as of that date is repealed."]
  -- CA:254.5@RTC254.5.20183756
  | .secCA_254_5_RTC254_5_20183756 =>
    ["(a) Claims for the welfare exemption and the veterans’ organization exemption shall be filed on or before February 15 of each year with the assessor.",
    "The assessor may not approve a property tax exemption claim until the claimant has been issued a valid organizational clearance certificate pursuant to Section 254.6. Financial statements shall be submitted only if requested in writing by the assessor.",
    "(b) (1) The assessor shall review all claims for the welfare exemption to ascertain whether the property on which the exemption is claimed meets the requirements of Section 214. The assessor shall also review all claims for the veterans’ organization exemption to ascertain whether the property on which the exemption is claimed meets the requirements of Section 215.1. In this connection, the assessor shall consider, among other matters, whether:",
    "(A) Any capital investment of the owner or operator for expansion of a physical plant is justified by the contemplated return thereon, and required to serve the interests of the community.",
    "(B) The property on which the exemption is claimed is used for the actual operation of an exempt activity and does not exceed an amount of property reasonably necessary to the accomplishment of the exempt purpose.",
    "(2) The assessor may institute an audit or verification of the operations of the owner or operator of the applicant’s property to ascertain whether both the owner and operator meet the requirements of Section 214.",
    "(c) (1) The assessor may deny a claim for the welfare exemption on a property, notwithstanding that the claimant has been granted an organizational clearance certificate by the board.",
    "(2) If the assessor finds that the claimant’s property is ineligible for the welfare exemption or the veterans’ organization exemption, the assessor shall notify the claimant in writing of all of the following:",
    "(A) That the property is ineligible for the exemption.",
    "(B) That the claimant may seek a refund of property taxes paid by filing a refund claim with the county.",
    "(C) That if the claimant’s refund claim with the county is denied, the claimant may file a refund action in superior court.",
    "(d) Notwithstanding subdivision (a), an applicant, granted a welfare exemption and owning any property exempted pursuant to Section 214.15 or Section 231, shall not be required to reapply for the welfare exemption in any subsequent year in which there has been no transfer of, or other change in title to, the exempted property and the property is used exclusively by a governmental entity or by a nonprofit corporation described in Section 214.15 for its interest and benefit. The applicant shall notify the assessor on or before February 15 if, on or before the preceding lien date, the applicant became ineligible for the welfare exemption or if, on or before that lien date, the property was no longer owned by the applicant or otherwise failed to meet all requirements for the welfare exemption.",
    "Prior to the lien date, the assessor shall annually mail a notice to every applicant relieved of the requirement of filing an annual application by this subdivision.",
    "The notice shall be in a form and contain that information that the board may prescribe, after consultation with the California Assessors’ Association, and shall set forth the circumstances under which the property may no longer be eligible for exemption, and advise the applicant of the duty to inform the assessor if the property is no longer eligible for exemption.",
    "The notice shall inform any applicant desiring to maintain eligibility for the welfare exemption under Section 214.15 or Section 231 for the next fiscal year of the procedure to reaffirm exemption eligibility. The failure to reaffirm eligibility for the exemption does not of itself constitute a waiver of exemption as called for by the California Constitution, but may result in additional contact by the assessor to verify exempt activity.",
    "(e) Upon any indication that a welfare exemption or veterans’ organization exemption on the property has been incorrectly granted, the assessor shall redetermine eligibility for the exemption. If the assessor determines that the property, or any portion thereof, is no longer eligible for the exemption, he or she shall immediately cancel the exemption on so much of the property as is no longer eligible for the exemption.",
    "(f) If a welfare exemption or veterans’ organization exemption on the property has been incorrectly allowed, an escape assessment as provided by Article 4 (commencing with Section 531) of Chapter 3 in the amount of the exemption, with interest as provided in Section 506, shall be made, and a penalty shall be assessed for any failure to notify the assessor as required by this section in an amount equaling 10 percent of the escape assessment, but may not exceed two hundred fifty dollars ($250).",
    "(g) Pursuant to Section 15640 of the Government Code, the board shall review the assessor’s administration of the welfare exemption and the veterans’ organization exemption as part of the board’s survey of the county assessment roll to ensure the proper administration of the exemption.",
    "(h) Notwithstanding Section 20, for purposes of this section “board” means the State Board of Equalization."]
  -- CA:254.6@RTC254.6.20183757
  | .secCA_254_6_RTC254_6_20183757 =>
    ["(a) An organization that intends to claim the welfare exemption or veterans’ organization exemption shall file with the State Board of Equalization a claim for an organizational clearance certificate.",
    "(b) The board staff shall review each claim for an organizational clearance certificate for the welfare exemption to ascertain whether the organization meets the requirements of Section 214 and shall issue a certificate to a claimant that meets these requirements. The board staff shall also review each claim for an organizational clearance certificate for the veterans’ organization exemption to ascertain whether the organization meets the requirements of Section 215.1 and shall issue a certificate to a claimant that meets these requirements. In this connection, the board staff shall consider, among other matters, whether:",
    "(1) The services and expenses of the owner or operator (including salaries) are excessive, based upon like services and salaries in comparable public or private institutions.",
    "(2) The operations of the owner or operator, either directly or indirectly, materially enhance the private gain of any individual or individuals.",
    "(c) Any claim of any organization that files for an organizational clearance certificate for the first time shall be accompanied by the claimant’s corporate identification number, mailing address, and all of the following documents:",
    "(1) A certified copy of the financial statements of the organization.",
    "(2) A certified copy of the articles of incorporation and any amendments thereto, or in the case of any noncorporate fund or foundation, its bylaws, articles of association, constitution, or regulations and any amendments thereto.",
    "(3) A copy of a valid, unrevoked letter or ruling from either the Franchise Tax Board or, in the alternative, the Internal Revenue Service, that states that the organization qualifies as an exempt organization under the appropriate provisions of the Bank and Corporation Tax Law or the Internal Revenue Code.",
    "(d) (1) If the board staff determines that a claimant is not eligible for an organizational clearance certificate, the board shall notify the claimant of the ineligibility.",
    "(2) The claimant may file an appeal of the board staff’s finding of ineligibility with the board within 60 days of the date of mailing of the notice of ineligibility. The appeal of the board staff’s finding shall be in writing and shall state the specific grounds upon which the appeal is founded.",
    "(3) The board shall conduct a hearing on the appeal in accordance with any rules of notice, procedure, and briefing as the board shall prescribe. The parties to the hearing or proceeding shall be the board staff and the claimant appealing the finding of ineligibility. The board staff and the claimant may agree in writing to submit the matter to the board for a decision without a hearing. The board shall provide written findings and conclusions or a written decision to support its decision.",
    "(e) (1) Once granted, an organizational clearance certificate for the welfare exemption remains valid until the board staff determines that the organization no longer meets the requirements of Section 214. Once granted, an organizational clearance certificate for the veterans’ organization exemption remains valid until the board staff determines that the organization no longer meets the requirements of Section 215.1.",
    "(2) If the board staff determines that the organization no longer meets the requirements for an organizational clearance certificate, the board staff shall revoke the certificate and notify the claimant and each county assessor of the revocation.",
    "(3) The organization may file an appeal of the board staff’s revocation with the board within 60 days of the date of mailing of the notice revocation. The appeal of the revocation shall be in writing and shall state the specific grounds upon which the appeal is founded.",
    "(4) The board shall conduct a hearing on the appeal in accordance with any rules of notice, procedure, and briefing as the board shall prescribe. The parties to the hearing or proceeding shall be the board staff and the claimant appealing the finding of ineligibility. The board staff and the claimant may agree in writing to submit the matter to the board for decision without hearing. The board shall provide written findings and conclusions or a written decision to support its decision.",
    "(f) Pursuant to Section 15618 of the Government Code, the board may institute an audit or verification of an organization to ascertain whether the organization meets the requirements of Section 214.",
    "(g) Notwithstanding Section 20, for purposes of this section “State Board of Equalization” and “board” mean the State Board of Equalization."]
  -- CA:261@RTC261.198467816
  | .secCA_261_RTC261_198467816 =>
    ["(a) Except as otherwise provided in subdivisions (b) and (c), as a prerequisite to the allowance of either the veterans’ or welfare exemption with respect to taxes on real property, the interest of the claimant in the property must be of record on the lien date in the office of the recorder of the county in which the property is located. Failure of the claimant to establish the fact of such recordation to the assessor constitutes a waiver of the exemption.",
    "(b) A claimant for the veterans’ exemption who on the lien date has an interest in real property consisting of an unrecorded contract of sale may in lieu of the recordation pursuant to subdivision (a) furnish or show the contract to the assessor and file an affidavit with the assessor stating all of the following:",
    "(1) That he purchased the real property pursuant to such unrecorded contract of sale.",
    "(2) That under such unrecorded contract of sale he is obligated and responsible for the payment of the taxes.",
    "(c) A claimant for the welfare exemption which on the lien date has a possessory interest in publicly owned land, owns water rights, or owns improvements on land owned by another may in lieu of the recordation pursuant to subdivision (a) file a copy of the document giving rise to that possessory interest or water rights or file a written statement attesting to the separate ownership of those improvements with the assessor. That document copy or written statement shall not be required annually following the year in which it has been filed but shall remain in effect until such time as that possessory interest terminates or ownership of the water rights or improvements transfers."]
  -- CA:270@RTC270.200277517
  | .secCA_270_RTC270_200277517 =>
    ["(a) With respect to property as to which the college, cemetery, church, religious, exhibition, veterans’ organization, free public libraries, free museums, public schools, community colleges, state colleges, state universities, tribal housing, or welfare exemption was available but for which a timely application for exemption was not filed:",
    "(1) Ninety percent of any tax or penalty or interest thereon shall be canceled or refunded provided an appropriate application for exemption is filed on or before the lien date in the calendar year next succeeding the calendar year in which the exemption was not claimed by a timely application.",
    "(2) If the application is filed after the date specified in paragraph (1), 85 percent of any tax or penalty or interest thereon shall be canceled or refunded provided an appropriate application for exemption is filed and relief is not authorized under Section 214.01 or 271.",
    "(b) Notwithstanding the provisions of subdivision (a), any tax or penalty or interest thereon exceeding two hundred fifty dollars ($250) in total amount shall be canceled or refunded provided it is imposed upon property entitled to relief under subdivision (a) for which an appropriate claim for exemption has been filed.",
    "(c) With respect to property as to which the welfare exemption or veterans’ organization exemption was available, all provisions of Section 254.5, other than the specified dates for the filing of affidavits and other acts, are applicable to this section."]
  -- CA:272@RTC272.200347112.5
  | .secCA_272_RTC272_200347112_5 =>
    ["Notwithstanding any other provision of law, whenever a valid application for exemption on the property is filed pursuant to Section 270 or 271 and the assessor grants the claim prior to the completion of the roll for the year for which the exemption is claimed, the assessor shall enroll the property so as to provide for the amount of exemption on the property’s assessed value as provided by the applicable section.",
    "When the application for exemption on the property or the granting of the claim occurs after completion of the roll, the assessor shall initiate an action to correct the roll by addition of the appropriate amount of exemption on the property. Upon notification by the assessor, the auditor shall make the appropriate adjustment on the roll.",
    "Where authorized under the provisions of this article, the tax, penalty or interest thereon subject to cancellation or refund shall be canceled pursuant to Article 1 (commencing with Section 4985) of Chapter 4 of Part 9, as if it had been levied or charged erroneously, and, if paid, a refund thereof shall be made pursuant to Article 1 (commencing with Section 5096) of Chapter 5 of Part 9 as if it had been erroneously collected. The amount of tax, penalty or interest which is not canceled or refunded under this article with respect to property tax exemptions covered by this article and filed late may be paid in installments as provided in Chapter 3 (commencing with Section 4186) of Part 7."]
  -- CA:271@RTC271.2025723
  | .secCA_271_RTC271_2025723 =>
    ["(a) Provided that an appropriate application for exemption is filed within 90 days from the first day of the month following the month in which the property was acquired or by February 15 of the following calendar year, whichever occurs first, any tax or penalty or interest imposed upon:",
    "(1) Property owned by any organization qualified for the college, public school, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption that is acquired by that organization during a given calendar year, after the lien date but before the first day of the fiscal year commencing within that calendar year, when the property is of a kind that would have been qualified for the college, public school, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption if it had been owned by the organization on the lien date, shall be canceled or refunded.",
    "(2) Property owned by any organization that would have qualified for the college, public school, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption had the organization been in existence on the lien date, that was acquired by it during that calendar year after the lien date in that year but before the commencement of that fiscal year, and of a kind that presently qualifies for the exemption and that would have so qualified for that fiscal year had it been owned by the organization on the lien date and had the organization been in existence on the lien date, shall be canceled or refunded.",
    "(3) Property acquired after the beginning of any fiscal year by an organization qualified for the college, public school, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption and the property is of a kind that would have qualified for an exemption if it had been owned by the organization on the lien date, whether or not that organization was in existence on the lien date, shall be canceled or refunded in the proportion that the number of days for which the property was so qualified during the fiscal year bears to 365.",
    "(b) Eighty-five percent of any tax or penalty or interest thereon imposed upon property that would be entitled to relief under subdivision (a) or Section 214.01, except that an appropriate application for exemption was not filed within the time required by the applicable provision, shall be canceled or refunded provided that an appropriate application for exemption is filed after the last day on which relief could be granted under subdivision (a) or Section 214.01.",
    "(c) Notwithstanding subdivision (b), any tax or penalty or interest thereon exceeding two hundred fifty dollars ($250) in total amount shall be canceled or refunded provided it is imposed upon property entitled to relief under subdivision (b) for which an appropriate claim for exemption has been filed.",
    "(d) With respect to property acquired after the beginning of the fiscal year for which relief is sought, subdivisions (b) and (c) shall apply only to that pro rata portion of any tax or penalty or interest thereon that would have been canceled or refunded had the property qualified for relief under paragraph (3) of subdivision (a)."]
  -- CA:271@RTC271.20033162
  | .secCA_271_RTC271_20033162 =>
    ["(a) Provided that an appropriate application for exemption is filed within 90 days from the first day of the month following the month in which the property was acquired or by February 15 of the following calendar year, whichever occurs earlier, any tax or penalty or interest imposed upon:",
    "(1) Property owned by any organization qualified for the college, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption that is acquired by that organization during a given calendar year, after the lien date but prior to the first day of the fiscal year commencing within that calendar year, when the property is of a kind that would have been qualified for the college, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption if it had been owned by the organization on the lien date, shall be canceled or refunded.",
    "(2) Property owned by any organization that would have qualified for the college, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption had the organization been in existence on the lien date, that was acquired by it during that calendar year after the lien date in that year but prior to the commencement of that fiscal year, and of a kind that presently qualifies for the exemption and that would have so qualified for that fiscal year had it been owned by the organization on the lien date and had the organization been in existence on the lien date, shall be canceled or refunded.",
    "(3) Property acquired after the beginning of any fiscal year by an organization qualified for the college, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption and the property is of a kind that would have qualified for an exemption if it had been owned by the organization on the lien date, whether or not that organization was in existence on the lien date, shall be canceled or refunded in the proportion that the number of days for which the property was so qualified during the fiscal year bears to 365.",
    "(b) Eighty-five percent of any tax or penalty or interest thereon imposed upon property that would be entitled to relief under subdivision (a) or Section 214.01, except that an appropriate application for exemption was not filed within the time required by the applicable provision, shall be canceled or refunded provided that an appropriate application for exemption is filed after the last day on which relief could be granted under subdivision (a) or Section 214.01.",
    "(c) Notwithstanding subdivision (b), any tax or penalty or interest thereon exceeding two hundred fifty dollars ($250) in total amount shall be canceled or refunded provided it is imposed upon property entitled to relief under subdivision (b) for which an appropriate claim for exemption has been filed.",
    "(d) With respect to property acquired after the beginning of the fiscal year for which relief is sought, subdivisions (b) and (c) shall apply only to that pro rata portion of any tax or penalty or interest thereon that would have been canceled or refunded had the property qualified for relief under paragraph (3) of subdivision (a)."]
  -- CA:271.5@RTC271.5.2025724
  | .secCA_271_5_RTC271_5_2025724 =>
    ["(a) In the event that property receiving the college, public school, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption is sold or otherwise transferred, the exemption shall cease to apply on the date of that sale or transfer. A new exemption shall be available subject to the provisions of Section 271.",
    "(b) Termination of the exemption under this section shall result in an escape assessment of the property pursuant to Section 531.1."]
  -- CA:271.5@RTC271.5.20113518
  | .secCA_271_5_RTC271_5_20113518 =>
    ["(a) In the event that property receiving the college, cemetery, church, religious, exhibition, veterans’ organization, tribal housing, or welfare exemption is sold or otherwise transferred, the exemption shall cease to apply on the date of that sale or transfer. A new exemption shall be available subject to the provisions of Section 271.",
    "(b) Termination of the exemption under this section shall result in an escape assessment of the property pursuant to Section 531.1."]
end TaxLaw.IncomeDeductionsSeniorCountyLaw
