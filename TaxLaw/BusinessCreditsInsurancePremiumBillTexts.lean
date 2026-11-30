import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.BusinessCreditsInsurancePremiumBillLaw
open Lean

inductive Code where
  | carrierPremium12002
  | carrierPremium12003
  | carrierPremium12009
  | carrierPremium12073
  | carrierPremium12074
  | carrierPremium12104
  | carrierPremium12201
  | carrierPremium12202
  | carrierPremium12204
  | carrierPremium12208
  | carrierPremium12209
  | carrierPremium12210
  | carrierPremium12231
  | carrierPremium12251
  | carrierPremium12253
  | carrierPremium12254
  | carrierPremium12257
  | carrierPremium12258
  | carrierPremium12260
  | carrierReturn12301
  | carrierReturn12302
  | carrierReturn12303
  | carrierReturn12304
  | carrierReturn12305
  | carrierReturn12307
  | carrierReturn12412
  | carrierReturn12413
  | carrierReturn12421
  | carrierReturn12422
  | carrierReturn12423
  | carrierReturn12427
  | carrierReturn12428
  | carrierReturn12429
  | carrierReturn12431
  | carrierReturn12433
  | carrierReturn12434
  | carrierReturn12491
  | carrierReturn12493
  | carrierReturn12494
  | carrierReturn12601
  | carrierReturn12602
  | carrierReturn12631
  | carrierReturn12632
  | carrierReturn12636
  | carrierReturn12679
  | carrierReturn12681
  | carrierReturn12801
  | carrierReturn12951
  | carrierReturn12977
  | carrierReturn12983
  | carrierReturn12984
  | carrierReturn13203
  | carrierReturn13210
  | carrierReturn13220
  | carrierReturn13222
  | carrierReturn12631_5
  | carrierReturn12636_5
  | carrierReturn12983_1
  | estateHistory13402
  | estateHistory13501
  | estateHistory13516
  | estateHistory13550
  | estateHistory13563
  | estateHistory13610
  | estateHistory13830
  | estateHistory14151
  | estateHistory14202
  | estateHistory14203
  | estateHistory14251
  | estateHistory14302
  | estateHistory16710
  | estateHistory16720
  | estateHistory16721
  | estateHistory16730
  | estateHistory16910
  | fuelRefund8101
  | fuelRefund8102
  | fuelRefund8109
  | fuelRefund60501
  | fuelRefund60502
  | fuelRefund60503
  | fuelRefund60512
  | fuelReceipts8351
  | fuelReceipts60652
  | fuelReceipts8352_1
  | fuelReceipts8352_3
  | fuelReceipts8352_4
  | fuelReceipts8352_5
  | fuelReceipts8352_6
  | fuelReceipts8352_8
  | transportVote8501
  | transportVote8503
  | transportVote8504
  | transportVote8513
  | transportVote8514
  | transportVote8516
  | transportVote8520
  | transportVote8524
  | transportVote8525
  | transportVote9501
  | transportVote9502
  | transportVote9503
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .carrierPremium12002 => "CA:12002@RTC12002.1974311"
  | .carrierPremium12003 => "CA:12003@RTC12003.19671007"
  | .carrierPremium12009 => "CA:12009@RTC12009.2013332"
  | .carrierPremium12073 => "CA:12073@RTC12073.1941113"
  | .carrierPremium12074 => "CA:12074@RTC12074.1941113"
  | .carrierPremium12104 => "CA:12104@RTC12104.1961740"
  | .carrierPremium12201 => "CA:12201@RTC12201.2013335"
  | .carrierPremium12202 => "CA:12202@RTC12202.1982327160"
  | .carrierPremium12204 => "CA:12204@RTC12204.2013338"
  | .carrierPremium12208 => "CA:12208@RTC12208.19998083"
  | .carrierPremium12209 => "CA:12209@RTC12209.202235"
  | .carrierPremium12210 => "CA:12210@RTC12210.20006141"
  | .carrierPremium12231 => "CA:12231@RTC12231.1961740"
  | .carrierPremium12251 => "CA:12251@RTC12251.20143627"
  | .carrierPremium12253 => "CA:12253@RTC12253.20133316"
  | .carrierPremium12254 => "CA:12254@RTC12254.20163201"
  | .carrierPremium12257 => "CA:12257@RTC12257.20133322"
  | .carrierPremium12258 => "CA:12258@RTC12258.2017561229"
  | .carrierPremium12260 => "CA:12260@RTC12260.20143628"
  | .carrierReturn12301 => "CA:12301@RTC12301.20133331"
  | .carrierReturn12302 => "CA:12302@RTC12302.20133334"
  | .carrierReturn12303 => "CA:12303@RTC12303.20133337"
  | .carrierReturn12304 => "CA:12304@RTC12304.20133340"
  | .carrierReturn12305 => "CA:12305@RTC12305.20133343"
  | .carrierReturn12307 => "CA:12307@RTC12307.20133346"
  | .carrierReturn12412 => "CA:12412@RTC12412.20133349"
  | .carrierReturn12413 => "CA:12413@RTC12413.20133352"
  | .carrierReturn12421 => "CA:12421@RTC12421.20133355"
  | .carrierReturn12422 => "CA:12422@RTC12422.20133358"
  | .carrierReturn12423 => "CA:12423@RTC12423.20133361"
  | .carrierReturn12427 => "CA:12427@RTC12427.20133364"
  | .carrierReturn12428 => "CA:12428@RTC12428.20133367"
  | .carrierReturn12429 => "CA:12429@RTC12429.20133370"
  | .carrierReturn12431 => "CA:12431@RTC12431.20133373"
  | .carrierReturn12433 => "CA:12433@RTC12433.20133376"
  | .carrierReturn12434 => "CA:12434@RTC12434.20133379"
  | .carrierReturn12491 => "CA:12491@RTC12491.2017561230"
  | .carrierReturn12493 => "CA:12493@RTC12493.20133385"
  | .carrierReturn12494 => "CA:12494@RTC12494.20133388"
  | .carrierReturn12601 => "CA:12601@RTC12601.20133391"
  | .carrierReturn12602 => "CA:12602@RTC12602.20133394"
  | .carrierReturn12631 => "CA:12631@RTC12631.20133397"
  | .carrierReturn12632 => "CA:12632@RTC12632.201333100"
  | .carrierReturn12636 => "CA:12636@RTC12636.2017561231"
  | .carrierReturn12679 => "CA:12679@RTC12679.201333109"
  | .carrierReturn12681 => "CA:12681@RTC12681.201333112"
  | .carrierReturn12801 => "CA:12801@RTC12801.201333115"
  | .carrierReturn12951 => "CA:12951@RTC12951.202449932"
  | .carrierReturn12977 => "CA:12977@RTC12977.202449933"
  | .carrierReturn12983 => "CA:12983@RTC12983.201333124"
  | .carrierReturn12984 => "CA:12984@RTC12984.201333127"
  | .carrierReturn13203 => "CA:13203@RTC13203.19941010223.6"
  | .carrierReturn13210 => "CA:13210@RTC13210.20118332"
  | .carrierReturn13220 => "CA:13220@RTC13220.199311423"
  | .carrierReturn13222 => "CA:13222@RTC13222.199311423"
  | .carrierReturn12631_5 => "CA:12631.5@RTC12631.5.202143219"
  | .carrierReturn12636_5 => "CA:12636.5@RTC12636.5.201333106"
  | .carrierReturn12983_1 => "CA:12983.1@RTC12983.1.199572122"
  | .estateHistory13402 => "CA:13402@RTC13402.20003633"
  | .estateHistory13501 => "CA:13501@RTC13501.1982153515"
  | .estateHistory13516 => "CA:13516@RTC13516.1982153515"
  | .estateHistory13550 => "CA:13550@RTC13550.20003636"
  | .estateHistory13563 => "CA:13563@RTC13563.20036975"
  | .estateHistory13610 => "CA:13610@RTC13610.19836452"
  | .estateHistory13830 => "CA:13830@RTC13830.1982153515"
  | .estateHistory14151 => "CA:14151@RTC14151.1982153515"
  | .estateHistory14202 => "CA:14202@RTC14202.1982153515"
  | .estateHistory14203 => "CA:14203@RTC14203.1982153515"
  | .estateHistory14251 => "CA:14251@RTC14251.201115569"
  | .estateHistory14302 => "CA:14302@RTC14302.1982153515"
  | .estateHistory16710 => "CA:16710@RTC16710.198711384"
  | .estateHistory16720 => "CA:16720@RTC16720.19771079"
  | .estateHistory16721 => "CA:16721@RTC16721.19771079"
  | .estateHistory16730 => "CA:16730@RTC16730.19771079"
  | .estateHistory16910 => "CA:16910@RTC16910.201115570"
  | .fuelRefund8101 => "CA:8101@RTC8101.20124931"
  | .fuelRefund8102 => "CA:8102@RTC8102.20036972"
  | .fuelRefund8109 => "CA:8109@RTC8109.1997769"
  | .fuelRefund60501 => "CA:60501@RTC60501.20154811"
  | .fuelRefund60502 => "CA:60502@RTC60502.19977615"
  | .fuelRefund60503 => "CA:60503@RTC60503.19983507"
  | .fuelRefund60512 => "CA:60512@RTC60512.19953416"
  | .fuelReceipts8351 => "CA:8351@RTC8351.201216"
  | .fuelReceipts60652 => "CA:60652@RTC60652.199491217"
  | .fuelReceipts8352_1 => "CA:8352.1@RTC8352.1.2000105345"
  | .fuelReceipts8352_3 => "CA:8352.3@RTC8352.3.20123230"
  | .fuelReceipts8352_4 => "CA:8352.4@RTC8352.4.2017528"
  | .fuelReceipts8352_5 => "CA:8352.5@RTC8352.5.2017529"
  | .fuelReceipts8352_6 => "CA:8352.6@RTC8352.6.2017530"
  | .fuelReceipts8352_8 => "CA:8352.8@RTC8352.8.2008179199"
  | .transportVote8501 => "CA:8501@RTC8501.19978781"
  | .transportVote8503 => "CA:8503@RTC8503.20021611"
  | .transportVote8504 => "CA:8504@RTC8504.199972413"
  | .transportVote8513 => "CA:8513@RTC8513.19978781"
  | .transportVote8514 => "CA:8514@RTC8514.19978781"
  | .transportVote8516 => "CA:8516@RTC8516.19978781"
  | .transportVote8520 => "CA:8520@RTC8520.19978781"
  | .transportVote8524 => "CA:8524@RTC8524.19978781"
  | .transportVote8525 => "CA:8525@RTC8525.19978781"
  | .transportVote9501 => "CA:9501@RTC9501.199555539"
  | .transportVote9502 => "CA:9502@RTC9502.198210852"
  | .transportVote9503 => "CA:9503@RTC9503.198154114"

def Code.words : Code → List String
  -- CA:12002@RTC12002.1974311
  | .carrierPremium12002 =>
    ["“Ocean marine insurance” means insurance written within this state upon hulls, freights, or disbursements, or upon goods, wares, merchandise, and all other personal property and interests therein, in course of exportation from, importation into any country, or transportation coastwise, including transportation by land or water from point of origin to final destination in respect to, appertaining to, or in connection with, any and all risks or perils of navigation, transit or transportation, any portion of which exportation, importation, transportation, navigation, transit, or shipment is upon any ocean, and upon the property while being prepared for and while awaiting shipment, and during any delays, storage, transshipment or reshipment incident to or in connection with the shipment or transportation. “Ocean marine insurance” includes marine builders and war-risk insurance.",
    "“Ocean marine insurance” does not, for the purpose of taxation of such insurance as provided in subdivision (g) of Section 28 of Article XIII of the Constitution, include insurance written upon:",
    "(a) A hull, which is not a documented vessel registered with the Transportation Department of the United States; or",
    "(b) Anything carried in, attached to, used in transportation of or any risk written in connection with any hull defined in (a) above, unless:",
    "The insurance is upon a customary ocean marine form and such hull and the risks mentioned in (b) above are covered for one who is in the business of:",
    "(1) Renting or chartering boats;",
    "(2) Using boats himself for commercial purposes; or",
    "(3) Building or repairing boats.",
    "Insurance not included in “ocean marine insurance” by this section shall be taxed in accordance with the other provisions of subdivision (g) of Section 28 of Article XIII of the Constitution.",
    "The 1969 amendment of this section shall be construed as a restatement and continuation of the law existing prior to such amendment."]
  -- CA:12003@RTC12003.19671007
  | .carrierPremium12003 =>
    ["“Insurer” as used in this part includes each of the following:",
    "(a) Insurance companies or associations.",
    "(b) Reciprocal or interinsurance exchanges, together with their corporate or other attorneys in fact considered as a single unit.",
    "(c) The State Compensation Insurance Fund.",
    "As used in this section, “companies” includes persons, partnerships, joint stock associations, companies and corporations."]
  -- CA:12009@RTC12009.2013332
  | .carrierPremium12009 =>
    ["(a) “Medi-Cal managed care plan” or “plan” means any individual, organization, or entity, other than an insurer as described in Section 12003 or a dental managed care plan as described in Section 14087.46 of the Welfare and Institutions Code, that enters into a contract with the State Department of Health Care Services pursuant to Article 2.7 (commencing with Section 14087.3), Article 2.8 (commencing with Section 14087.5), Article 2.81 (commencing with Section 14087.96), Article 2.82 (commencing with Section 14087.98), Article 2.9 (commencing with Section 14088), or Article 2.91 (commencing with Section 14089) of Chapter 7 of, or pursuant to Article 1 (commencing with Section 14200) or Article 7 (commencing with Section 14490) of Chapter 8 of, Part 3 of Division 9 of the Welfare and Institutions Code.",
    "(b) This section shall become operative on July 1, 2012."]
  -- CA:12073@RTC12073.1941113
  | .carrierPremium12073 =>
    ["“Underwriting profit,” as respects any one calendar year, means the amount arrived at by deducting from the net earned premiums of that calendar year on ocean marine insurance contracts written within the United States:",
    "(a) Losses incurred.",
    "(b) Expenses incurred.",
    "In arriving at “underwriting profit” there shall not be deducted as expenses incurred an amount exceeding 40 per cent of the gross premiums on ocean marine insurance contracts written during the current calendar year."]
  -- CA:12074@RTC12074.1941113
  | .carrierPremium12074 =>
    ["“Net earned premiums” means the amount arrived at by:",
    "(a) Deducting all return premiums, premiums on policies not taken, and premiums paid for reinsurance, from",
    "(b) Gross premiums on ocean marine insurance contracts written during the current calendar year, to which remainder is added",
    "(c) Unearned premiums on outstanding ocean marine business at the end of the preceding calendar year, and from which sum is deducted",
    "(d) Unearned premiums on outstanding ocean marine business at the end of the current calendar year."]
  -- CA:12104@RTC12104.1961740
  | .carrierPremium12104 =>
    ["If the insurer has transacted ocean marine insurance in this State in each of the three calendar years immediately preceding the year in which a tax return is required to be filed, the tax shall be computed as follows:",
    "(a) Divide the average annual premiums of the insurer from ocean marine insurance written by it in this State during the preceding three calendar years by the average annual premiums of the insurer from all ocean marine insurance written in the United States during such calendar years.",
    "(b) Multiply the insurer’s average annual underwriting profit from ocean marine insurance written within the United States during the preceding three calendar years by the figure derived in (a).",
    "(c) Multiply the amount derived in (b) by 5 percent."]
  -- CA:12201@RTC12201.2013335
  | .carrierPremium12201 =>
    ["(a) Every insurer doing business in this state shall annually pay to the state a tax on the bases, at the rates, and subject to the deductions from the tax hereinafter specified. For purposes of the tax imposed by this chapter, “insurer” shall be deemed to include a home protection company as defined in Section 12740 of the Insurance Code.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12202@RTC12202.1982327160
  | .carrierPremium12202 =>
    ["The rate of tax to be applied to the basis of the annual tax in respect to each year is 2.35 percent except the rate to be applied to the basis in respect to the years 1982, 1983, 1984, and 1985 is 2.33 percent and except that as to gross premiums received upon policies or contracts issued in connection with a pension plan or profit-sharing plan exempt or qualified under Section 401(a), 403(b), 404, 408(b), or 501(a) of the United States Internal Revenue Code as they may be amended or renumbered from time to time, the rate of tax shall be the percentage set forth below opposite each year:",
    "Year | Percentage 1960 | 2.15 1961 | 1.95 1962 | 1.75 1963 | 1.55 1964 | 1.35 1965 through 1968 | 1.00 1969 and each year thereafter | 0.50"]
  -- CA:12204@RTC12204.2013338
  | .carrierPremium12204 =>
    ["(a) The tax imposed on insurers by this chapter is in lieu of all other taxes and licenses, state, county, and municipal, upon those insurers and their property, except:",
    "(1) Taxes upon their real estate.",
    "(2) Any retaliatory exactions imposed by paragraph (3) of subdivision (f) of Section 28 of Article XIII of the California Constitution.",
    "(3) The tax on ocean marine insurance.",
    "(4) Motor vehicle and other vehicle registration license fees and any other tax or license fee imposed by the state upon vehicles, motor vehicles, or the operation thereof.",
    "(5) That each corporate or other attorney-in-fact of a reciprocal or interinsurance exchange shall be subject to all taxes imposed upon corporations or others doing business in the state, other than taxes on income derived from its principal business as attorney-in-fact.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12208@RTC12208.19998083
  | .carrierPremium12208 =>
    ["(a) There shall be allowed as a credit against the amount of tax, as defined in Section 28 of Article XIII of the California Constitution, an amount equal to the amount of the gross premiums tax due from the insurer on account of pilot project insurance for previously uninsured motorists.",
    "(b) As used in this section “pilot project insurance for previously uninsured motorists” means motor vehicle liability insurance issued by an insurer under Article 5.5 (commencing with Section 11629.7) or Article 5.6 (commencing with Section 11629.9) of Chapter 1 of Part 3 of Division 2 of the Insurance Code, with respect to an insured who, at the time of the issuance, owned or operated a motor vehicle without proof of financial responsibility as defined in Section 16020 of the Vehicle Code, and any renewal of that insurance."]
  -- CA:12209@RTC12209.202235
  | .carrierPremium12209 =>
    ["(a) Notwithstanding Sections 12207 and 12208 to the contrary, for the years 2020 and 2021, the total amount of all credits otherwise allowable under Sections 12207 and 12208, including any credit amount allowed to be carried over pursuant to those sections or subdivision (c), shall not reduce the “tax,” as described by Section 12201, by more than five million dollars ($5,000,000) for a given year.",
    "(b) (1) The amount of any credit otherwise allowable for a year under Section 12207 that is not allowed due to the application of this section shall remain a credit carryover amount under Section 12207.",
    "(2) The carryover period for any credit allowable under Section 12207 that is not allowed due to the application of this section shall be increased by the number of years the credit or any portion thereof was not allowed.",
    "(c) The amount of any credit otherwise allowable for a year under Section 12208 that was not allowed due to the application of this section may be carried over to reduce the “tax,” as described by Section 12201, for the following year, and succeeding years if necessary, until the credit amount or any portion thereof that was not allowed due to the application of this section is exhausted. However, any credit amount under Section 12208 that is allowed to be carried over pursuant to this subdivision is also subject to the limitation in subdivision (a).",
    "(d) The limitation under subdivision (a) shall not apply to the credit allowed by Section 12206 (relating to credit for low-income housing)."]
  -- CA:12210@RTC12210.20006141
  | .carrierPremium12210 =>
    ["(a) A life insurer or life insurance agent shall inform his or her client of the tax imposed under this part.",
    "(b) A life insurer or life insurance agent who quotes only one price that includes the gross premiums tax is exempt from compliance with the requirements of subdivision (a)."]
  -- CA:12231@RTC12231.1961740
  | .carrierPremium12231 =>
    ["In the case of an insurer transacting title insurance in this State, the basis of the tax is, in respect to each year, all income upon business done in this State, except:",
    "(a) Interest and dividends.",
    "(b) Rents from real property.",
    "(c) Profits from the sale or other disposition of investments.",
    "(d) Income from investments."]
  -- CA:12251@RTC12251.20143627
  | .carrierPremium12251 =>
    ["(a) Each calendar year, insurers transacting insurance in this state and whose annual tax for the preceding calendar year was twenty thousand dollars ($20,000) or more shall make prepayments of the annual tax for the current calendar year imposed by Section 28 of Article XIII of the California Constitution and this part, provided that prepayments shall not be made with respect to the tax on ocean marine insurance underwriting profit or any retaliatory tax.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12253@RTC12253.20133316
  | .carrierPremium12253 =>
    ["(a) Each insurer required to make prepayments shall remit them on or before each of the dates of April 1, June 1, September 1, and December 1 of the current calendar year. Remittances for prepayments shall be made payable to the Controller and shall be delivered to the office of the commissioner, accompanied by a prepayment form prescribed by the commissioner.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12254@RTC12254.20163201
  | .carrierPremium12254 =>
    ["(a) The amount of each prepayment shall be 25 percent of the amount of the annual insurance tax liability reported on the return of the insurer for the preceding calendar year.",
    "(b) In establishing the prepayment amount of an insurer that has acquired the business of another insurer, the amount of tax liability of the acquiring insurer reported for the preceding calendar year shall be deemed to include the amount of tax liability of the acquired insurer reported for that year.",
    "(c) Notwithstanding subdivision (a), for a health insurer subject to Section 12202.2 both of the following shall apply:",
    "(1) On or after July 1, 2016, and on or before June 30, 2019, a prepayment shall not be required.",
    "(2) The amount of each prepayment due after June 30, 2019, shall be 25 percent of the amount of what the annual insurance tax liability reported on the return of the insurer for the preceding calendar year would have been if Section 12202.2 had never been operative.",
    "(d) This section shall become operative on July 1, 2013."]
  -- CA:12257@RTC12257.20133322
  | .carrierPremium12257 =>
    ["(a) If the total amount of prepayments for any calendar year exceeds the amount of annual tax for that year, the excess shall be treated as an overpayment of annual tax and, at the election of the insurer, may be credited against the amounts due and payable for the first prepayment of the following year. Any amount of the overpayment not so credited shall be allowed as a credit or refund under Article 2 (commencing with Section 12977) of Chapter 7 of this part.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12258@RTC12258.2017561229
  | .carrierPremium12258 =>
    ["(a) Any insurer that fails to pay any prepayment within the time required shall pay a penalty of 10 percent of the amount of the required prepayment, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the due date of the prepayment until the date of payment but not for any period after the due date of the annual tax. Assessments of prepayment deficiencies may be made in the manner provided by deficiency assessments of the annual tax.",
    "(b) Notwithstanding any other law, if a Medi-Cal managed care plan, as defined in subdivision (a) of Section 12009, receives additional amounts includable in its total operating revenue, as defined in Section 12241, for the service periods from January 1, 2009, to June 30, 2013, inclusive, those amounts shall continue to be subject to the tax imposed by Section 12201, as added by Section 4 of Chapter 33 of the Statutes of 2013, as added by Section 5 of Chapter 157 of the Statutes of 2009, as added by Section 31 of Chapter 717 of the Statutes of 2010, and as added by Section 2 of Chapter 11 of the First Extraordinary Session of the Statutes of 2011, and 100 percent of the tax continues to be due and shall be submitted to the Department of Insurance no later than 30 days after receipt of those amounts.",
    "(c) This section does not apply to an insurer subject to paragraph (1) of subdivision (c) of Section 12254."]
  -- CA:12260@RTC12260.20143628
  | .carrierPremium12260 =>
    ["(a) Notwithstanding any other provision of this article, the commissioner may relieve an insurer of its obligation to make prepayments if the insurer establishes to the satisfaction of the commissioner that either the insurer has ceased to transact insurance in this state, or the insurer’s annual tax for the current year will be less than twenty thousand dollars ($20,000).",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12301@RTC12301.20133331
  | .carrierReturn12301 =>
    ["(a) The taxes imposed upon insurers by Section 28 of Article XIII of the California Constitution and this part, except with respect to taxes on ocean marine insurance and retaliatory taxes, are due and payable annually on or before April 1 of the year following the calendar year in which the insurer engaged in the business of insurance or transacted insurance in this state. The taxes imposed with respect to ocean marine insurance are due and payable on or before June 15 of that year.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12302@RTC12302.20133334
  | .carrierReturn12302 =>
    ["(a) On or before April 1 (or June 15 with respect to taxes on ocean marine insurance) every person that is subject to any tax imposed by Section 28 of Article XIII of the California Constitution or this part, in respect to the preceding calendar year shall file, in duplicate, an insurance tax return with the commissioner in the form as the commissioner may prescribe. The return shall show that information pertaining to its insurance business in this state as will reflect the basis of its tax as set forth in Chapter 2 (commencing with Section 12071) and Chapter 3 (commencing with Section 12201) of this part, the computation of the amount of tax for the period covered by the return, the total amount of any tax prepayments made pursuant to Article 5 (commencing with Section 12251) of Chapter 3 of this part, and any other information as the commissioner may require to carry out the purposes of this part. Separate returns shall be filed with respect to the following kinds of insurance:",
    "(1) Life insurance (or life insurance and disability insurance).",
    "(2) Ocean marine insurance.",
    "(3) Title insurance.",
    "(4) Insurance other than life insurance (or life insurance and disability insurance), ocean marine insurance or title insurance.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12303@RTC12303.20133337
  | .carrierReturn12303 =>
    ["(a) Every return required by this article to be filed with the commissioner shall be signed by the insurer or an executive officer of the insurer and shall be made under oath or contain a written declaration that it is made under penalty of perjury. A return of a foreign insurer may be signed and verified by its manager residing within this state. A return of an alien insurer may be signed and verified by the United States manager of the insurer.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12304@RTC12304.20133340
  | .carrierReturn12304 =>
    ["(a) Blank forms of returns shall be furnished by the commissioner on application, but failure to secure the form shall not relieve any insurer from making or filing a timely return.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12305@RTC12305.20133343
  | .carrierReturn12305 =>
    ["(a) The insurer required to file a return shall deliver the return in duplicate, together with a remittance payable to the Controller, for the amount of tax computed and shown thereon, less any prepayments made pursuant to Article 5 (commencing with Section 12251) of Chapter 3 of this part, to the office of the commissioner.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12307@RTC12307.20133346
  | .carrierReturn12307 =>
    ["(a) Any insurer that is granted an extension shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from April 1 until the date of payment.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12412@RTC12412.20133349
  | .carrierReturn12412 =>
    ["(a) Upon receipt of the duplicate copy of the return of an insurer the board shall initially assess the tax in accordance with the data as reported by the insurer on the return.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12413@RTC12413.20133352
  | .carrierReturn12413 =>
    ["(a) The board shall promptly transmit notice of its initial assessment to the commissioner and the Controller, and if the initial assessment differs from the amount computed by the insurer, notice shall also be given to the insurer.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12421@RTC12421.20133355
  | .carrierReturn12421 =>
    ["(a) As soon as practicable after an insurer’s or surplus line broker’s return is filed, the commissioner shall examine it, together with any information within his or her possession or that may come into his or her possession, and he or she shall determine the correct amount of tax of the insurer or surplus line broker.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12422@RTC12422.20133358
  | .carrierReturn12422 =>
    ["(a) If the commissioner determines that the amount of tax disclosed by the insurer’s tax return and assessed by the board is less than the amount of tax disclosed by his or her examination, he or she shall propose, in writing, to the board a deficiency assessment for the difference. The proposal shall set forth the basis for the deficiency assessment and the details of its computation.",
    "(b) If the commissioner determines that the amount of tax disclosed by the surplus line broker’s tax return is less than the amount of tax disclosed by his or her examination, he or she shall propose, in writing, to the board a deficiency assessment for the difference. The proposal shall set forth the basis for the deficiency assessment and the details of its computation.",
    "(c) This section shall become operative on July 1, 2013."]
  -- CA:12423@RTC12423.20133361
  | .carrierReturn12423 =>
    ["(a) If an insurer or surplus line broker fails to file a return, the commissioner may require a return by mailing notice to the insurer or surplus line broker to file a return by a specified date or he or she may without requiring a return, or upon no return having been filed pursuant to the demand therefor, make an estimate of the amount of tax due for the calendar year or years in respect to which the insurer or surplus line broker failed to file the return. The estimate shall be made from any available information which is in the commissioner’s possession or may come into his or her possession, and the commissioner shall propose, in writing, to the board a deficiency assessment for the amount of the estimated tax. The proposal shall set forth the basis of the estimate and the details of the computation of the tax.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12427@RTC12427.20133364
  | .carrierReturn12427 =>
    ["(a) The board shall promptly notify the insurer or surplus line broker of a deficiency assessment made against the insurer or surplus line broker.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12428@RTC12428.20133367
  | .carrierReturn12428 =>
    ["(a) An insurer or surplus line broker against which a deficiency assessment is made under Section 12424 or 12425 may petition for redetermination of the deficiency assessment within 30 days after service upon the insurer or surplus line broker of the notice thereof, by filing with the board a written petition setting forth the grounds of objection to the deficiency assessment and the correction sought. At the time the petition is filed with the board, a copy of the petition shall be filed with the commissioner.",
    "If a petition for redetermination is not filed within the period prescribed by this section, the deficiency assessment becomes final and due and payable at the expiration of that period.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12429@RTC12429.20133370
  | .carrierReturn12429 =>
    ["(a) If a petition for redetermination of a deficiency assessment is filed within the time allowed under Section 12428, the board shall reconsider the deficiency assessment and, if the insurer or surplus line broker has so requested in the petition, shall grant an oral hearing for the presentation of evidence and argument before the board or its authorized representative. The board shall give the petitioner and the commissioner at least 20 days’ notice of the time and place of hearing. The hearing may be continued from time to time as may be necessary.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12431@RTC12431.20133373
  | .carrierReturn12431 =>
    ["(a) The order or decision of the board upon a petition for redetermination of a deficiency assessment becomes final 30 days after service on the insurer or surplus line broker of a notice thereof, and any resulting deficiency assessment is due and payable at the time the order or decision becomes final.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12433@RTC12433.20133376
  | .carrierReturn12433 =>
    ["(a) If before the expiration of the time prescribed in Section 12432 for giving of a notice of deficiency assessment the insurer or surplus line broker has consented in writing to the giving of the notice after that time, the notice may be given at any time prior to the expiration of the time agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12434@RTC12434.20133379
  | .carrierReturn12434 =>
    ["(a) Any notice required by this article shall be placed in a sealed envelope, with postage paid, addressed to the insurer or surplus line broker at its address as it appears in the records of the commissioner or the board. The giving of notice shall be deemed complete at the time of deposit of the notice in the United States Post Office, or a mailbox, subpost office, substation or mail chute or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason. In lieu of mailing, a notice may be served personally by delivering to the person to be served and service shall be deemed complete at the time of the delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12491@RTC12491.2017561230
  | .carrierReturn12491 =>
    ["(a) Every tax levied upon an insurer under the provisions of Article XIII of the California Constitution and of this part is a lien upon all property and franchises of every kind and nature belonging to the insurer, and has the effect of a judgment against the insurer.",
    "(b) (1) Every tax levied upon a surplus line broker under Part 7.5 (commencing with Section 13201) is a lien upon all property and franchises of every kind and nature belonging to the surplus line broker, and has the effect of a judgment against the surplus line broker.",
    "(2) A lien levied pursuant to this subdivision shall not exceed the amount of unpaid tax collected by the surplus line broker."]
  -- CA:12493@RTC12493.20133385
  | .carrierReturn12493 =>
    ["(a) Every lien has the effect of an execution duly levied against all property of a delinquent insurer or surplus line broker.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12494@RTC12494.20133388
  | .carrierReturn12494 =>
    ["(a) No judgment is satisfied nor lien removed until either:",
    "(1) The taxes, interest, penalties, and costs are paid.",
    "(2) The insurer’s or surplus line broker’s property is sold for the payment thereof.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12601@RTC12601.20133391
  | .carrierReturn12601 =>
    ["(a) Amounts of taxes, interest, and penalties not remitted to the commissioner with the original return of the insurer shall be payable to the Controller.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12602@RTC12602.20133394
  | .carrierReturn12602 =>
    ["(a) On and after January 1, 1994, and before January 1, 1995, each insurer whose annual taxes exceed fifty thousand dollars ($50,000) shall make payment by electronic funds transfer, as defined by Section 45 of the Insurance Code. On and after January 1, 1995, each insurer whose annual taxes exceed twenty thousand dollars ($20,000) shall make payment by electronic funds transfer. The insurer shall choose one of the acceptable methods described in Section 45 of the Insurance Code for completing the electronic funds transfer.",
    "(b) Payment shall be deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment shall be deemed to occur on the date settlement occurs.",
    "(c) (1) Any insurer required to remit taxes by electronic funds transfer pursuant to this section that remits those taxes by means other than an appropriate electronic funds transfer, shall be assessed a penalty in an amount equal to 10 percent of the taxes due at the time of the payment.",
    "(2) If the Department of Insurance finds that an insurer’s failure to make payment by an appropriate electronic funds transfer in accordance with subdivision (a) is due to reasonable cause or circumstances beyond the insurer’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that insurer shall be relieved of the penalty provided in paragraph (1).",
    "(3) Any insurer seeking to be relieved of the penalty provided in paragraph (1) shall file with the Department of Insurance a statement under penalty of perjury setting forth the facts upon which the claim for relief is based.",
    "(d) This section shall become operative on July 1, 2013."]
  -- CA:12631@RTC12631.20133397
  | .carrierReturn12631 =>
    ["(a) Any insurer that fails to pay any tax, except a tax determined as a deficiency assessment by the board under Article 3 (commencing with Section 12421) of Chapter 4, within the time required, shall pay a penalty of 10 percent of the amount of the tax in addition to the tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the due date of the tax until the date of payment.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12632@RTC12632.201333100
  | .carrierReturn12632 =>
    ["(a) An insurer that fails to pay any deficiency assessment when it becomes due and payable shall, in addition to the deficiency assessment, pay a penalty of 10 percent of the amount of the deficiency assessment, exclusive of interest and penalties. The amount of any deficiency assessment, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the amount, or any portion thereof, would have been payable if properly reported and assessed until the date of payment.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12636@RTC12636.2017561231
  | .carrierReturn12636 =>
    ["(a) If the board finds that an insurer’s failure to make a timely return or payment is due to reasonable cause and to circumstances beyond the insurer’s control, and which occurred despite the exercise of ordinary care and in the absence of willful neglect, the insurer may be relieved of the penalty provided by Section 12258, 12287, 12631, 12632, or 12633.",
    "(b) Any insurer seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which the claim for relief is based."]
  -- CA:12679@RTC12679.201333109
  | .carrierReturn12679 =>
    ["(a) If an insurer’s right to do business has been forfeited or its corporate powers suspended, service of summons may be made upon the persons designated by law to be served as agents or officers of the insurer, and these persons are the agents of the insurer for all purposes necessary in order to prosecute the action. In the case of corporations whose powers have been suspended, the persons constituting the board of directors may defend the action.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12681@RTC12681.201333112
  | .carrierReturn12681 =>
    ["(a) In the action, a certificate of the Controller or of the secretary of the board, showing unpaid taxes against an insurer is prima facie evidence of:",
    "(1) The assessment of the taxes.",
    "(2) The delinquency.",
    "(3) The amount of the taxes, interest, and penalties due and unpaid to the state.",
    "(4) That the insurer is indebted to the state in the amount of taxes, interest, and penalties appearing unpaid.",
    "(5) That there has been compliance with all the requirements of law in relation to the assessment of the taxes.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12801@RTC12801.201333115
  | .carrierReturn12801 =>
    ["(a) Annually, between December 10th and 15th, the Controller shall transmit to the commissioner a statement showing the names of all insurers that failed to pay on or before December 10th the whole or any portion of the tax that became delinquent in the preceding June or which has been unpaid for more than 30 days from the date it became due and payable as a deficiency assessment under this part or the whole or any part of the interest or penalties due with respect to the tax. The statement shall show the amount of the tax, interest, and penalties due from each insurer.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12951@RTC12951.202449932
  | .carrierReturn12951 =>
    ["(a) If any amount has been illegally assessed, the board shall set forth that fact in its records, certify the amount determined to be assessed in excess of the amount legally assessed and the insurer or surplus line broker against which the assessment was made, and authorize the cancellation of the amount upon the records of the Controller and the board. The board shall mail a notice to the insurer or surplus line broker of any cancellation authorized. Any determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12977@RTC12977.202449933
  | .carrierReturn12977 =>
    ["(a) If the board determines that any tax, interest, or penalty has been paid more than once or has been erroneously or illegally collected or computed, the board shall set forth that fact in its records of the board, certify the amount of the taxes, interest, or penalties collected in excess of what was legally due, and from whom they were collected or by whom paid, and certify the excess to the Controller for credit or refund.",
    "(b) The Controller upon receipt of a certification for credit or refund shall credit the excess on any amounts then due and payable from the insurer or surplus line broker under this part and refund the balance.",
    "(c) Any determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.",
    "(d) This section shall become operative on July 1, 2013."]
  -- CA:12983@RTC12983.201333124
  | .carrierReturn12983 =>
    ["(a) Interest shall be allowed upon the amount of any overpayment of tax by an insurer pursuant to this part at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the monthly period following the period during which the overpayment was made. For purposes of this section, “monthly period” means the month commencing on the day after the due date of the payment through the same date as the due date in each successive month. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "(b) The interest shall be paid as follows:",
    "(1) In the case of a refund, to the last day of the calendar month following the date upon which the claimant is notified in writing that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(2) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied.",
    "(c) This section shall become operative on July 1, 2013."]
  -- CA:12984@RTC12984.201333127
  | .carrierReturn12984 =>
    ["(a) If the board determines that any overpayment has been made intentionally or made not incident to a bona fide and orderly discharge of a liability reasonably assumed by the insurer or surplus line broker to be imposed by law, no interest shall be allowed on the overpayment.",
    "(b) If any insurer or surplus line broker which has filed a claim for refund requests the board to defer action on its claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the insurer or surplus line broker requests the board to defer action on the claim.",
    "(c) This section shall become operative on July 1, 2013."]
  -- CA:13203@RTC13203.19941010223.6
  | .carrierReturn13203 =>
    ["For purposes of this part:",
    "(a) “Person” means an individual, bank, corporation, partnership, limited liability company, society, association, organization, joint stock company, estate, or trust, or a receiver, trustee, assignee, referee or any other person acting in a fiduciary capacity, whether appointed by a court or otherwise, or any combination thereof.",
    "(b) “Taxpayer” means any person subject to the tax imposed by this part."]
  -- CA:13210@RTC13210.20118332
  | .carrierReturn13210 =>
    ["(a) For gross premiums paid or to be paid on insurance contracts that take effect or are renewed on or after January 1, 1994, every California home state insured as defined by subdivision (f) of Section 1760.1 of the Insurance Code, who effects insurance governed by Chapter 6 (commencing with Section 1760) of Part 2 of Division 1 of the Insurance Code shall pay a gross premium tax of 3 percent charged for the use of the state, less 3 percent of returned premiums that were subject to the tax received by reason of cancellation or reduction of premium.",
    "(1) This section shall not apply to any of the following:",
    "(A) Insurance coverage for which a tax on the gross premium is due or has been paid pursuant to Section 1775.5 of the Insurance Code.",
    "(B) Gross premiums paid and returned premiums received by that California home state insured as defined by subdivision (f) of Section 1760.1 of the Insurance Code, upon business governed by the provisions of Section 1760.5 of the Insurance Code.",
    "(C) Insurance coverage for which a tax on the gross premium is due or has been paid pursuant to Section 132 of the Insurance Code.",
    "(2) If during any calendar quarter 3 percent of the returned premiums received that were subject to the tax imposed by this part exceed 3 percent of the gross premiums paid or to be paid by that person on contracts that took effect or were renewed in that calendar quarter, then that person may either carry forward the excess to a succeeding calendar quarter and apply it as a credit against the 3 percent of gross premiums paid or to be paid by that person in the succeeding calendar quarter, or the person may elect to receive, and be paid a refund equal to the amount of taxes paid by the person on the excess of returned premiums received over gross premiums paid or to be paid.",
    "(b) For purposes of determining the tax, the total gross premium paid or to be paid for all nonadmitted insurance placed in a single transaction with one underwriter or group of underwriters, whether in one or more policies, in that calendar quarter during which the taxable insurance contract or contracts took effect or were renewed, shall be the entire gross premium charged on all nonadmitted insurance for the California home state insured as defined by subdivision (f) of Section 1760.1 of the Insurance Code.",
    "(c) Subdivision (b) shall not apply to interstate motor transit operations conducted between this and other states. With respect to those operations, the tax shall be payable on the entire premium charged on all nonadmitted insurance, less any of the following:",
    "(1) The portion of the premium that is determined to have been charged for operations in other states that have taxed the premium on operations in states of an insured maintaining its headquarters office in this state.",
    "(2) The premium for any operations outside of this state of an insured who maintains a headquarters operating office outside of this state and a branch office in this state."]
  -- CA:13220@RTC13220.199311423
  | .carrierReturn13220 =>
    ["(a) Every person subject to this part shall file with the Franchise Tax Board a return prescribed by the board on or before the first day of the third month following the close of the calendar quarter during which a taxable insurance contract took effect or was renewed.",
    "(b) In accordance with forms and instructions, the tax, penalties, and interest imposed by this part shall be administered and enforced by the Franchise Tax Board as though they are taxes imposed under Part 10 (commencing with Section 17001). Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or any other applicable law shall apply for this purpose in the same manner and with the same force and effect as if the language of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or the other applicable law is incorporated in full into this part, except to the extent that the provision is either inconsistent with a provision of this part, is not relevant to this part, or is otherwise provided for under this part.",
    "(c) The following penalties shall apply, in lieu of those penalties provided under Part 10.2 (commencing with Section 18401):",
    "(1) A penalty of 10 percent of the amount of the payment due is imposed upon any person who fails to make the necessary payment within the time required.",
    "(2) For any part of a payment required that was not made within the time required by law, when the nonpayment or late payment was due to fraud on the part of the taxpayer, a penalty of 25 percent of the amount unpaid shall be added thereto, in addition to all other penalties otherwise imposed.",
    "(d) (1) Except as provided in paragraph (2), interest shall be allowed and paid on any refund provided under paragraph (2) of subdivision (a) of Section 13210 from the date the claim for refund is filed. No interest shall be allowed or paid on amounts credited to succeeding calendar quarters as provided under paragraph (2) of subdivision (a) of Section 13210.",
    "(2) If an amount refunded as provided under paragraph (2) of subdivision (a) of Section 13210 within 120 days after a claim or return is filed, or within 120 days after the last date for filing the tax return, whichever is later, no interest shall be allowed on the amount of the refund.",
    "(e) The period of limitation for allowing or making refunds or credits as provided under paragraph (2) of subdivision (a) of Section 13210 shall be the period of limitations for allowing or making refunds or credits of overpayments under Part 10.2 (commencing with Section 18401), except that the “date of cancellation or reduction of premium” shall be substituted for “date of overpayment.”"]
  -- CA:13222@RTC13222.199311423
  | .carrierReturn13222 =>
    ["(a) All amounts collected shall be transmitted to the Treasurer and deposited in the State Treasury to the credit of the Insurance Tax Fund that is created by Section 13151.",
    "(b) Moneys in the Insurance Tax Fund shall be drawn therefrom for the purpose of paying refunds under this part."]
  -- CA:12631.5@RTC12631.5.202143219
  | .carrierReturn12631_5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax or prepayment was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax or prepayment was made one business day after the date the tax or prepayment was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax or prepayment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, or a determination where no return has been filed.",
    "(e) This section shall only apply to electronic payments or prepayments of taxes."]
  -- CA:12636.5@RTC12636.5.201333106
  | .carrierReturn12636_5 =>
    ["(a) Every payment on an insurer’s or surplus line broker’s delinquent annual tax shall be applied as follows:",
    "(1) First, to any interest due on the tax.",
    "(2) Second, to any penalty imposed by this part.",
    "(3) The balance, if any, to the tax itself.",
    "(b) This section shall become operative on July 1, 2013."]
  -- CA:12983.1@RTC12983.1.199572122
  | .carrierReturn12983_1 =>
    ["Interest shall be allowed upon the amount of any overpayment of tax by a surplus line broker pursuant to this part at the rate of 1 percent per calendar month or fraction thereof, from the first day of the monthly period following the period during which the overpayment was made. For purposes of this section, “monthly period” means the month commencing on the day after the due date of the payment through the same date as the due date in each successive month. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the claimant is notified in writing that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:13402@RTC13402.20003633
  | .estateHistory13402 =>
    ["“Estate” or “property” means the real or personal property or interest therein included in the gross estate of a decedent or transferor, and includes all of the following:",
    "(a) All intangible personal property included in the gross estate of a resident decedent within or without the state or subject to the jurisdiction thereof.",
    "(b) All intangible personal property in California included in the gross estate of a nonresident decedent of the United States, including all stock of a corporation organized under the laws of California or which has its principal place of business or does the major part of its business in California or of a federal corporation or national bank which has its principal place of business or does the major part of its business in California, excluding, however, savings accounts in savings and loan associations operating under the authority of the Division of Savings and Loan or the Federal Home Loan Bank board and bank deposits, unless those deposits are held and used in connection with a business conducted or operated, in whole or in part, in California."]
  -- CA:13501@RTC13501.1982153515
  | .estateHistory13501 =>
    ["The personal representative of every estate subject to the tax imposed by this part who is required to file a federal estate tax return shall file with the Controller on or before the federal estate tax return is required to be filed both of the following:",
    "(a) A return for the tax due under this part.",
    "(b) A true copy of the federal estate tax return."]
  -- CA:13516@RTC13516.1982153515
  | .estateHistory13516 =>
    ["In a case not involving a false or fraudulent return or failure to file a return, if the Controller determines at any time after the tax is due, but not later than four years after the return is filed, that the tax disclosed in any return required to be filed by this part is less than the tax disclosed by his or her examination, a deficiency shall be determined. That determination may also be made within such time after the expiration of that four-year period as may be agreed upon in writing between the Controller and the personal representative.",
    "For purposes of this section, a return filed before the last day prescribed by law for filing that return shall be considered as filed on that last day."]
  -- CA:13550@RTC13550.20003636
  | .estateHistory13550 =>
    ["(a) The tax imposed by this part does not bear interest if it is paid prior to the date on which it otherwise becomes delinquent. However, if the tax is paid after that date, the tax bears interest at the rate for underpayment of estate tax provided in Section 6621(a)(2) of the Internal Revenue Code from the date it became delinquent and until it is paid. Interest under this section shall be compounded daily.",
    "(b) The amendments made by Chapter 323 of the Statutes of 1998 shall apply to delinquent amounts unpaid on or after January 1, 1999, to December 31, 2000, inclusive."]
  -- CA:13563@RTC13563.20036975
  | .estateHistory13563 =>
    ["(a) For purposes of determining interest on overpayments for periods beginning before July 1, 2002, interest shall be allowed and paid upon any overpayment of tax due under this part in the same manner as provided in Sections 6621(a)(1) and 6622 of the Internal Revenue Code.",
    "(b) For purposes of determining interest on overpayments for periods beginning on or after July 1, 2002, interest shall be allowed and paid upon any overpayment of tax due under this part at the lesser of the following:",
    "(1) Five percent.",
    "(2) The bond equivalent rate of 13-week United States Treasury bills, determined as follows:",
    "(A) The bond equivalent rate of 13-week United States Treasury bills established at the first auction held during the month of January shall be utilized for determining the appropriate rate for the following July 1 to December 31, inclusive.",
    "(B) The bond equivalent rate of 13-week United States Treasury bills established at the first auction held during the month of July shall be utilized for determining the appropriate rate for the following January 1 to June 30, inclusive.",
    "(c) For purposes of subdivision (b), in computing the amount of any interest required to be paid by the state, that interest shall be computed as simple interest, not compound interest. That interest shall be allowed from the date on which payment would have become delinquent, if not paid, or the date of actual payment, whichever is later in time, to the date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the Controller."]
  -- CA:13610@RTC13610.19836452
  | .estateHistory13610 =>
    ["(a) If any personal representative fails to pay any tax, interest, or penalty imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Except as otherwise provided in subdivision (b), the lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) Notwithstanding subdivision (a) of Section 7172 of the Government Code, all of the following apply to a state tax lien created pursuant to subdivision (a):",
    "(1) If the lien is not extinguished as in paragraph (2), (3), or (4), or otherwise released or discharged, it expires 10 years from the time a deficiency determination is issued pursuant to this part if, within that 10 years, no notice of the lien has been recorded or filed as provided in Section 7171 of the Government Code.",
    "(2) If suit or a proceeding for collection of the tax has not been instituted within 5 years after the tax becomes due and payable, the lien ceases as to any bona fide purchaser, mortgagee, or lessee of, or beneficiary under a deed of trust on, the property subject to the lien.",
    "(3) If property subject to the lien is sold, exchanged, or otherwise transferred pursuant to the Probate Code the lien ceases as to the property and attaches to the proceeds or other consideration received.",
    "(4) If property subject to the lien is mortgaged, hypothecated or leased pursuant to the Probate Code, the lien becomes subject to and subordinate to the rights and interests of the mortgagee, lessee, or other person so secured or created, and attaches to the proceeds of the mortgage, hypothecation, or lease."]
  -- CA:13830@RTC13830.1982153515
  | .estateHistory13830 =>
    ["For the purposes of this article:",
    "(a) “Executor” means an executor of the will or administrator of the estate of the decedent, but does not include an ancillary administrator nor an administrator with the will annexed if an executor named in the will has been appointed and has qualified in another state.",
    "(b) “Taxing official” means the Controller of the State of California and the designated authority of a reciprocal state.",
    "(c) “Death tax” means any tax levied by a state on account of the transfer or shifting of economic benefits in property at death, or in contemplation thereof, or intended to take effect in possession or enjoyment at or after death, whether denominated an “inheritance tax,” “transfer tax,” “succession tax,” “estate tax,” “death duty,” “death dues,” or otherwise.",
    "(d) “Interested person” means any person who may be entitled to receive, or who has received, any property or interest which may be required to be considered in computing the death tax of any state involved.",
    "(e) “State” means any state, territory, or possession of the United States, or the District of Columbia. “This state” means the State of California.",
    "(f) “Board” means board of arbitration."]
  -- CA:14151@RTC14151.1982153515
  | .estateHistory14151 =>
    ["Whenever he or she is cited as a party to any proceeding or action to determine any tax imposed by this part, or whenever he or she deems it necessary for the better enforcement of this part to secure evidence of the evasion of, or to commence or appear in any proceeding or action to determine, any such tax, the Controller may, with the consent and approval of the Attorney General:",
    "(a) Specially employ any attorney or other person in or out of the state to act for or represent him or her on the state’s behalf.",
    "(b) Incur any reasonable and necessary expense for and incident to the employment."]
  -- CA:14202@RTC14202.1982153515
  | .estateHistory14202 =>
    ["For purposes of the hearing referred to in Section 14201, the Controller has all of the following:",
    "(a) Jurisdiction to require the attendance before him or her of any person who he or she may have reason to believe possesses knowledge of any facts that will aid the Controller in the determination of the tax.",
    "(b) All the powers of a referee of the superior court."]
  -- CA:14203@RTC14203.1982153515
  | .estateHistory14203 =>
    ["The Controller may issue subpoenas for any of the following purposes:",
    "(a) Compelling the attendance of any person before him or her or the production of books and papers.",
    "(b) Determining the amount of any tax due."]
  -- CA:14251@RTC14251.201115569
  | .estateHistory14251 =>
    ["All information and records acquired by the Controller or any of his or her employees are confidential in nature, and except insofar as may be necessary for the enforcement of this part or as may be permitted by this article, shall not be disclosed by any of them.",
    "Except insofar as may be necessary for the enforcement of this part or as may be permitted by this article, any former or incumbent Controller or employee of the Controller who discloses any information acquired by any inspection or examination made pursuant to this article is guilty of a felony, and upon conviction shall be imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code."]
  -- CA:14302@RTC14302.1982153515
  | .estateHistory14302 =>
    ["The money in the Estate Tax Fund is hereby appropriated as follows:",
    "(a) To pay the refunds authorized by this part and by Part 9.5 (commencing with Section 16700).",
    "(b) The balance of the money in the fund shall, on order of the Controller, be transferred to the unappropriated surplus in the State General Fund."]
  -- CA:16710@RTC16710.198711384
  | .estateHistory16710 =>
    ["(a) A tax is hereby imposed upon every generation-skipping transfer in an amount equal to the amount allowable as a credit for state generation-skipping transfer taxes under Section 2604 of the Internal Revenue Code.",
    "(b) If any of the property transferred is real property in another state or personal property having a business situs in another state which requires the payment of a tax for which credit is received against the federal generation-skipping transfer tax, any tax due pursuant to subdivision (a) of this section shall be reduced by an amount which bears the same ratio to the total state tax credit allowable for federal generation-skipping transfer tax purposes as the value of such property taxable in such other state bears to the value of the gross generation-skipping transfer for federal generation skipping transfer tax purposes."]
  -- CA:16720@RTC16720.19771079
  | .estateHistory16720 =>
    ["Every person required to file a return reporting a generation skipping transfer under applicable federal statute and regulations shall file a return with the State Controller on or before the last day prescribed for filing the federal return.",
    "There shall be attached to the return filed with the Controller a duplicate copy of the federal return."]
  -- CA:16721@RTC16721.19771079
  | .estateHistory16721 =>
    ["The return shall contain such information and be in such form as the Controller may prescribe and shall state the amount of tax due under the provisions of this part.",
    "The return shall contain, or be verified by, a written declaration that it is made under the penalties of perjury."]
  -- CA:16730@RTC16730.19771079
  | .estateHistory16730 =>
    ["In a case not involving a false or fraudulent return or failure to file a return, if the Controller determines at any time after the tax is due, but not later than four years after the return is filed, that the tax disclosed in any return required to be filed by this part is less than the tax disclosed by his examination, a deficiency shall be determined; provided that in a case where the federal generation skipping transfer tax has been increased upon audit of the federal return, the determination may be made at any time within one year after the federal generation skipping transfer tax becomes final.",
    "For the purposes of this section, a return filed before the last day prescribed by law for filing such return shall be considered as filed on such last day."]
  -- CA:16910@RTC16910.201115570
  | .estateHistory16910 =>
    ["All information and records acquired by the Controller or any of his employees are confidential in nature, and, except insofar as may be necessary for the enforcement of this part or as may be permitted by this article, shall not be disclosed by any of them.",
    "Except insofar as may be necessary for the enforcement of this part or as may be permitted by this article, any former or incumbent Controller or employee of the Controller who discloses any information acquired by any inspection or examination made pursuant to this article is guilty of a felony, and upon conviction shall be imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code."]
  -- CA:8101@RTC8101.20124931
  | .fuelRefund8101 =>
    ["The following persons who have paid a tax for motor vehicle fuel, either directly or to the vendor from whom it was purchased, or indirectly by the adding of the amount of the tax to the price of the fuel, shall, except as otherwise provided in this part, be reimbursed and repaid the amount of the tax:",
    "(a) Any person who buys and uses the motor vehicle fuel for purposes other than operating motor vehicles upon the public highways of the state, except vehicles subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, which are used for recreational purposes or are rented or leased for recreational purposes, and, on and after July 1, 1974, except motor vehicles subject to registration under Division 3 (commencing with Section 4000) of the Vehicle Code while engaged in off-highway recreational use.",
    "(b) Any person who exports the motor vehicle fuel for use outside of this state. Motor vehicle fuel carried from this state in the fuel tank of a motor vehicle or aircraft is not deemed to be exported from this state unless the motor vehicle fuel becomes subject to tax as an “import” under the laws of the destination state.",
    "(c) Any person who sells the motor vehicle fuel to the Armed Forces of the United States for use in ships or aircraft or for use outside this state, under circumstances that would have entitled him or her to an exemption from the payment of the tax under Section 7401 had he or she been the supplier of this fuel.",
    "(d) Any person who buys and uses the motor vehicle fuel in any construction equipment which is exempt from vehicle registration pursuant to the Vehicle Code, while operated within the confines and limits of a construction project.",
    "(e) Any supplier who sells motor vehicle fuel which is sold to any consulate officer or consulate employee under circumstances which would have entitled the supplier to an exemption under paragraph (4) of subdivision (a) of Section 7401 if the supplier had sold the motor vehicle fuel directly to the consulate officer or consulate employee.",
    "(f) Any supplier who removes motor vehicle fuel at a rack and pays tax on that removal or who purchases tax-paid motor vehicle fuel outside the bulk transfer/terminal system and then delivers the tax-paid motor vehicle fuel to another approved terminal from which that supplier subsequently removes the tax-paid motor vehicle fuel at the terminal rack, but only to the extent that the supplier can show that tax on the same amount of motor vehicle fuel has been paid more than one time by the same supplier.",
    "(g) Any supplier who purchases tax-paid motor vehicle fuel in the bulk transfer/terminal system and subsequently removes the tax-paid motor vehicle fuel at the terminal rack, but only to the extent that the supplier can show that tax on the same amount of motor vehicle fuel has been paid more than one time by the same supplier. This subdivision applies only to those purchases made on or after January 1, 2002.",
    "(h) Any person who buys and uses tax-paid motor vehicle fuel for the purpose of producing a blended fuel that will be used to operate motor vehicles upon the public highways of the state that is taxed under Part 3 (commencing with Section 8601) of Division 2. To be eligible, a person must show that the applicable California fuel tax has been paid and must submit or have submitted the refund application request on or after January 1, 2011."]
  -- CA:8102@RTC8102.20036972
  | .fuelRefund8102 =>
    ["(a) The claimant of a refund shall present to the Controller a claim supported by the original invoice showing the purchase or other evidence of each purchase that is satisfactory to the Controller. The claim shall state the total amount of the fuel purchased by the claimant and the manner and the equipment in which the claimant has used the fuel. The claim shall state the total amount of motor vehicle fuel covered by the claim and if the motor vehicle fuel was exported, a statement that the claimant has proof of exportation. The claim shall state that the amounts claimed have not been previously refunded to the claimant and that there are no other claims outstanding for the amounts included in the current claim for refund. The claim shall not be under oath but shall contain, or be accompanied by, a written declaration that it is made under the penalties of perjury. If no original invoice was created, electronic invoicing shall be accepted as reflected by a computerized facsimile when accompanied by an original copy of the bill of lading or fuel manifest that can be directly tied to the electronic invoice.",
    "(b) Each claim for refund under this section shall be made on a form prescribed by the Controller and shall be filed for a calendar year, except for claims relating to exportation of fuel. If, at the close of any of the first three quarters of the calendar year, more than seven hundred fifty dollars ($750) is refundable under this section with respect to any motor vehicle fuel used, sold, or exported during that quarter or any prior quarter during the calendar year, and for which no other claim has been filed, a claim may be filed for the quarterly period. To facilitate the administration of this section, the Controller may require the filing of claims for refund for other than yearly periods. Export claims may be filed at any time."]
  -- CA:8109@RTC8109.1997769
  | .fuelRefund8109 =>
    ["(a) A refund filed pursuant to subdivision (b) of Section 8101 shall be paid to the claimant within 20 calendar days of the receipt of a claim for refund by the Controller.",
    "(b) Notwithstanding subdivision (a), the claim for refund shall be submitted on a properly completed form or in substantially similar format, as prescribed by the Controller."]
  -- CA:60501@RTC60501.20154811
  | .fuelRefund60501 =>
    ["Persons who have paid a tax for diesel fuel lost, sold, or removed as provided in paragraph (4) of subdivision (a), or used in a nontaxable use, other than on a farm for farming purposes or in an exempt bus operation, shall, except as otherwise provided in this part, be reimbursed and repaid the amount of the tax.",
    "(a) Except as otherwise provided in subdivision (b), a claim for refund with respect to diesel fuel is allowed under this section only if all of the following apply:",
    "(1) Tax was imposed on the diesel fuel to which the claim relates.",
    "(2) The claimant bought or produced the diesel fuel and did not sell or resell it in this state except as provided in paragraph (4).",
    "(3) The claimant has filed a timely claim for refund that contains the information required under subdivision (b) and the claim is supported by the original invoice or original invoice facsimile retained in an alternative storage media showing the purchase. If no original invoice was created, electronic invoicing shall be accepted as reflected by a computerized facsimile when accompanied by an original copy of the bill of lading or fuel manifest that can be directly tied to the electronic invoice.",
    "(4) The diesel fuel was any of the following:",
    "(A) Used for purposes other than operating motor vehicles upon the public highways of the state.",
    "(B) Exported for use outside of this state. Diesel fuel carried from this state in the fuel tank of a motor vehicle is not deemed to be exported from this state unless the diesel fuel becomes subject to tax as an import under the laws of the destination state.",
    "(C) Used in any construction equipment that is exempt from vehicle registration pursuant to the Vehicle Code, while operated within the confines and limits of a construction project.",
    "(D) Used in the operation of a motor vehicle on any highway that is under the jurisdiction of the United States Department of Agriculture and with respect to the use of the highway the claimant pays, or contributes to, the cost of construction or maintenance thereof pursuant to an agreement with, or permission of, the United States Department of Agriculture.",
    "(E) Used in any motor vehicle owned by any county, city and county, city, district, or other political subdivision or public agency when operated by it over any highway constructed and maintained by the United States or any department or agency thereof within a military reservation in this state. If the motor vehicle is operated both over the highway and over a public highway outside the military reservation in a continuous trip the tax shall not be refunded as to that portion of the diesel fuel used to operate the vehicle over the public highway outside the military reservation.",
    "Nothing contained in this section shall be construed as a refund of the tax for the use of diesel fuel in any motor vehicle operated upon a public highway within a military reservation, which highway is constructed or maintained by this state or any political subdivision thereof.",
    "As used in this section, “military reservation” includes any establishment of the United States Government or any agency thereof used by the Armed Forces of the United States for military, air, or naval operations, including research projects.",
    "(F) Sold by a supplier and which was sold to any consulate officer or consulate employee under circumstances which would have entitled the supplier to an exemption under paragraph (6) of subdivision (a) of Section 60100 if the supplier had sold the diesel fuel directly to the consulate officer or consulate employee.",
    "(G) Lost in the ordinary course of handling, transportation, or storage.",
    "(H) (i) Sold by a person to the United States and its agencies and instrumentalities under circumstances that would have entitled that person to an exemption from the payment of diesel fuel tax under Section 60100 had that person been the supplier of this diesel fuel.",
    "(ii) Sold by a supplier and which was sold by credit card to the United States and its agencies and instrumentalities under circumstances which would have entitled the supplier to an exemption under Section 60100 if the supplier had sold the diesel fuel directly to the United States and its agencies and instrumentalities.",
    "(I) Sold by a person to a train operator for use in a diesel-powered train or for other off-highway use under circumstances that would have entitled that person to an exemption from the payment of diesel fuel tax under Section 60100 had that person been the supplier of this diesel fuel.",
    "(J) Removed from an approved terminal at the terminal rack, but only to the extent that the supplier can show that the tax on the same amount of diesel fuel has been paid more than one time by the same supplier.",
    "(b) Where tax is not imposed on dyed blended biodiesel fuel upon removal from an approved terminal at the terminal rack, if tax was previously imposed on the biodiesel fuel portion of the dyed blended biodiesel fuel, then, pursuant to paragraph (1) of subdivision (a), a claim for refund is allowed for the tax that was paid on that biodiesel fuel, but only to the extent a supplier can show that the tax on that biodiesel fuel has been paid by the same supplier.",
    "(c) Each claim for refund under this section shall contain the following information with respect to all of the diesel fuel covered by the claim:",
    "(1) The name, address, telephone number, and permit number of the person that sold the diesel fuel to the claimant and the date of the purchase.",
    "(2) A statement by the claimant that the diesel fuel covered by the claim did not contain visible evidence of dye.",
    "(3) A statement, which may appear on the invoice, original invoice facsimile, or similar document, by the person that sold the diesel fuel to the claimant that the diesel fuel sold did not contain visible evidence of dye.",
    "(4) The total amount of diesel fuel covered by the claim.",
    "(5) The use made of the diesel fuel covered by the claim described by reference to specific categories listed in paragraph (4) of subdivision (a).",
    "(6) If the diesel fuel covered by the claim was exported, a statement that the claimant has the proof of exportation.",
    "(d) Each claim for refund under this section shall be made on a form prescribed by the board and shall be filed for a calendar year. If, at the close of any of the first three quarters of the calendar year, more than seven hundred fifty dollars ($750) is refundable under this section with respect to diesel fuel used or exported during that quarter or any prior quarter during the calendar year, and for which no other claim has been filed, a claim may be filed for the quarterly period. To facilitate the administration of this section, the board may require the filing of claims for refund for other than yearly periods."]
  -- CA:60502@RTC60502.19977615
  | .fuelRefund60502 =>
    ["(a) Any ultimate vendor who has paid a tax on diesel fuel sold to an ultimate purchaser for use on a farm for farming purposes or use in an exempt bus operation shall, except as otherwise provided in this part, be reimbursed and repaid the amount of the tax.",
    "(b) A claim for refund with respect to diesel fuel is allowed under this section only if all of the following apply:",
    "(1) Tax was imposed on the diesel fuel to which the claim relates.",
    "(2) The claimant sold the diesel fuel to the ultimate purchaser for use on a farm for farming purposes or for use in an exempt bus operation.",
    "(3) The claimant is a registered ultimate vendor.",
    "(4) The claimant has filed a timely claim for refund that contains the information required under subdivision (c) and the claim is supported by the original invoice showing the purchase. If no original invoice was created, electronic invoicing shall be accepted as reflected by a computerized facsimile when accompanied by an original copy of the bill of lading or fuel manifest that can be directly tied to the electronic invoice.",
    "(c) Each claim for refund under this section shall contain the following information with respect to all the diesel fuel covered by the claim:",
    "(1) The claimant’s permit number.",
    "(2) The name, address, telephone number, and permit number of each person that sold the diesel fuel to the claimant and the date of the purchase.",
    "(3) The name, address, telephone number, and federal taxpayer identification number of each farmer or the permit number of each exempt bus operator that bought the diesel fuel from the claimant and the number of gallons that the claimant sold to each.",
    "(4) A statement that the diesel fuel covered by the claim did not contain visible evidence of dye.",
    "(5) The total amount of diesel fuel covered by the claim.",
    "(6) A statement that the claimant has not included the amount of the tax in its sales price of the diesel fuel and has not collected the amount of tax from its buyer.",
    "(7) A statement that the claimant has in its possession an unexpired exemption certificate described in Section 60503 and the claimant has no reason to believe any information in the certificate is false.",
    "(8) A statement that the amounts claimed have not been previously refunded to the claimant and that there are no other claims outstanding for the amounts included in the current claim.",
    "(d) Each claim for refund under this section shall be made on a form prescribed by the board and shall be for an amount of not less than two hundred dollars ($200) and for a period of not less than one week."]
  -- CA:60503@RTC60503.19983507
  | .fuelRefund60503 =>
    ["(a) The certificate to be provided to the ultimate vendor consists of a statement that is signed under penalty of perjury by a person with authority to bind the buyer. A new certificate shall be given if any information in the current certificate changes. The certificate may be included as part of any business records normally used to document a sale. The certificate expires on the earliest of the following dates:",
    "(1) The date one year after the effective date of the certificate.",
    "(2) The date a new certificate is provided to the seller.",
    "(b) An exemption certificate for diesel fuel used on a farm for farming purposes or for diesel fuel used in an exempt bus operation shall contain that information and be in the form as the board may prescribe."]
  -- CA:60512@RTC60512.19953416
  | .fuelRefund60512 =>
    ["(a) A refund filed pursuant to Section 60502 shall be paid to the claimant within 20 calendar days of the receipt of a claim for refund by the board.",
    "(b) Notwithstanding subdivision (a), the claim for refund must be submitted on a properly completed form or in a substantially similar format, as prescribed by the board."]
  -- CA:8351@RTC8351.201216
  | .fuelReceipts8351 =>
    ["The Controller shall transmit all money received by him or her in payment of taxes, interest, and penalties due under this part, and restitution orders or any other amounts otherwise authorized by law to be collected by the Controller, or any other amounts imposed by a court of competent jurisdiction to be paid to the Controller, to the State Treasurer who shall deposit it in the State Treasury and credit it to the Motor Vehicle Fuel Fund, which is continued in existence as the Motor Vehicle Fuel Account in the Transportation Tax Fund, which fund is hereby created. All fees paid and accepted for issuance or reinstatement of licenses under this part shall be deposited by the board in the State Treasury to the credit of the same account.",
    "Any reference in any law or regulation to the Motor Vehicle Fuel Fund shall be deemed to refer to the Motor Vehicle Fuel Account in the Transportation Tax Fund.",
    "Notwithstanding any other provision of law, the Controller may use the funds in the Motor Vehicle Fuel Account in the Transportation Tax Fund for cashflow loans to the General Fund as provided in Sections 16310 and 16381 of the Government Code. Any such loan shall be exempt from paragraph (2) of subdivision (b) of Section 16310 of the Government Code. Interest shall be paid on all moneys loaned to the General Fund and shall be computed at a rate determined by the Pooled Money Investment Board to be the current earning rate of the fund from which the money is loaned. This subdivision does not authorize any transfer that would interfere with the carrying out of the object for which these funds were created."]
  -- CA:60652@RTC60652.199491217
  | .fuelReceipts60652 =>
    ["Notwithstanding Section 13340 of the Government Code, all moneys deposited in the account under this part are hereby continuously appropriated, without regard to fiscal years, as follows:",
    "(a) To pay the refunds authorized in this part.",
    "(b) The balance shall be transferred to the Highway Users Tax Account in the Transportation Tax Fund as provided in this chapter."]
  -- CA:8352.1@RTC8352.1.2000105345
  | .fuelReceipts8352_1 =>
    ["The money deposited to the credit of the Motor Vehicle Fuel Account may be expended for the following purposes:",
    "(a) To pay the refunds authorized in this part, including refunds due on account of judgments for the return of taxes illegally collected.",
    "(b) To the Controller, to carry out any duties imposed upon him or her by this part.",
    "(c) To the board, to carry out any duties imposed upon it by this part.",
    "(d) To pay the pro rata share of the overhead and general administrative expense of the Controller and the board attributable to duties imposed by this part. The pro rata share is payable upon presentation of a claim against any appropriation from the Motor Vehicle Fuel Account for the support of the Controller or the board, as the case may be."]
  -- CA:8352.3@RTC8352.3.20123230
  | .fuelReceipts8352_3 =>
    ["(a) Subject to Sections 8352 and 8352.1, and except as otherwise provided in subdivision (b), all moneys deposited to the credit of the Motor Vehicle Fuel Account attributable to the distribution of motor vehicle fuel for use or used in propelling an aircraft in the state shall be transferred to the Aeronautics Account in the State Transportation Fund, for allocation as follows:",
    "(1) To pay the pro rata cost of the Controller and the board under subdivisions (b), (c), and (d) of Section 8352.1.",
    "(2) To pay for the support of the Department of Transportation, for the administration of the State Aeronautics Act (Division 9 (commencing with Section 21001) of the Public Utilities Code).",
    "(3) Remaining balance to be available for expenditures in accordance with Section 21602 and Article 4 (commencing with Section 21680) of Chapter 4 of Part 1 of Division 9 of the Public Utilities Code.",
    "(b) Commencing July 1, 2012, the revenues attributable to the taxes imposed pursuant to subdivision (b) of Section 7360 and Section 7361.1 and otherwise to be deposited in the Aeronautics Account pursuant to subdivision (a) shall instead be transferred to the General Fund. The revenues attributable to the taxes imposed pursuant to subdivision (b) of Section 7360 and Section 7361.1 that were deposited in the Aeronautics Account in the 2010–11 and 2011–12 fiscal years shall be transferred to the General Fund."]
  -- CA:8352.4@RTC8352.4.2017528
  | .fuelReceipts8352_4 =>
    ["(a) Subject to Sections 8352 and 8352.1, and except as otherwise provided in subdivision (b), there shall be transferred from the money deposited to the credit of the Motor Vehicle Fuel Account to the Harbors and Watercraft Revolving Fund, for expenditure in accordance with Division 1 (commencing with Section 30) of the Harbors and Navigation Code, the sum of six million six hundred thousand dollars ($6,600,000) per annum, representing the amount of money in the Motor Vehicle Fuel Account attributable to taxes imposed on distributions of motor vehicle fuel used or usable in propelling vessels. The actual amount shall be calculated using the annual reports of registered boats prepared by the Department of Motor Vehicles for the United States Coast Guard and the formula and method of the December 1972 report prepared for this purpose and submitted to the Legislature on December 26, 1972, by the Director of Transportation. If the amount transferred during each fiscal year is in excess of the calculated amount, the excess shall be retransferred from the Harbors and Watercraft Revolving Fund to the Motor Vehicle Fuel Account. If the amount transferred is less than the amount calculated, the difference shall be transferred from the Motor Vehicle Fuel Account to the Harbors and Watercraft Revolving Fund. No adjustment shall be made if the computed difference is less than fifty thousand dollars ($50,000), and the amount shall be adjusted to reflect any temporary or permanent increase or decrease that may be made in the rate under the Motor Vehicle Fuel Tax Law. Payments pursuant to this section shall be made prior to payments pursuant to Section 8352.2.",
    "(b) (1) Commencing July 1, 2012, the revenues attributable to the taxes imposed pursuant to subdivision (b) of Section 7360 and otherwise to be deposited in the Harbors and Watercraft Revolving Fund pursuant to subdivision (a) shall instead be transferred to the General Fund.",
    "(2) Commencing November 1, 2017, the revenues attributable to the taxes imposed pursuant to subdivision (c) of Section 7360, any adjustment pursuant to subdivision (d) of Section 7360, and Section 7361.2, and otherwise to be deposited in the Harbors and Watercraft Revolving Fund pursuant to subdivision (a), shall instead be transferred to the State Parks and Recreation Fund to be used for state parks, off-highway vehicle programs, or boating programs."]
  -- CA:8352.5@RTC8352.5.2017529
  | .fuelReceipts8352_5 =>
    ["(a) (1) Subject to Sections 8352 and 8352.1, and except as otherwise provided in paragraph (1) of subdivision (b), there shall be transferred from the money deposited to the credit of the Motor Vehicle Fuel Account to the Department of Food and Agriculture Fund, during the second quarter of each fiscal year, an amount equal to the estimate contained in the most recent report prepared pursuant to this section.",
    "(2) The amounts are not subject to Section 6357 with respect to the collection of sales and use taxes thereon, and represent the portion of receipts in the Motor Vehicle Fuel Account during a calendar year that were attributable to agricultural off-highway use of motor vehicle fuel which is subject to refund pursuant to Section 8101, less gross refunds allowed by the Controller during the fiscal year ending June 30 following the calendar year to persons entitled to refunds for agricultural off-highway use pursuant to Section 8101. Payments pursuant to this section shall be made prior to payments pursuant to Section 8352.2.",
    "(b) (1) Commencing July 1, 2012, the revenues attributable to the taxes imposed pursuant to subdivision (b) of Section 7360 and otherwise to be deposited in the Department of Food and Agriculture Fund pursuant to subdivision (a) shall instead be transferred to the General Fund.",
    "(2) Commencing November 1, 2017, the revenues attributable to the taxes imposed pursuant to subdivision (c) of Section 7360, as adjusted pursuant to subdivision (d) of Section 7360, and Section 7361.2 shall be deposited in the Department of Food and Agriculture Fund.",
    "(c) On or before September 30, 2012, and on or before September 30 of each even-numbered year thereafter, the Director of Transportation and the Director of Food and Agriculture shall jointly prepare, or cause to be prepared, a report setting forth the current estimate of the amount of money in the Motor Vehicle Fuel Account attributable to agricultural off-highway use of motor vehicle fuel, which is subject to refund pursuant to Section 8101 less gross refunds allowed by the Controller to persons entitled to refunds for agricultural off-highway use pursuant to Section 8101; and they shall submit a copy of the report to the Legislature."]
  -- CA:8352.6@RTC8352.6.2017530
  | .fuelReceipts8352_6 =>
    ["(a) (1) Subject to Section 8352.1, and except as otherwise provided in paragraphs (2) and (3), on the first day of every month, there shall be transferred from moneys deposited to the credit of the Motor Vehicle Fuel Account to the Off-Highway Vehicle Trust Fund created by Section 38225 of the Vehicle Code an amount attributable to taxes imposed upon distributions of motor vehicle fuel used in the operation of motor vehicles off highway and for which a refund has not been claimed. Transfers made pursuant to this section shall be made prior to transfers pursuant to Section 8352.2.",
    "(2) (A) Commencing July 1, 2012, the revenues attributable to the taxes imposed pursuant to subdivision (b) of Section 7360 and otherwise to be deposited in the Off-Highway Vehicle Trust Fund pursuant to paragraph (1) shall instead be transferred to the General Fund.",
    "(B) Commencing November 1, 2017, the revenues attributable to the taxes imposed pursuant to subdivision (c) of Section 7360, any adjustment pursuant to subdivision (d) of Section 7360, and Section 7361.2, and otherwise to be deposited in the Off-Highway Vehicle Trust Fund pursuant to subdivision (a), shall instead be transferred to the State Parks and Recreation Fund to be used for state parks, off-highway vehicle programs, or boating programs.",
    "(3) The Controller shall withhold eight hundred thirty-three thousand dollars ($833,000) from the monthly transfer to the Off-Highway Vehicle Trust Fund pursuant to paragraph (1), and transfer that amount to the General Fund.",
    "(b) The amount transferred to the Off-Highway Vehicle Trust Fund pursuant to paragraph (1) of subdivision (a), as a percentage of the Motor Vehicle Fuel Account, shall be equal to the percentage transferred in the 2006–07 fiscal year. Every five years, starting in the 2013–14 fiscal year, the percentage transferred may be adjusted by the Department of Transportation in cooperation with the Department of Parks and Recreation and the Department of Motor Vehicles. Adjustments shall be based on, but not limited to, the changes in the following factors since the 2006–07 fiscal year or the last adjustment, whichever is more recent:",
    "(1) The number of vehicles registered as off-highway motor vehicles as required by Division 16.5 (commencing with Section 38000) of the Vehicle Code.",
    "(2) The number of registered street-legal vehicles that are anticipated to be used off highway, including four-wheel drive vehicles, all-wheel drive vehicles, and dual-sport motorcycles.",
    "(3) Attendance at the state vehicular recreation areas.",
    "(4) Off-highway recreation use on federal lands as indicated by the United States Forest Service’s National Visitor Use Monitoring and the United States Bureau of Land Management’s Recreation Management Information System.",
    "(c) It is the intent of the Legislature that transfers from the Motor Vehicle Fuel Account to the Off-Highway Vehicle Trust Fund should reflect the full range of motorized vehicle use off highway for both motorized recreation and motorized off-road access to other recreation opportunities. Therefore, the Legislature finds that the fuel tax baseline established in subdivision (b), attributable to off-highway estimates of use as of the 2006–07 fiscal year, accounts for the three categories of vehicles that have been found over the years to be users of fuel for off-highway motorized recreation or motorized access to nonmotorized recreational pursuits. These three categories are registered off-highway motorized vehicles, registered street-legal motorized vehicles used off highway, and unregistered off-highway motorized vehicles.",
    "(d) It is the intent of the Legislature that the off-highway motor vehicle recreational use to be determined by the Department of Transportation pursuant to paragraph (2) of subdivision (b) be that usage by vehicles subject to registration under Division 3 (commencing with Section 4000) of the Vehicle Code, for recreation or the pursuit of recreation on surfaces where the use of vehicles registered under Division 16.5 (commencing with Section 38000) of the Vehicle Code may occur.",
    "(e) In the 2014–15 fiscal year, the Department of Transportation, in consultation with the Department of Parks and Recreation and the Department of Motor Vehicles, shall undertake a study to determine the appropriate adjustment to the amount transferred pursuant to subdivision (b) and to update the estimate of the amount attributable to taxes imposed upon distributions of motor vehicle fuel used in the operation of motor vehicles off highway and for which a refund has not been claimed. The department shall provide a copy of this study to the Legislature no later than January 1, 2016."]
  -- CA:8352.8@RTC8352.8.2008179199
  | .fuelReceipts8352_8 =>
    ["(a) The Conservation and Enforcement Services Account is hereby established as an account in the Off-Highway Vehicle Trust Fund created by Section 38225 of the Vehicle Code.",
    "(b) Funds in the Conservation and Enforcement Services Account shall be allocated to the Division of Off-Highway Motor Vehicle Recreation of the Department of Parks and Recreation for expenditure, upon appropriation by the Legislature, for the following purposes:",
    "(1) Up to 40 percent of the funds, for cooperative agreements or challenge cost-sharing agreements with the United States Forest Service and the United States Bureau of Land Management, to complete necessary route designation planning work and to implement route planning decisions.",
    "(2) Up to one million one hundred thousand dollars ($1,100,000) for each grant cycle, to increase the amount of funds available for restoration grants in the program pursuant to paragraph (2) of subdivision (b) of Section 5090.50 of the Public Resources Code."]
  -- CA:8501@RTC8501.19978781
  | .transportVote8501 =>
    ["As used in this chapter, the following definitions have the following meanings:",
    "(a) “Commission” means the Metropolitan Transportation Commission created by Title 7.1 (commencing with Section 66500) of the Government Code.",
    "(b) “Region” means the region comprising the commission’s jurisdiction, prescribed by Section 66502 of the Government Code.",
    "(c) “Bonds” means indebtedness and securities of any kind or class, including bonds, notes, bond anticipation notes, and commercial paper."]
  -- CA:8503@RTC8503.20021611
  | .transportVote8503 =>
    ["(a) Prior to imposing the tax, the commission shall adopt a regional transportation expenditure plan for the revenues derived from the tax. The regional transportation expenditure plan shall describe specific proposed transportation projects and the estimated cost of each project.",
    "(b) The regional transportation expenditure plan shall also meet the following minimum objectives and criteria:",
    "(1) Project expenditures shall reflect an equitable distribution of revenues throughout the region with not less than 95 percent of revenues from each county, based on population, being invested over the 20-year life of the tax in projects attributable to that county. In addition, during every five-year period, no less than 80 percent of the revenues from each county, based on population, invested during that period shall be invested in projects attributable to that county. The commission shall allocate any accrued interest according to the same formula. At the time of the development of the expenditure plan, the commission shall use population data from the most recent United States census, and shall take into account estimated increases in population over the 20-year period projected by the Association of Bay Area Governments.",
    "(2) Projects included in the expenditure plan shall be consistent with the commission’s regional transportation plan, a congestion management program, or a countywide transportation plan. The commission shall, in prioritizing projects in the expenditure plan, give additional consideration to projects where local land use policies reduce dependence on single-occupant motor vehicle travel. The expenditure plan development process shall include consultation with cities, counties, transit operators, congestion management agencies, and other interested groups.",
    "(3) Cost estimates for each project shall be prepared by the commission, in consultation with project sponsors, and verified by an independent cost-estimating firm retained by the commission for that purpose. Estimates of other funding required to complete any project shall be based on an estimate of funds reasonably expected to be available during the 20-year period commencing with the year that the tax is initially imposed.",
    "(4) To be eligible for inclusion in the expenditure plan, a project shall meet at least one of the following regional transportation needs:",
    "(A) Fund maintenance and rehabilitation of local streets and roads, sidewalks, or bicycle routes, or close a gap in the local street and road system.",
    "(B) Fund capital or operating expenses of public transit systems.",
    "(C) Fund transit expansion projects in the commission’s Resolution 3434, Regional Transit Expansion Program as contained in the commission’s regional transportation plan.",
    "(D) Provide an alternative to single occupancy automobile travel.",
    "(E) Improve safety on specific roadway segments where accident or fatality rates exceed the expected rate for those segments over a multiyear timeframe, including, but not limited to, expansion or realignment of the roadway.",
    "(F) Improve the operational efficiency of the existing roadway system without a physical expansion of the system. However, expansion projects to reconfigure existing interchanges are eligible for inclusion in the plan.",
    "(G) Fund implementation of the requirements of the federal Americans with Disabilities Act of 1990 (P.L. 101-336), or those requirements as revised, on public transit systems and other transportation-related facilities.",
    "(H) Fund seismic retrofitting of transportation facilities.",
    "(I) Fund intermodal freight or passenger facilities.",
    "(J) Fund transportation enhancement activities, including projects consistent with the commission’s Transportation for Livable Communities (TLC) Program and the Housing Incentive Program (HIP).",
    "(K) Defray interest costs and other expenses associated with the issuance of revenue bonds or revenue anticipation notes.",
    "(5) If not otherwise available, sufficient funding shall be included in the cost estimates and expenditure plan presented to the voters to operate and maintain each included project for the duration of the tax."]
  -- CA:8504@RTC8504.199972413
  | .transportVote8504 =>
    ["(a) Following the adoption by the commission of a regional transportation expenditure plan, the board of supervisors of each county and city and county in the region shall, upon the request of the commission, submit to the voters at a local election consolidated with a statewide primary or general election specified by the commission, a measure, adopted by the commission, authorizing the commission to impose the tax throughout the region.",
    "(b) The measure may not be grouped with state or local measures on the ballot, but shall be set forth in a separate category and shall be identified as Regional Measure 2.",
    "(c) Regardless of the system of voting used, the wording of the measure shall read as follows:",
    "“Shall The Metropolitan Transportation Commission be authorized to impose a tax of ____ per gallon on the sale of gasoline to build and operate transportation projects identified in the expenditure plan adopted by the commission?”",
    "(d) The commission shall reimburse each county and city and county in the region for the cost of submitting the measure to the voters. These costs shall be reimbursed from revenues derived from the tax if the measure is approved by the voters or, if the measure is not approved, from any funds of the commission that are available for general transportation planning.",
    "(e) The board of supervisors of a county or city and county may elect not to submit the measure adopted by the commission to the voters if it submits an alternative countywide transportation funding measure to the voters at the same election."]
  -- CA:8513@RTC8513.19978781
  | .transportVote8513 =>
    ["(a) If requested to do so by the commission in its resolution calling for an election, the board of supervisors, as part of the ballot proposition to approve the imposition of the tax, shall include authorization for the commission to issue bonds for capital outlay expenditures as may be provided for in the ordinance expenditure plan payable from the proceeds of the tax.",
    "(b) The maximum bonded indebtedness that may be outstanding at any one time shall be an amount equal to the sum of the principal of, and interest on, the bonds, but not to exceed the estimated proceeds of the tax, as determined by the plan. The amount of bonds outstanding at any one time does not include the amount of bonds, refunding bonds, or bond anticipation notes for which funds necessary for the payment thereof have been set aside for that purpose in a trust or escrow account.",
    "(c) The proposition shall set forth each of the following:",
    "(1) The actual percent of the tax.",
    "(2) The duration of the tax if the plan specifies a time limit.",
    "(3) The amount of bonds, if any, payable from the proceeds of the tax.",
    "(4) The commission as the agency imposing the tax.",
    "(5) The appropriations limit of the commission, pursuant to Section 4 of Article XIIIB of the California Constitution.",
    "(d) The sample ballot to be mailed to the voters, pursuant to Section 13303 of the Elections Code, shall be the full proposition, as set forth in the ordinance calling the election, and the voter information handbook shall include the entire ordinance expenditure plan."]
  -- CA:8514@RTC8514.19978781
  | .transportVote8514 =>
    ["(a) The bonds authorized by the voters concurrently with the approval of the tax may be issued at any time by the commission and shall be payable from the proceeds of the tax. The bonds shall be referred to as “limited tax bonds.”",
    "The bonds may be secured by a pledge of revenues from the proceeds of the tax.",
    "(b) The pledge of the tax to the limited tax bonds authorized under this chapter shall have priority over the use of any of the tax for “pay-as-you-go” financing, except to the extent that this priority is expressly restricted in the resolution authorizing the issuance of the bonds."]
  -- CA:8516@RTC8516.19978781
  | .transportVote8516 =>
    ["(a) A resolution authorizing the issuance of bonds shall state all of the following:",
    "(1) The purposes for which the proposed debt is to be incurred, which may include all costs and estimated costs incidental to, or connected with, the accomplishment of those purposes, including, without limitation, engineering, inspection, legal, fiscal agent, financial consultant and other fees, bond and other reserve funds, working capital, bond interest estimated to accrue during the construction period and for a period not to exceed three years thereafter, and expenses of all proceedings for the authorization, issuance, and sale of the bonds.",
    "(2) The estimated cost of accomplishing those purposes.",
    "(3) The amount of the principal of the indebtedness.",
    "(4) The maximum term the bonds proposed to be issued shall run before maturity, which shall not be beyond the date of termination of the imposition of the tax.",
    "(5) The maximum rate of interest to be paid, which shall not exceed the maximum allowable by law.",
    "(6) The denomination or denominations of the bonds, which shall not be less than five thousand dollars ($5,000).",
    "(7) The form of the bonds, including, without limitation, registered bonds and coupon bonds, to the extent permitted by federal law, and the form of any coupons to be attached thereto, the registration, conversion, and exchange privileges, if any, pertaining thereto, and the time when all of, or any part of, the principal becomes due and payable.",
    "(b) The resolution may also contain any other matters authorized by this chapter or any other law."]
  -- CA:8520@RTC8520.19978781
  | .transportVote8520 =>
    ["The bonds, or each series thereof, shall be dated and numbered consecutively and shall be signed by the chairperson or vice chairperson of the commission and the auditor-controller of the commission, and the official seal, if any, of the commission shall be attached.",
    "The interest coupons of the bonds shall be signed by the auditor-controller of the commission. All of the signatures and seal may be printed, lithographed, or mechanically reproduced.",
    "If any officer whose signature appears on the bonds or coupons ceases to be that officer before the delivery of the bonds, the officer’s signature is as effective as if the officer had remained in office."]
  -- CA:8524@RTC8524.19978781
  | .transportVote8524 =>
    ["(a) The commission may provide for the issuance, sale, or exchange of refunding bonds to redeem or retire any bonds issued by the commission upon the terms, at the times, and in the manner which it determines.",
    "(b) Refunding bonds may be issued in a principal amount sufficient to pay all, or any part of, the principal of the outstanding bonds, the premiums, if any, due upon call and redemption thereof prior to maturity, all expenses of the refunding, and either of the following:",
    "(1) The interest upon the refunding bonds from the date of sale thereof to the date of payment of the bonds to be refunded out of the proceeds of the sale of the refunding bonds or to the date upon which the bonds to be refunded will be paid pursuant to call or agreement with the holders of the bonds.",
    "(2) The interest upon the bonds to be refunded from the date of sale of the refunding bonds to the date of payment of the bonds to be refunded or to the date upon which the bonds to be refunded will be paid pursuant to call or agreement with the holder of the bonds.",
    "(c) The provisions of this chapter for the issuance and sale of bonds apply to the issuance and sale of refunding bonds."]
  -- CA:8525@RTC8525.19978781
  | .transportVote8525 =>
    ["(a) The commission may borrow money in anticipation of the sale of bonds which have been authorized pursuant to this chapter, but which have not been sold or delivered, and may issue negotiable bond anticipation notes therefor and may renew the bond anticipation notes from time to time. However, the maximum maturity of any bond anticipation notes, including the renewals thereof, shall not exceed five years from the date of delivery of the original bond anticipation notes.",
    "(b) The bond anticipation notes, and the interest thereon, may be paid from any money of the commission available therefor, including the revenues from the tax. If not previously otherwise paid, the bond anticipation notes, or any portion thereof, or the interest thereon, shall be paid from the proceeds of the next sale of the bonds of the commission in anticipation of which the notes were issued.",
    "(c) The bond anticipation notes shall not be issued in any amount in excess of the aggregate amount of the bonds which the commission has been authorized to issue, less the amount of any bonds of the authorized issue previously sold, and also less the amount of other bond anticipation notes therefor issued and then outstanding. The bond anticipation notes shall be issued and sold in the same manner as the bonds.",
    "(d) The bond anticipation notes and the resolutions authorizing them may contain any provisions, conditions, or limitations which a resolution of the commission may contain."]
  -- CA:9501@RTC9501.199555539
  | .transportVote9501 =>
    ["(a) Except as specified in subdivision (c), in addition to taxes imposed pursuant to Chapter 5 (commencing with Section 99500) of Part 11 of Division 10 of the Public Utilities Code, Part 2 (commencing with Section 7301), Part 3 (commencing with Section 8601), and Part 31 (commencing with Section 60001) of this division, on motor vehicle fuel, a tax may be imposed by a county on a countywide basis in accordance with this part.",
    "(b) The tax shall be imposed in increments of one cent ($0.01) per gallon or, in the case of compressed natural gas, one cent ($0.01) per 100 cubic feet as measured at standard pressure and temperature.",
    "(c) No tax shall be imposed under this part on fuel used in propelling an aircraft or a vessel."]
  -- CA:9502@RTC9502.198210852
  | .transportVote9502 =>
    ["(a) Prior to imposition and collection of any tax under this part, a proposition granting authority to the county to impose the tax shall be submitted to and approved by the voters at an election. The proposition shall specify the maximum tax to be imposed and may specify the period for which the tax will be imposed.",
    "(b) A proposition may be submitted to the voters under subdivision (a) only if (1) it is approved by the board of supervisors and a majority of the city councils of the cities having a majority of the population in the incorporated areas of the county, as provided in subdivision (c), and (2) the county and the majority of the cities having a majority of the population in the incorporated areas of the county have a written agreement with respect to allocation of the revenues between the county and the cities.",
    "(c) If the board of supervisors approves the proposition prior to the approval of a majority of the city councils of the cities having a majority of the population in the incorporated area of the county, the approval of the other city councils to secure both of those majorities shall be secured within one year of the approval of the board of supervisors. If the board of supervisors approves the proposition after the approval of the city councils with both of those majorities, the approval of the board of supervisors shall be made within one year of the date of the approval of the city council which results in the proposition being approved by the city councils with both of those majorities."]
  -- CA:9503@RTC9503.198154114
  | .transportVote9503 =>
    ["(a) The county shall contract with the State Board of Equalization for the administration of any tax imposed under this part, and the state board shall be reimbursed for its cost in the administration of the tax.",
    "(b) The county shall also reimburse the state board for its cost of preparation to administer the tax."]
end TaxLaw.BusinessCreditsInsurancePremiumBillLaw
